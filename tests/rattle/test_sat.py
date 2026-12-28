"""Exhaustive small CNF oracle, model validation and cross-replay of RUP proofs."""
import itertools
from pathlib import Path
import random
import statistics
import subprocess
import tempfile
import time
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmark"))
from test_dataset_json import OUTPUT, inputs

RATTLE = Path("rattle/logicsat").resolve()
RUST = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path("rust/target/release/logicsat").resolve()


def invoke(exe, cmd, path, data=b"", code=0):
    p = subprocess.run([exe, cmd, path], input=data, capture_output=True, timeout=15)
    if p.returncode != code or (code == 2 and p.stdout):
        raise AssertionError((exe, cmd, path, p.returncode, p.stdout[:100], p.stderr[:200]))
    return p.stdout


def verify(exe, path, proof):
    if invoke(exe, "drup", path, proof).strip() != b"VERIFIED RUP":
        raise AssertionError(path)


def small(tmp):
    rng = random.Random(71623)
    path = tmp / "tiny.cnf"
    counts = [0, 0]
    for i in range(512):
        n = rng.randint(1, 8)
        rows = []
        for _ in range(rng.randint(0, 7*n)):
            size = rng.randint(0 if i % 16 == 0 else 2, 5)
            rows.append([rng.randint(1, n)*rng.choice([-1, 1]) for _ in range(size)])

        def holds(m):
            return all(any(m[abs(x)-1] == (x > 0) for x in r) for r in rows)

        sat = any(holds(m) for m in itertools.product((False, True), repeat=n))
        counts[int(sat)] += 1
        content = f"p cnf {n} {len(rows)}\n" + "".join(" ".join(map(str, r + [0])) + "\n" for r in rows)
        path.write_text(content)
        result = invoke(RATTLE, "sat", path)
        if sat:
            lines = result.decode().splitlines()
            if lines[0] != "s SATISFIABLE" or not lines[1].startswith("v ") or not lines[1].endswith(" 0"):
                raise AssertionError((content, result))
            model = list(map(int, lines[1].split()[1:-1]))
            if list(map(abs, model)) != list(range(1, n+1)) or not holds([x > 0 for x in model]):
                raise AssertionError((content, result))
        else:
            if not result.startswith(b"c UNSATISFIABLE\n"):
                raise AssertionError((content, result))
            verify(RUST, path, result)
    for bad in ("", "p cnf 1 1\n2 0", "p cnf 1 1\n1", "p cnf 0 0\n0", "p cnf 1 1\n-2147483648 0"):
        path.write_text(bad)
        invoke(RATTLE, "sat", path, code=2)
    # Short signed tokens and longer padded forms must have the same
    # DIMACS meaning, including zero terminators and cross-line rows.
    for positive, negative, end in [("+1", "-2", "-0"), ("0000001", "-0000002", "+0"),
                                    ("000000001", "-00000002", "00000000")]:
        path.write_text(f"p cnf 2 3\n{positive} {end} {negative}\nc continuation\n0\n-1 2 0\n")
        proof = invoke(RATTLE, "sat", path)
        verify(RUST, path, proof)
    for token in ("+", "-", "++1", "--1", "-+1", "+-1", "1x", "9999999", "2147483648"):
        path.write_text(f"p cnf 1 1\n{token} 0\n")
        invoke(RATTLE, "sat", path, code=2)
    path.write_text("p cnf 1 1\n1 0\n")
    for bad in (b"0\n", b"-1 0\n0\n", b"2 0\n0\n", b"1 0\n", b""):
        invoke(RATTLE, "drup", path, bad, 2)
    path.write_text("p cnf 0 1\n0\n")
    verify(RATTLE, path, invoke(RATTLE, "sat", path))
    invoke(RATTLE, "drup", path, b"0\n0\n", 2)
    # The two polarities of variable 1 each imply the entire output bank.
    # Exercise both sides of the fanout threshold and the long-clause path.
    for width in (15, 16, 32):
        outputs = range(2, width+2)
        body = "".join(f"{sign} {x} 0\n" for x in outputs for sign in (1, -1))
        path.write_text(f"p cnf {width+1} {width*2}\n" + body)
        result = invoke(RATTLE, "sat", path)
        model = list(map(int, result.splitlines()[1].split()[1:-1]))
        if abs(model[0]) != 1 or model[1:] != list(outputs):
            raise AssertionError(result)
        block = " ".join(str(-x) for x in outputs)
        path.write_text(f"p cnf {width+1} {width*2+1}\n" + body + block + " 0\n")
        verify(RUST, path, invoke(RATTLE, "sat", path))
    print(f"> INFO: [exhaustive] UNSAT={counts[0]} SAT={counts[1]}")


def corpus():
    if not OUTPUT.is_file():
        raise FileNotFoundError(OUTPUT)
    formulae = sorted((inputs() / "files").glob("*.cnf"))
    if len(formulae) != 15:
        raise ValueError("expected 15 CNF inputs")
    series = {RUST: [], RATTLE: []}
    for path in formulae:
        for i in range(6):
            for exe, other in [(RUST, RATTLE), (RATTLE, RUST)][::1 if i % 2 else -1]:
                start = time.perf_counter_ns()
                proof = invoke(exe, "sat", path)
                elapsed = (time.perf_counter_ns() - start) / 1e6
                if not proof.startswith(b"c UNSATISFIABLE\n"):
                    raise AssertionError((path, proof[:100]))
                verify(other, path, proof)
                if i:
                    series[exe].append(elapsed)
        rust, rattle = [statistics.median(v[-5:]) for v in series.values()]
        print(f"> INFO: [cnf-ms] {path.stem[:8]} {rust:.4f} {rattle:.4f} {rust/rattle:.3f}x")
    print(f"> INFO: [cnf] checked {len(formulae)} files in both directions")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        small(Path(directory))
    corpus()
