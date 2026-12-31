"""Compare stored transition references with equally renamed and damaged copies."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import random
import re
import subprocess
import tempfile
import time


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def cases():
    rows = json.loads(Path("dataset/logicsat-dataset.json").read_bytes())["original"]
    refs = Path("../../../priority_checks/proofs.jsonl")
    for line in refs.read_bytes().splitlines():
        ref = json.loads(line)
        n = int(ref["tag"][1:])
        if 185 <= n <= 192 or 1029 <= n <= 1036:
            row = rows[n - 1]
            if row["id"] != f"LS-{n:04}" or row["support"]:
                raise ValueError(f"unexpected standalone design {ref['tag']}")
            if hashlib.sha256(row["source"].encode()).hexdigest() != Path(ref["source"]).stem:
                raise ValueError(f"RTL differs from the recorded input {ref['tag']}")
            path = Path("../../../independent") / ref["form"] / (ref["tag"] + ".json")
            if digest(path) != ref["reference"]:
                raise ValueError(f"unrecognized reference {path}")
            yield row, ref, path


def transform(text, net, top, seed, damage):
    module = net["modules"][top]
    if damage:
        # Flip one visible bit of the comparison by replacing its reference
        # with the complement of the known zero-initialized register value.
        output = next(p for p in module["ports"].values() if p["direction"] == "output")
        output["bits"][0] = "1"
    if seed is None:
        return text, top, {}
    symbols = set(module["ports"]) | {top}
    for pin in module["netnames"]:
        head = pin.split("[")[0]
        if re.fullmatch(r"[a-zA-Z_]\w*", head):
            symbols.add(head)
    labels = [f"v{i:04x}" for i in range(len(symbols))]
    random.Random(seed).shuffle(labels)
    if any(re.search(rf"\b{label}\b", text) for label in labels):
        raise ValueError("generated name collision")
    rename = dict(zip(sorted(symbols), labels, strict=True))

    def replace(source):
        return re.sub(r"\b[A-Za-z_]\w*\b", lambda m: rename.get(m[0], m[0]), source)

    # Keep the Yosys cell types, connection keys, bit IDs and attributes
    # intact. Only user-visible identifiers are part of the matching API.
    for field in ("ports", "netnames"):
        original = module[field]
        module[field] = {replace(name): value for name, value in original.items()}
        if len(module[field]) != len(original):
            raise ValueError("mapping is not injective")
    net["modules"][rename[top]] = net["modules"].pop(top)
    return replace(text), rename[top], rename


def run(job):
    row, ref, path, exe, seed, damage, out = job
    net = json.loads(path.read_bytes())
    text, top, mapping = transform(row["source"], net, ref["top"], seed, damage)
    label = row["id"] + ("-original" if seed is None else f"-rename{seed}")
    if damage:
        label += "-fault"
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        rtl = Path(tmp, "design.sv")
        js = Path(tmp, "net.json")
        rtl.write_text(text)
        js.write_text(json.dumps(net))
        args = [exe, "equiv-json", top]
        if ref["mode"] == "zero":
            args.append("-set-init-zero")
        elif ref["mode"] != "aligned":
            raise ValueError("unsupported recorded policy")
        start = time.monotonic()
        try:
            p = subprocess.run([*args, rtl, "--", js], text=True, capture_output=True, timeout=150)
            log, rc = p.stdout + p.stderr, p.returncode
        except subprocess.TimeoutExpired:
            log, rc = "timeout", -1
    (out / (label + ".log")).write_text(log)
    results = [s for s in log.splitlines() if s.startswith("s ")]
    answer = results[-1].split()[1] if results else ("TIMEOUT" if rc == -1 else "ERROR")
    markers = (("tree", "ordered tree closed"), ("histogram", "histogram recurrence proved"))
    proof = [key for key, text in markers if text in log]
    previous = " ".join(ref["log"])
    needed = [key for key, text in markers if text in previous]
    if damage:
        passed = rc == 1 and answer == "STEP_DIFFERENCE"
    else:
        passed = rc == ref["rc"] and answer == ref["result"]
    passed = passed and len(results) == 1 and proof == needed
    return dict(case=label, reference=ref["reference"], rename=mapping, mode=ref["mode"],
                source=hashlib.sha256(row["source"].encode()).hexdigest(),
                old=ref["result"], needed=needed, code=rc, answer=answer, rule=proof,
                elapsed=time.monotonic()-start, passed=passed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exe", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--seeds", type=int, nargs="*", default=[173])
    parser.add_argument("--faults", action="store_true")
    args = parser.parse_args()
    args.out.mkdir()
    exe = args.exe.resolve(strict=True)
    before = digest(exe)
    group = list(cases())
    if not args.seeds or len(set(args.seeds)) != len(args.seeds):
        parser.error("provide distinct rename seeds")
    expected = {f"LS-{n:04}" for n in [*range(185, 193), *range(1029, 1037)]}
    if len(group) != len(expected) or {row["id"] for row, _, _ in group} != expected:
        raise ValueError("missing or duplicate references")
    jobs = [(r, ref, path, exe, seed, False, args.out)
            for seed in [None, *args.seeds] for r, ref, path in group]
    if args.faults:
        jobs.extend((r, ref, path, exe, args.seeds[0], True, args.out)
                    for r, ref, path in group if ref["proved"])
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = list(pool.map(run, jobs))
    if before != digest(exe):
        raise ValueError("executable changed during verification")
    (args.out / "results.json").write_text(json.dumps(dict(program=before, checks=rows), indent=2))
    failures = [(r["case"],r["answer"],r["rule"]) for r in rows if not r["passed"]]
    print(f"> INFO: [roles] {len(rows)-len(failures)}/{len(rows)} accepted")
    if failures:
        print(f"> ERR: [roles] {failures}")
        raise SystemExit(1)


if __name__ == "__main__":
    main()
