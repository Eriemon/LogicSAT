"""Differential checks for whole-row indexing on actual CLI binaries."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess


def designs(width, count):
    # For non-power-of-two arrays, dynamic inputs cover the largest safe
    # power-of-two prefix. Static selections also cover the final row.
    bits = count.bit_length() - 1
    size = width * count
    header = (f"module rows(input [{size-1}:0] x, input [{bits-1}:0] sel, "
              f"output [{width-1}:0] y);\n")
    decl = f"wire [{width-1}:0] mem [0:{count-1}];\n"
    flat = [f"x[{(k+1)*width-1}:{k*width}]" for k in range(count)]
    literal = "".join(f"assign mem[{k}] = {word};\n" for k, word in enumerate(flat))
    loop = (f"genvar j; generate for (j=0; j<{count}; j=j+1) begin: store\n"
            f"assign mem[j] = x >> (j * {width});\nend endgenerate\n")
    dynamic = flat[-1]
    for k in reversed(range(count - 1)):
        dynamic = f"sel == {bits}'d{k} ? {flat[k]} : ({dynamic})"
    last = count - 1
    tests = [
        ("literal", literal, f"mem[{last}]", flat[-1]),
        ("expression", literal, f"mem[{count}-1]", flat[-1]),
        ("loop", loop, "mem[0]", flat[0]),
        ("loop_last", loop, f"mem[{last}]", flat[-1]),
        ("dynamic", literal, "mem[sel]", dynamic),
        ("part", literal, f"mem[{last}][{width-1}:0]", flat[-1]),
    ]
    for label, body, selected, reference in tests:
        gold = header + f"assign y = {reference};\nendmodule\n"
        for fault in (False, True):
            op = "~" if fault else ""
            gate = header + decl + body + f"assign y = {op}({selected});\nendmodule\n"
            yield label + ("_inverted" if fault else ""), gold, gate, fault
    for label, target, pin, wrong in [
        ("row", flat[-1], f"mem[{last}]", "mem[0]"),
        ("bit", f"x[{last * width}]", f"mem[{last}][0]", "mem[0][0]"),
    ]:
        gold = header + f"assign y = {target};\nendmodule\n"
        for fault in (False, True):
            select = wrong if fault else pin
            gate = header + decl + loop + f"assign y = {select};\nendmodule\n"
            yield label + ("_wrong" if fault else "_correct"), gold, gate, fault
    for label, body, selected in [
        ("overlap", literal + "assign mem[0] = 0;\n", "mem[0]"),
        ("outside", literal, f"mem[{count}]"),
        ("outside_undef", literal, f"mem[{count}]"),
        ("missing", "", "mem[0]"),
    ]:
        gold = header + f"assign y = {flat[0]};\nendmodule\n"
        yield label, gold, header + decl + body + f"assign y = {selected};\nendmodule\n", (
            True if label.startswith("outside") else None)


def witness(call, label, width, count):
    # Independently evaluate the returned input assignment on the flat oracle.
    lines = call["stdout"].splitlines()
    pins = {}
    for line in lines:
        p = line.split()
        if p[:2] == ["v", "1"] and len(p) >= 3 and p[2] in ("sel", "x"):
            if len(p) != 4 or p[2] in pins:
                return False
            pins[p[2]] = p[3]
    if set(pins) != {"x", "sel"} or any(set(s) - {"0", "1"} for s in pins.values()):
        return False
    if len(pins["x"]) != width * count or len(pins["sel"]) != count.bit_length() - 1:
        return False
    row = count - 1
    if label.startswith("dynamic"):
        row = int(pins["sel"], 2)
    elif label.startswith("outside") or label == "loop_inverted":
        row = 0
    mask = (1 << width) - 1
    gold = (int(pins["x"], 2) >> (row * width)) & mask
    gate = format(mask ^ gold, f"0{width}b")
    if label.startswith("outside"):
        gate = ("x" if label == "outside_undef" else "0") * width
    if label.endswith("_wrong"):
        selected = 1 if label == "bit_wrong" else mask
        gold &= selected
        gate = format(int(pins["x"], 2) & selected, f"0{width}b")
    expected = format(gold, f"0{width}b")
    if len([s for s in lines if s.startswith("v 1 y ")]) != 1:
        return False
    return expected != gate and f"v 1 y gold={expected} gate={gate}" in lines


def run(exe, path, general, undef):
    env = os.environ.copy()
    env.pop("LOGICSAT_PROFILE", None)
    if general:
        env["LOGICSAT_PROFILE"] = "1"
    args = [exe, "equiv", "rows", "gold.sv", "--", "gate.sv", "-verify"]
    if undef:
        args.extend(["-enable_undef", "-set-def-inputs"])
    p = subprocess.run(args,
                       cwd=path, env=env, text=True, capture_output=True, timeout=30)
    status = [s for s in p.stdout.splitlines() if s.startswith("s ")]
    return dict(code=p.returncode, status=status, stdout=p.stdout, stderr=p.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("programs", type=Path, nargs="+")
    args = parser.parse_args()
    paths = [exe.resolve(strict=True) for exe in args.programs]
    args.out.mkdir()
    ids = [hashlib.sha256(exe.read_bytes()).hexdigest() for exe in paths]
    results = []
    for width, count in [(1, 2), (3, 4), (7, 8), (16, 4), (23, 8), (5, 3), (9, 5)]:
        for label, gold, gate, fault in designs(width, count):
            folder = args.out / f"w{width}_n{count}_{label}"
            folder.mkdir()
            (folder / "gold.sv").write_text(gold)
            (folder / "gate.sv").write_text(gate)
            undef = label == "outside_undef"
            calls = [run(exe, folder, False, undef) for exe in paths]
            calls.append(run(paths[-1], folder, True, undef))
            if fault is None:
                # Preserve prior diagnostics on unsupported inputs. A tool
                # that exits by signal must never count as a rejection.
                reason = ("conflicting memory drivers for mem[0]" if label == "overlap"
                          else "ambiguous feedback: two fixed points")
                ok = all(r["code"] == 2 and not r["status"] and reason in r["stderr"]
                         and "mem[0]" in r["stderr"] for r in calls)
            else:
                status = ["s COUNTEREXAMPLE"] if fault else ["s EQUIVALENT"]
                ok = all(r["code"] == int(fault) and r["status"] == status for r in calls)
                if fault:
                    ok = ok and all(witness(r, label, width, count) for r in calls)
            results.append(dict(case=folder.name, passed=ok, calls=calls))
    if ids != [hashlib.sha256(exe.read_bytes()).hexdigest() for exe in paths]:
        raise RuntimeError("binary changed during comparison")
    (args.out / "results.json").write_text(json.dumps(dict(programs=ids, checks=results), indent=2))
    failed = [r["case"] for r in results if not r["passed"]]
    print(f"> INFO: [rows] {len(results)-len(failed)}/{len(results)} groups passed")
    if failed:
        print(f"> ERR: [rows] {failed}")
        raise SystemExit(1)


if __name__ == "__main__":
    main()
