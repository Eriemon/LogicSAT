"""Check whether circuit names, macros or fixed input widths determine answers."""
import argparse
import hashlib
import json
from pathlib import Path
import random
import re
import subprocess
import tempfile

from test_four_tools import cases, valid


def renamed(text, top, alias):
    pattern = r"(\bmodule\s+)" + re.escape(top) + r"(?![\w$])"
    body, count = re.subn(pattern, lambda m: m[1] + alias, text)
    if count != 1:
        raise ValueError((top, count))
    return "// Neutral top-level name\n" + body


def challenges(seed):
    rng = random.Random(seed)
    for key, top, fault, files, public, flags in cases():
        alias = f"circuit_{rng.getrandbits(64):016x}"
        left, right = (renamed(p.read_text(), top, alias) for p in files)
        if public:
            # Use the real macro, an arbitrary alias, and the selected RTL
            # with the preprocessor directives removed entirely.
            yield "public", key, alias, left, right, ["-DINJECT_FAULT=1"] if fault else [], fault
            alt = f"OPTION_{rng.getrandbits(32):08X}"
            yield "macro", key, alias, left, right.replace("INJECT_FAULT", alt), (
                [f"-D{alt}=1"] if fault else []), fault
            plain = re.sub(r"\x60ifdef INJECT_FAULT\n(.*?)(?:\x60else\n(.*?))?\x60endif",
                           lambda m: m[1] if fault else (m[2] or ""), right, flags=re.S)
            if "\x60" in plain:
                raise ValueError("unexpected preprocessor directive")
            yield "expanded", key, alias, left, plain, [], fault
        else:
            yield "dataset", key, alias, left, right, flags, fault

    for width in (1, 2, 3, 5, 7, 8, 9, 12, 13, 14, 15, 16, 17, 23, 24, 25,
                  31, 32, 33, 47, 63, 64, 65, 95, 127, 128, 129, 255, 256, 257):
        # Independent algebraic identity and one reachable, sparse fault.
        alias = f"block_{rng.getrandbits(64):016x}"
        marker = f"{width}'b{rng.getrandbits(width):0{width}b}"
        header = f"module {alias}(input [{width-1}:0] x, output [{width-1}:0] y);\n"
        mask = f"{width}'b{rng.getrandbits(width):0{width}b}"
        left = header + f"assign y=x ^ {mask};\nendmodule\n"
        body = f"wire [{width-1}:0] z = (x | {mask}) & ~(x & {mask});\n"
        # Reverse the public convention. The defined macro repairs the fault.
        right = (header + body + "\x60ifdef INJECT_FAULT\nassign y=z;\n\x60else\n"
                 + f"assign y=z ^ (x == {marker});\n\x60endif\nendmodule\n")
        for define in (True, False):
            yield "width", str(width), alias, left, right, ["-DINJECT_FAULT=1"] if define else [], not define


def replay(work, top, files, flags, log):
    """Independently simulate both designs at the supplied counterexample."""
    inputs, outputs = {}, {}
    for line in log.splitlines():
        if not line.startswith("v 1 "):
            continue
        _, _, name, *data = line.split()
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_$]*", name) or name in inputs or name in outputs:
            return "unsupported port"
        if len(data) == 1 and re.fullmatch("[01]+", data[0]):
            inputs[name] = data[0]
        elif len(data) == 2 and re.fullmatch(r"gold=[01x]+ gate=[01x]+", " ".join(data)):
            outputs[name] = [d.split("=")[1] for d in data]
        else:
            return "unsupported witness"
    if not outputs or not any(a != b for a, b in outputs.values()):
        return "no difference"
    for side, src in enumerate(files):
        code = ["module replay_top;"]
        code += [f"reg [{len(v)-1}:0] {k};" for k, v in inputs.items()]
        code += [f"wire [{len(v[side])-1}:0] {k};" for k, v in outputs.items()]
        ports = ",".join(f".{k}({k})" for k in [*inputs, *outputs])
        code += [f"{top} dut({ports});", "initial begin"]
        code += [f"{k} = {len(v)}'b{v};" for k, v in inputs.items()]
        code += ["#1;"]
        code += [f"if ({k} !== {len(v[side])}'b{v[side]}) $fatal(1);" for k, v in outputs.items()]
        code += ['$display("REPLAY_OK");', "$finish;", "end", "endmodule"]
        bench = work / "witness.sv"
        bench.write_text("\n".join(code))
        macros = [a for a in flags if a.startswith("-D")] if side else []
        p = subprocess.run(["iverilog", "-g2012", "-s", "replay_top", "-o", "model",
                            *macros, src, bench], cwd=work, capture_output=True, timeout=15)
        if p.returncode:
            return "compile error " + str(side) + " " + p.stderr.decode(errors="replace")[:180]
        p = subprocess.run(["vvp", "model"], cwd=work, capture_output=True, timeout=15)
        if p.returncode or b"REPLAY_OK" not in p.stdout.splitlines():
            return "simulation mismatch " + str(side)
    return "confirmed"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rust", type=Path)
    parser.add_argument("rattle", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--seed", type=int, default=20261229)
    args = parser.parse_args()
    paths = {"rust": args.rust.resolve(strict=True), "rattle": args.rattle.resolve(strict=True)}
    meta = {k: hashlib.sha256(v.read_bytes()).hexdigest() for k, v in paths.items()}
    failures = 0
    with tempfile.TemporaryDirectory() as tmp, args.output.open("x") as out:
        work = Path(tmp)
        files = (work / "left.sv", work / "right.sv")
        print(json.dumps(dict(seed=args.seed, binaries=meta)), file=out, flush=True)
        for group, key, top, left, right, flags, fault in challenges(args.seed):
            files[0].write_text(left)
            files[1].write_text(right)
            record = dict(group=group, key=key, top=top, fault=fault, flags=flags)
            for name, exe in paths.items():
                try:
                    cmd = [exe, "equiv", top, files[0].name, "--", files[1].name, *flags, "-verify"]
                    p = subprocess.run(cmd, cwd=work, env={"PATH": "/missing"},
                                       capture_output=True, timeout=30)
                    log = p.stdout.decode(errors="replace")
                    ok = valid(2, p.returncode, log, fault, work, "-enable_undef" in flags)
                    detail = dict(code=p.returncode, valid=ok)
                    if ok and fault:
                        detail["replay"] = replay(work, top, files, flags, log)
                        # Preserve the original verdict. A different X model is
                        # diagnostic only, even if it resolves the discrepancy.
                        if detail["replay"].startswith("simulation mismatch") and "-enable_undef" not in flags:
                            probe = [*cmd, "-enable_undef", "-set-def-inputs"]
                            try:
                                q = subprocess.run(probe, cwd=work, env={"PATH": "/missing"},
                                                   capture_output=True, text=True, timeout=30)
                                detail["defined_inputs"] = dict(code=q.returncode, stdout=q.stdout)
                            except subprocess.TimeoutExpired:
                                detail["defined_inputs"] = dict(timeout=True)
                    if not ok:
                        detail["diagnostic"] = (log + p.stderr.decode(errors="replace"))[:240]
                    record[name] = detail
                except subprocess.TimeoutExpired as exc:
                    record[name] = dict(valid=False, timeout=True, stage=Path(exc.cmd[0]).name)
                result = record[name]
                if not result["valid"] or (fault and result.get("replay") != "confirmed"):
                    failures += 1
                    print(f"> ERR: [integrity] {name} {group} {key} {result}", flush=True)
            print(json.dumps(record), file=out, flush=True)
    print(f"> INFO: [integrity] failed tool checks={failures}")
    return int(failures > 0)


if __name__ == "__main__":
    raise SystemExit(main())
