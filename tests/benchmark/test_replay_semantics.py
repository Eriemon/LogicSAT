"""Compare unmodified four-state simulation with the CLI's literal policy."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

from test_acceptance import frozen, identify
from test_four_tools import valid
from test_integrity import challenges, replay

# Consume comments, strings, escaped identifiers and ordinary identifiers whole.
# Unsupported literals are left alone. Never alter wildcard case patterns.
TOKENS = re.compile(
    r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\\\S+|[a-zA-Z_$][\w$]*'
    r"|(?P<prefix>\d[\d_]*'[sS]?[bBoOhH])(?P<bits>[0-9a-fA-F_xXzZ]+)", re.S
)


def two_state(text):
    def convert(m):
        if m["bits"] is None:
            return m[0]
        return m["prefix"] + re.sub("[xXzZ]", "0", m["bits"])

    if any(t[0] in ("casez", "casex") for t in TOKENS.finditer(text)):
        return text
    return TOKENS.sub(convert, text)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("rust", "rattle", "output"):
        ap.add_argument(arg, type=Path)
    args = ap.parse_args()
    lock = frozen()
    programs = {k: getattr(args, k).resolve(strict=True) for k in ("rust", "rattle")}
    hashes = identify(programs)
    failures = 0
    checked = 0
    with tempfile.TemporaryDirectory() as tmp, args.output.open("x") as out:
        work = Path(tmp)
        files = [work / f"{s}.sv" for s in ("left", "right")]
        model = [work / f"{s}_model.sv" for s in ("left", "right")]
        print(json.dumps(dict(binaries=hashes, seed=20261229)), file=out)
        for group, key, top, left, right, flags, fault in challenges(20261229):
            if not fault:
                continue
            strict = "-enable_undef" in flags
            for path, mirror, text in zip(files, model, (left, right)):
                path.write_text(text)
                mirror.write_text(text if strict else two_state(text))
            for name, binary in programs.items():
                command = [binary, "equiv", top, files[0], "--", files[1], *flags, "-verify"]
                result = subprocess.run(command, cwd=work, env={"PATH": "/missing"},
                                        capture_output=True, text=True, timeout=30)
                if not valid(2, result.returncode, result.stdout, True, work, strict):
                    raise ValueError((name, key, "missing counterexample"))
                raw = replay(work, top, files, flags, result.stdout)
                matched = replay(work, top, model, flags, result.stdout)
                row = dict(group=group, key=key, tool=name, strict=strict, original=raw,
                           policy=matched, witness=result.stdout)
                ok = matched == "confirmed"
                if raw != "confirmed":
                    # The original-RTL disagreement stays visible. Check it independently
                    # under defined inputs, without changing the timed query.
                    ok = ok and not strict and raw.startswith("simulation mismatch")
                    if not strict:
                        probe = subprocess.run([*command, "-enable_undef", "-set-def-inputs"],
                                               cwd=work, env={"PATH": "/missing"},
                                               text=True, capture_output=True, timeout=30)
                        row["defined"] = probe.stdout
                        ok = ok and valid(2, probe.returncode, probe.stdout, False, work, True)
                    print("> WARNING: [replay]", group, key, name, raw, "policy", matched)
                print(json.dumps(row), file=out)
                failures += int(not ok)
                checked += 1
    if identify(programs) != hashes or frozen() != lock:
        raise ValueError("replay inputs changed")
    print("> INFO: [replay] checked", checked, "policy failures", failures)
    return int(failures != 0 or checked == 0)


if __name__ == "__main__":
    raise SystemExit(main())
