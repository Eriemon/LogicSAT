"""Cross-check every unresolved source without rewriting the input or its dependencies."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmark"))
from test_dataset_json import inputs

DATA = inputs()
OUT = Path("results/rattle/sources").resolve()


def check(command, work):
    # Icarus starts a separate elaborator. GNU timeout controls the entire
    # child group, so an infinite constant function cannot outlive the audit.
    p = subprocess.run(["timeout", "--kill-after=2s", "12s", *command], cwd=work, capture_output=True,
                       env={"PATH": os.environ["PATH"], "HOME": str(work), "TMPDIR": str(work)})
    if p.returncode in (125, 126, 127):
        raise RuntimeError((command[0], p.stderr[:300]))
    lines = (p.stderr + p.stdout).decode(errors="replace").splitlines()
    hits = [line.replace(str(work) + "/", "")[:400] for line in lines
            if re.search("error|conflict|undriven|unoptflat|multiple|multidriven|warning-latch|logic loop|syntax|cannot|invalid|not found", line, re.I)]
    rc = "timeout" if p.returncode in (124, 137, -9) else p.returncode
    result = {"rc": rc, "messages": (hits or lines)[:12]}
    if command[0] == "verilator":
        # Count before truncating the human-readable excerpt.
        result["warnings"] = dict(Counter(
            match[1] for line in lines if (match := re.match(r"%Warning-([A-Z0-9_]+):", line))))
        result["diagnostics"] = [line for line in lines if line.startswith(("%Warning", "%Error"))]
    return result


def audit(row, yosys, *, module_files=None):
    with tempfile.TemporaryDirectory(dir=OUT) as directory:
        work = Path(directory)
        files = []
        for i, source in enumerate([row["file"], *row.get("support", [])]):
            if not re.fullmatch(r"files/[0-9a-f]{64}\.s?v", source):
                raise ValueError(source)
            content = (DATA / source).read_bytes()
            if hashlib.sha256(content).hexdigest() != Path(source).stem:
                raise ValueError(source)
            local = f"unit{i}.sv"
            (work / local).write_bytes(content)
            files.append(local)
        job = "read_verilog -sv " + " ".join(files) + "; hierarchy -check -auto-top; proc; opt_clean; check -assert"
        verilator = ["verilator", "--lint-only", "-Wall"]
        if module_files is None:
            verilator.extend(["-Wno-fatal", *files])
        else:
            verilator.extend(module_files)
        return {
            "id": row["id"], "file": row["file"], "support": row.get("support", []),
            "iverilog": check(["iverilog", "-g2012", "-tnull", *files], work),
            "verilator": check(verilator, work),
            "yosys": check([yosys, "-Q", "-q", "-p", job], work),
        }


def main():
    baseline = [json.loads(line) for line in (OUT / "baseline.jsonl").read_text().splitlines()]
    items = [json.loads(line) for line in (DATA / "manifest.jsonl").read_text().splitlines()]
    originals = [r for r in items if r["task"] == "source"]
    failed = {}
    for row, old in zip(originals, baseline, strict=True):
        if row["file"] != old["file"]:
            raise ValueError("baseline order or content changed")
        if not old["verified"]:
            failed[row["id"]] = old["file"]
    chosen = [row for row in originals if row["id"] in failed]
    if len(baseline) != 1145 or len(chosen) != 154 or len(failed) != 154:
        raise ValueError("unexpected source population")
    for row in chosen:
        if row["file"] != failed[row["id"]] or row["expect"] is not None:
            raise ValueError(row["id"])
    tool = str(Path(sys.argv[1]).resolve(strict=True))
    with ThreadPoolExecutor(6) as pool:
        results = list(pool.map(lambda row: audit(row, tool), chosen))
    (OUT / "independent.jsonl").write_text("".join(json.dumps(r) + "\n" for r in results))
    for tool in ("iverilog", "verilator", "yosys"):
        print(f"> INFO: [{tool}] accepted={sum(r[tool]['rc'] == 0 for r in results)} "
              f"timeout={sum(r[tool]['rc'] == 'timeout' for r in results)} total={len(results)}")


if __name__ == "__main__":
    main()
