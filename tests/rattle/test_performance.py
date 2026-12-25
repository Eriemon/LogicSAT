"""Pinned, interleaved end-to-end runs of baseline Rattle, candidate and Rust."""
import hashlib
import itertools
import json
import os
from pathlib import Path
import signal
import statistics
import subprocess
import sys
import time

from test_sat import verify
from test_equivalence import FIRST, GOLD, GATE

ROOT = Path.cwd()


def expired(signum, frame):
    raise TimeoutError("15 s process deadline")


def sample(exe, args, legacy):
    # Keep the historical timeout path separate. On Linux a blocking wait
    # under SIGALRM avoids subprocess.wait(timeout)'s polling interval.
    if not legacy:
        signal.alarm(15)
    try:
        start = time.perf_counter_ns()
        p = subprocess.run([exe, *args], cwd="dataset", capture_output=True,
                           timeout=15 if legacy else None)
        elapsed = (time.perf_counter_ns() - start) / 1e6
    finally:
        signal.alarm(0)
    return p, elapsed


def compare(key, args, expected, tools, legacy, repeats):
    times = {name: [] for name in tools}
    orders = list(itertools.permutations(tools))
    for i in range(-1, repeats):
        for name in orders[i % len(orders)]:
            p, elapsed = sample(tools[name], args, legacy)
            if expected == "unsat":
                if p.returncode != 0 or not p.stdout.startswith(b"c UNSATISFIABLE\n"):
                    raise AssertionError((key, name, p.returncode, p.stderr[:200]))
                check = tools["new"] if name == "rust" else tools["rust"]
                verify(check, ROOT / "dataset" / args[1], p.stdout)
            else:
                status = [line for line in p.stdout.decode().splitlines() if line.startswith("s ")]
                if expected == "inductive" and len(status) == 1 and status[0].startswith("s INDUCTIVE "):
                    status = ["s INDUCTIVE"]
                if p.returncode != int(expected == "counterexample") or status != ["s " + expected.upper()]:
                    raise AssertionError((key, name, status, p.returncode, p.stderr[:200]))
            if i >= 0:
                times[name].append(elapsed)
    return dict(id=key, expected=expected, samples=times,
                **{name: statistics.median(values) for name, values in times.items()})


def main():
    if len(sys.argv) != 4 or len(os.sched_getaffinity(0)) != 1:
        raise SystemExit("> ERR: [usage] taskset -c CPU python3 tests/rattle/test_performance.py OLD NEW RUST")
    paths = [Path(p).resolve(strict=True) for p in sys.argv[1:]]
    tools = dict(zip(("old", "new", "rust"), paths))
    signal.signal(signal.SIGALRM, expired)
    manifest = Path("dataset/manifest.jsonl")
    rows = [r for r in map(json.loads, manifest.read_text().splitlines())
            if r["task"] == "equiv" and r["origin"].get("kind") == "comb"]
    cnfs = sorted(Path("dataset/files").glob("*.cnf"))
    if len(rows) != 506 or len({r["id"] for r in rows}) != 506 or len(cnfs) != 15:
        raise AssertionError("incomplete corpus")
    data = dict(cpu=sorted(os.sched_getaffinity(0)),
                sha256={k: hashlib.sha256(p.read_bytes()).hexdigest()
                        for k, p in {**tools, "manifest": manifest}.items()})
    for mode in ("blocking", "legacy"):
        legacy = mode == "legacy"
        rtl = [compare(r["id"], [*r["argv"], "-verify"], r["expect"], tools, legacy, 6)
               for r in rows]
        sat = [compare(p.stem, ["sat", str(p.relative_to("dataset"))], "unsat", tools, legacy, 12)
               for p in cnfs]
        public = []
        for top, first in FIRST.items():
            for fault in (False, True):
                cmd = "induct" if first > 1 and not fault else "equiv"
                args = [cmd, top, "../" + GOLD, "--", "../" + GATE]
                if fault:
                    args.append("-DINJECT_FAULT=1")
                if first > 1:
                    args.extend(["-reset", "rst", "1"])
                    if fault:
                        args.extend(["-seq", "10"])
                expected = "counterexample" if fault else "inductive" if cmd == "induct" else "equivalent"
                public.append(compare(top + "/" + expected, args + ["-verify"], expected, tools, legacy, 12))
        data[mode] = dict(rtl=rtl, sat=sat, public=public)
        for label, group in (("rtl", rtl), ("cnf", sat), ("public", public)):
            sums = [round(sum(r[k] for r in group), 3) for k in tools]
            print(f"> INFO: [{mode}] {label} old/new/rust ms={sums}", flush=True)
        for r in sat:
            print(f"> INFO: [{mode}] {r['id'][:8]} {r['old']:.3f} {r['new']:.3f} {r['rust']:.3f}")
    target = ROOT / "results/rattle/targeted"
    target.mkdir(parents=True, exist_ok=True)
    (target / "timings.json").write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
