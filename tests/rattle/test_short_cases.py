"""Compare fresh CLI processes on all JSON pairs, then isolate short timing outliers."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import resource
import signal
import statistics
import subprocess
import sys
import tempfile
import time

from test_performance import expired
from test_sat import inputs, OUTPUT
from test_four_tools import valid

# Freeze the original comparison population before timing a new binary.
FOCUS = {"LS-1614", "LS-1632", "LS-1710", "LS-1749", "LS-1760", "LS-1782", "LS-1828"}


def cpu_us():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return (usage.ru_utime + usage.ru_stime) * 1e6


def measure(work, row, tools, count, blocking):
    """Serial execution keeps child CPU deltas attributable to one launch."""
    samples = {key: [] for key in tools}
    orders = list(itertools.permutations(tools))
    if row is None:
        key, args = "startup", ["--version"]
    else:
        key = row["id"]
        args = [*row["argv"], "-verify"]
        for i, target in ((2, "gold.sv"), (4, "gate.sv")):
            (work / target).write_bytes((inputs() / args[i]).read_bytes())
            args[i] = target
    for i in range(-1, count):
        for name in orders[i % len(orders)]:
            signal.alarm(15)
            try:
                cpu = cpu_us()
                start = time.perf_counter_ns()
                p = subprocess.run([tools[name], *args], cwd=work, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, start_new_session=True,
                                   timeout=None if blocking else 12)
                elapsed = (time.perf_counter_ns() - start) / 1000
                used = cpu_us() - cpu
            finally:
                signal.alarm(0)
            if row is None:
                ok = p.returncode == 0 and p.stdout.startswith(b"LogicSAT ")
            else:
                ok = valid(2, p.returncode, p.stdout.decode(), row["expect"] == "counterexample",
                           work, "-enable_undef" in args)
            if not ok:
                raise ValueError((key, name, p.returncode, p.stdout[:160]))
            if i >= 0:
                samples[name].append((elapsed, used))
    medians = {k: [statistics.median(v) for v in zip(*series)] for k, series in samples.items()}
    return dict(id=key, mode="blocking" if blocking else "original", med=medians, us=samples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("old", "new", "rust", "out"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    cpus = sorted(os.sched_getaffinity(0))
    if len(cpus) != 1:
        parser.error("pin to one CPU")
    tools = {k: getattr(args, k).resolve(strict=True) for k in ("old", "new", "rust")}
    data = (inputs() / "manifest.jsonl").read_bytes()
    cases = {r["id"]: r for r in map(json.loads, data.splitlines())
             if r["task"] == "equiv" and r["origin"].get("kind") == "comb"}
    if len(cases) != 506 or not FOCUS.issubset(cases):
        raise ValueError("incomplete corpus")
    signal.signal(signal.SIGALRM, expired)
    with tempfile.TemporaryDirectory() as tmp, args.out.open("x") as f:
        work = Path(tmp)
        hashes = {k: hashlib.sha256(v.read_bytes()).hexdigest() for k, v in {**tools, "input": OUTPUT}.items()}
        print(json.dumps(dict(cpu=cpus[0], sha256=hashes)), file=f, flush=True)
        revisit = set(FOCUS)
        for row in cases.values():
            for blocking in (True, False):
                result = measure(work, row, tools, 12, blocking)
                print(json.dumps(result), file=f, flush=True)
                times = result["med"]
                if times["new"][0] >= times["rust"][0] or times["new"][0] > 1.03 * times["old"][0]:
                    revisit.add(row["id"])
        print("> INFO: [pairs] 506 pairs checked in both modes", flush=True)
        for key in ["startup", *sorted(revisit)]:
            for blocking in (True, False):
                result = measure(work, cases.get(key), tools, 120 if key in FOCUS or key == "startup" else 36, blocking)
                print(json.dumps(dict(recheck=True, **result)), file=f, flush=True)
        print(f"> INFO: [rechecks] {len(revisit)} pairs and startup")


if __name__ == "__main__":
    main()
