"""Interleaved end-to-end regressions, including JSON preparation and worker teardown."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import statistics
import subprocess
import time

from test_dataset_json import OUTPUT

GROUPS = {"labeled": (697, 697), "original": (1145, 996), "repairs": (149, 149)}


def signature(row):
    # Include diagnostics, certificate summaries and the entire secondary check.
    if isinstance(row, dict):
        return {k: signature(v) for k, v in row.items() if k != "elapsed_us"}
    return row


def pressure(kind):
    try:
        line = Path("/proc/pressure", kind).read_text().splitlines()[0]
        return int(line.split("total=")[1])
    except (OSError, IndexError, ValueError):
        return None


def batch(group, driver, solver, jobs, path):
    args = [driver, "--jobs", str(jobs)]
    if group != "labeled":
        args.append("--sources")
    env = dict(os.environ, LOGICSAT_GROUP="repairs" if group == "repairs" else "original",
               LOGICSAT_BIN=str(solver))
    env.pop("LOGICSAT_INPUT_DIR", None)
    env.pop("LOGICSAT_PROFILE", None)
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    fields = {"psi_us": "cpu", "io_psi_us": "io", "memory_psi_us": "memory"}
    initial = {k: pressure(kind) for k, kind in fields.items()}
    start = time.monotonic_ns()
    proc = subprocess.run(args, env=env, capture_output=True, timeout=300)
    wall = (time.monotonic_ns() - start) / 1e9
    final = {k: pressure(kind) for k, kind in fields.items()}
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    psi = {k: None if None in (initial[k], final[k]) else final[k] - initial[k] for k in fields}
    path.write_bytes(proc.stdout)
    cases = list(map(json.loads, proc.stdout.splitlines()))
    expected, successes = GROUPS[group]
    valid = sum(x.get("matches", x.get("verified")) for x in cases)
    if (proc.returncode != int(group == "original") or len(cases) != expected
            or len({x["id"] for x in cases}) != expected or valid != successes):
        raise ValueError((path, valid, proc.returncode, proc.stderr[-450:]))
    spans = [r["elapsed_us"] + r.get("mapping", {}).get("elapsed_us", 0) for r in cases]
    return cases, dict(wall_s=wall, start_ns=start, **psi,
                       minor=after.ru_minflt - before.ru_minflt,
                       major=after.ru_majflt - before.ru_majflt,
                       nv=after.ru_nvcsw - before.ru_nvcsw,
                       ni=after.ru_nivcsw - before.ru_nivcsw,
                       user_s=after.ru_utime-before.ru_utime,
                       system_s=after.ru_stime-before.ru_stime, passed=valid,
                       total_us=sum(spans), max_us=max(spans))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("old_driver", "new_driver", "old_solver", "new_solver", "out"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--rounds", type=int, default=8)
    parser.add_argument("--ablation", action="store_true")
    args = parser.parse_args()
    cpus = sorted(os.sched_getaffinity(0))
    if not 1 <= len(cpus) <= 64 or args.rounds < 2 or args.rounds % 2:
        parser.error("pin 1 to 64 CPUs and specify a positive even number of rounds")
    modes = {"old": (args.old_driver, args.old_solver), "new": (args.new_driver, args.new_solver)}
    if args.ablation:
        modes["driver"] = (args.new_driver, args.old_solver)
        modes["solver"] = (args.old_driver, args.new_solver)
    args.out.mkdir(parents=True)
    files = {k: v for k, v in vars(args).items() if k.endswith(("_solver", "_driver"))}
    hashes = {k: hashlib.sha256(p.read_bytes()).hexdigest() for k, p in {**files, "json": OUTPUT}.items()}
    (args.out / "inputs.json").write_text(json.dumps(dict(cpus=cpus, sha256=hashes, rounds=args.rounds)))
    reference = {}
    results = []
    with (args.out / "timings.jsonl").open("x") as stream:
        for i in range(args.rounds):
            # Reverse the order in the second half of each adjacent pair.
            order = list(modes)
            if (i // 2) % 2:
                order = order[1:] + order[:1]
            if i % 2:
                order.reverse()
            for label in order:
                for group in GROUPS:
                    path = args.out / f"{i}-{label}-{group}.jsonl"
                    cases, metrics = batch(group, *modes[label], len(cpus), path)
                    observed = [signature(r) for r in cases]
                    if reference.setdefault(group, observed) != observed:
                        changed = [x["id"] for x, y in zip(observed, reference[group]) if x != y]
                        raise ValueError((path, "changed records or order", changed[:10]))
                    row = dict(group=group, variant=label, iteration=i, **metrics)
                    results.append(row)
                    print(json.dumps(row), file=stream, flush=True)
            print(f"> INFO: [parallel] finished round {i+1}", flush=True)
    for group in GROUPS:
        for label in modes:
            values = [r["wall_s"] for r in results if r["group"] == group and r["variant"] == label]
            print("> INFO: [seconds]", group, label, "median", statistics.median(values),
                  "mean", statistics.mean(values), "stdev", statistics.stdev(values))


if __name__ == "__main__":
    main()
