"""Run the same JSON workload on paired SMT lanes and check every result."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import resource
import time

import test_parallel_batches as batches


def siblings():
    """Require exactly two selected logical CPUs per physical core."""
    topology = {}
    for cpu in sorted(os.sched_getaffinity(0)):
        directory = Path(f"/sys/devices/system/cpu/cpu{cpu}/topology")
        key = (directory / "thread_siblings_list").read_text().strip()
        topology.setdefault(key, []).append(cpu)
    if not topology or any(len(pair) != 2 for pair in topology.values()):
        raise ValueError("select two SMT lanes per core using taskset")
    return list(zip(*topology.values()))


def pressure(kind):
    try:
        line = Path("/proc/pressure", kind).read_text().splitlines()[0]
        return int(line.split("total=")[1])
    except (OSError, IndexError, ValueError):
        return None


def run(group, variant, programs, cpus, iteration, folder):
    os.sched_setaffinity(0, cpus)
    path = folder / f"{iteration}-{variant}-{group}.jsonl"
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    fields = {"psi_us": "cpu", "io_psi_us": "io", "memory_psi_us": "memory"}
    initial = {k: pressure(kind) for k, kind in fields.items()}
    start = time.monotonic_ns()
    rows, metrics = batches.batch(group, *programs, len(cpus), path)
    final = {k: pressure(kind) for k, kind in fields.items()}
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    psi = {k: None if None in (initial[k], final[k]) else final[k] - initial[k] for k in fields}
    record = dict(group=group, variant=variant, iteration=iteration, cpus=cpus,
                  start_ns=start, minor=after.ru_minflt - before.ru_minflt,
                  major=after.ru_majflt - before.ru_majflt, **psi,
                  nv=after.ru_nvcsw - before.ru_nvcsw,
                  ni=after.ru_nivcsw - before.ru_nivcsw, **metrics)
    return record, list(map(batches.signature, rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("old_driver", "new_driver", "old_solver", "new_solver", "out"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--rounds", type=int, default=100)
    parser.add_argument("--group", choices=list(batches.GROUPS))
    args = parser.parse_args()
    if args.rounds < 4 or args.rounds % 4:
        parser.error("use complete four-round blocks")
    lanes = siblings()
    programs = {"old": (args.old_driver, args.old_solver),
                "new": (args.new_driver, args.new_solver)}
    groups = [args.group] if args.group else list(batches.GROUPS)
    files = {k: v for k, v in vars(args).items() if k.endswith(("_solver", "_driver"))}
    files["json"] = batches.OUTPUT
    meta = dict(rounds=args.rounds, groups=groups, lanes=lanes,
                sha256={k: hashlib.sha256(v.read_bytes()).hexdigest() for k, v in files.items()})
    args.out.mkdir(parents=True)
    (args.out / "inputs.json").write_text(json.dumps(meta))
    reference = {}
    with ProcessPoolExecutor(2) as pool, (args.out / "timings.jsonl").open("x") as log:
        for i in range(args.rounds):
            order = ["new", "old"] if i % 4 in (1, 2) else ["old", "new"]
            for group in groups:
                tasks = [pool.submit(run, group, side, programs[side], cpus, i, args.out)
                         for side, cpus in zip(order, lanes)]
                for task in tasks:
                    record, observed = task.result()
                    baseline = reference.setdefault(group, observed)
                    if observed != baseline:
                        changed = [x["id"] for x, y in zip(observed, baseline) if x != y]
                        raise ValueError((group, record["variant"], i, changed))
                    print(json.dumps(record), file=log, flush=True)
            print(f"> INFO: [SMT] finished round {i + 1}", flush=True)


if __name__ == "__main__":
    main()
