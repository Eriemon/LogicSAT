"""Replay every previous two-run regression with matched, equal-length A/A controls."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path
import random
import resource
import shutil
import tempfile

from test_acceptance import LOCK, frozen, identify, sha
from test_four_tools import cases, commands, measure
from test_performance_gate import read_run

FIELDS = ("ms", "cpu_ms", "spawn_ms", "exit_ms", "queue_ms", "minor", "code")


def select(root, binaries, extra):
    policy = frozen()
    jobs = list(cases())
    keys = [s[0] for s in jobs]
    runs = [read_run(root / tag, keys, policy["baseline"], sha(LOCK))
            for tag in ("previous", "previous-cross")]
    for info, _ in runs:
        if (info["binaries"]["rattle_base"] != binaries["prior"]
                or info["binaries"]["rattle"] != binaries["base"]):
            raise ValueError("binary mismatch with selection runs")
    if runs[0][0]["binaries"] != runs[1][0]["binaries"] or (
            set(runs[0][0]["cpus"]) & set(runs[1][0]["cpus"])):
        raise ValueError("inconsistent comparison")
    selected = [key for key, x, y in zip(keys, runs[0][1]["rattle"], runs[1][1]["rattle"])
                if min(x, y) > 1]
    if not selected or not set(extra).issubset(keys):
        raise ValueError("empty selection or unknown extra case")
    include = set(selected).union(extra)
    return selected, [s for s in jobs if s[0] in include]


def collect(task):
    lane, cpu, programs, jobs, out = task
    os.sched_setaffinity(0, {cpu})
    os.environ.pop("LOGICSAT_PROFILE", None)
    rng = random.Random(43139 + lane)
    order = list(programs)
    rng.shuffle(jobs)
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        work = Path(tmp)
        with (out / f"cpu-{cpu}.jsonl").open("x") as stream:
            origin = Path.cwd()
            os.chdir(work)
            try:
                for key, top, fault, files, public, flags in jobs:
                    for src, target in zip(files, ("gold.sv", "gate.sv")):
                        (work / target).write_bytes(src.read_bytes())
                    argv = commands(work, top, public and fault, programs["base"], flags)[2][1:]
                    samples = {name: [] for name in order}
                    for i in range(32):
                        if i % 2 == 0:
                            rng.shuffle(order)
                        for name in order if i % 2 == 0 else reversed(order):
                            before = resource.getrusage(resource.RUSAGE_CHILDREN).ru_minflt
                            v = measure(2, [programs[name], *argv], work, i, fault, 90 if public else 120)
                            v["minor"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_minflt - before
                            if not v["valid"]:
                                raise ValueError((key, cpu, name, i, v))
                            samples[name].append([v[k] for k in FIELDS])
                    print(json.dumps(dict(key=key, samples=samples), separators=(",", ":")),
                          file=stream, flush=True)
            finally:
                os.chdir(origin)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ("history", "prior", "base", "candidate", "out"):
        ap.add_argument(key, type=Path)
    ap.add_argument("--extra", nargs="*", default=[])
    args = ap.parse_args()
    paths = dict(prior=args.prior, control=args.prior, base=args.base, candidate=args.candidate)
    hashes = identify(paths)
    selected, jobs = select(args.history, hashes, args.extra)
    cpus = sorted(os.sched_getaffinity(0))
    if len(cpus) != 8:
        ap.error("pin to eight distinct physical cores")
    out = args.out.resolve()
    out.mkdir(parents=True)
    meta = dict(binaries=hashes, fields=FIELDS, lock=sha(LOCK), cpus=cpus,
                selected=selected, keys=[s[0] for s in jobs])
    tasks = []
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        for lane, cpu in enumerate(cpus):
            folder = Path(tmp) / str(lane)
            folder.mkdir()
            progs = {}
            for i, (key, path) in enumerate(paths.items()):
                progs[key] = folder / f"tool{(lane+i) % len(paths)}"
                shutil.copy2(path, progs[key])
            if identify(progs) != hashes:
                raise ValueError("copy mismatch")
            tasks.append((lane, cpu, progs, jobs, out))
        with ProcessPoolExecutor(len(cpus)) as pool:
            list(pool.map(collect, tasks))
        if any(identify(task[2]) != hashes for task in tasks):
            raise ValueError("copy changed")
    frozen()
    if identify(paths) != hashes or sha(LOCK) != meta["lock"]:
        raise ValueError("inputs changed")
    for cpu in cpus:
        rows = (out / f"cpu-{cpu}.jsonl").read_bytes().splitlines()
        if sorted(json.loads(line)["key"] for line in rows) != sorted(meta["keys"]):
            raise ValueError("incomplete worker output")
    (out / "receipt.json").write_text(json.dumps(meta, indent=2))
    print("> INFO: [paired] selected", len(selected), "total", len(jobs), "cores", len(cpus))


if __name__ == "__main__":
    main()
