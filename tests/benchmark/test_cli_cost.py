"""Equal-path diagnostics using the pinned process timer and normal CLI."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path
import random
import resource
import shutil
import statistics
import tempfile

from test_acceptance import LOCK, frozen, identify, sha
from test_four_tools import cases, commands, measure


def benchmark(job):
    cpu, paths, jobs, out = job
    os.sched_setaffinity(0, {cpu})
    os.environ.pop("LOGICSAT_PROFILE", None)
    rng = random.Random(62751 + cpu)
    rng.shuffle(jobs)
    origin = Path.cwd()
    with (out / f"cpu-{cpu}.jsonl").open("x") as results, tempfile.TemporaryDirectory(dir=out) as tmp:
        work = Path(tmp)
        os.chdir(work)
        try:
            for key, top, fault, files, public, flags in jobs:
                for src, name in zip(files, ("gold.sv", "gate.sv")):
                    (work / name).write_bytes(src.read_bytes())
                argv = commands(work, top, public and fault, paths[0][0], flags)[2][1:]
                for block, programs in enumerate(paths):
                    order = list(range(len(programs)))
                    samples = [[] for _ in programs]
                    for i in range(32):
                        if i % 2 == 0:
                            rng.shuffle(order)
                        for j in order if i % 2 == 0 else reversed(order):
                            before = resource.getrusage(resource.RUSAGE_CHILDREN)
                            result = measure(2, [programs[j], *argv], work, i, fault, 90 if public else 120)
                            after = resource.getrusage(resource.RUSAGE_CHILDREN)
                            if not result["valid"]:
                                raise ValueError((key, cpu, i, result))
                            result["minor"] = after.ru_minflt - before.ru_minflt
                            result["major"] = after.ru_majflt - before.ru_majflt
                            samples[j].append(result)
                    print(json.dumps(dict(key=key, block=block, samples=samples)), file=results, flush=True)
        finally:
            os.chdir(origin)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("out", type=Path)
    ap.add_argument("binaries", type=Path, nargs="+")
    ap.add_argument("--extra", nargs="*", default=[])
    args = ap.parse_args()
    cpus = sorted(os.sched_getaffinity(0))
    if not 1 <= len(cpus) <= 8 or not 2 <= len(args.binaries) <= 6:
        ap.error("pin one to eight workers and specify two to six programs")
    policy = frozen()
    lock = sha(LOCK)
    paths = dict(enumerate(args.binaries))
    hashes = identify(paths)
    selected = [s for s in cases() if s[4] or s[0] in args.extra]
    keys = [s[0] for s in selected]
    if not set(args.extra).issubset(keys):
        ap.error("unknown additional input")
    out = args.out.resolve()
    out.mkdir(parents=True)
    rotations = []
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        for block in paths:
            d = Path(tmp) / str(block)
            d.mkdir()
            copies = [d / f"tool{(i+block) % len(paths)}" for i in paths]
            for src, dst in zip(args.binaries, copies):
                shutil.copy2(src, dst)
            if identify(dict(enumerate(copies))) != hashes:
                raise ValueError("binary copy mismatch")
            rotations.append(copies)
        with ProcessPoolExecutor(len(cpus)) as pool:
            list(pool.map(benchmark, [(cpu, rotations, selected, out) for cpu in cpus]))
        if any(identify(dict(enumerate(copy))) != hashes for copy in rotations):
            raise ValueError("copies changed")
    if frozen() != policy or sha(LOCK) != lock or identify(paths) != hashes:
        raise ValueError("inputs changed")
    times = {k: [[] for _ in paths] for k in keys}
    for cpu in cpus:
        seen = set()
        for row in map(json.loads, (out / f"cpu-{cpu}.jsonl").read_bytes().splitlines()):
            key = row["key"]
            seen.add((key, row["block"]))
            for col, samples in zip(times[key], row["samples"], strict=True):
                if len(samples) != 32:
                    raise ValueError("missing sample")
                col.extend(r["ms"] for r in samples[1:])
        if seen != {(k, b) for k in keys for b in paths}:
            raise ValueError("incomplete CPU log")
    receipt = dict(keys=keys, programs=[str(p) for p in args.binaries],
                   hashes=hashes, cpus=cpus, lock=lock)
    (out / "inputs.json").write_text(json.dumps(receipt, indent=2))
    for key, group in times.items():
        print("> INFO: [cli]", key, *(round(statistics.median(col), 5) for col in group))


if __name__ == "__main__":
    main()
