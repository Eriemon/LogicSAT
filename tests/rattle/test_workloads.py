"""Stage timings and paired repeats using the same inputs as test_manifest."""
import argparse
import collections
from concurrent.futures import ThreadPoolExecutor
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmark"))
from test_dataset_json import inputs

HOME = Path.cwd()
BASE = HOME / "results/rattle"
OUT = BASE / "acceleration"
RUST = HOME / "results/source_release/bin/logicsat-linux-x86_64-musl"


def records(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def profile(exe, group, row):
    cwd = inputs("repairs" if group == "repairs" else "original")
    result = {"id": row["id"], "group": group, "calls": []}

    def call(args, stdin=None):
        p = subprocess.run([exe, *args], cwd=cwd, input=stdin, capture_output=True, timeout=90,
                           env={"PATH": "/missing", "LOGICSAT_PROFILE": "1"})
        events = p.stderr.decode(errors="replace").splitlines()
        stages = {}
        for line in events:
            if "[profile] ns " in line:
                stages = {k: int(v) for k, v in re.findall(r"(\w+)=(\d+)", line)}
        result["calls"].append(dict(command=args[0], rc=p.returncode, ns=stages,
                                    bytes=len(p.stdout), digest=hashlib.sha256(p.stdout).hexdigest()))
        return p

    def blif(args):
        net = call(args)
        if net.returncode == 0:
            check = call(["equiv-blif", *args[1:]], net.stdout)
            if check.returncode != 0:
                raise ValueError(row["id"])

    if group != "all":
        blif(["blif", "-hierarchy-top", row["file"], *row.get("support", [])])
    elif row["task"] == "blif":
        blif(row["argv"])
    else:
        args = row["argv"]
        p = call(args if row["task"] == "sat" else [*args, "-timeout", "60"])
        if p.stdout.startswith(b"c PROVED boundary"):
            call(["check", *args[1:]], p.stdout)
        if "mapping" in row:
            blif(row["mapping"]["argv"])
    return result


def read_batch(group, version):
    data = records(OUT / f"{group}-{version}-inline.jsonl")
    rows = {r["id"]: r for r in data}
    if len(data) != len(rows) or len(rows) != {"all": 697, "original": 1145, "repairs": 149}[group]:
        raise ValueError((group, version))
    if not all(k.startswith("LS-") for k in rows):
        raise ValueError("generate fresh batches using the standalone JSON and normalized IDs")
    return rows


def accepted(r):
    return r.get("matches", r.get("verified", False))


def repeat(group, key, paths, count):
    # The benchmark driver uses prefix selection. Validate every returned ID.
    driver = BASE / "json-build/release/logicsat-benchmark"
    dataset = inputs("repairs" if group == "repairs" else "original")
    args = [str(driver), "--jobs", "1"]
    if group != "all":
        args.append("--sources")
    times = {name: [] for name in paths}
    orders = list(itertools.permutations(paths))
    if count == len(paths):
        names = tuple(paths)
        orders = [names[i:] + names[:i] for i in range(len(names))]
    for i in range(-1, count):
        for name in orders[i % len(orders)]:
            p = subprocess.run([*args, key], env={**os.environ, "LOGICSAT_BIN": str(paths[name]), "LOGICSAT_INPUT_DIR": str(dataset)},
                               capture_output=True, timeout=150, check=True)
            matches = [r for r in map(json.loads, p.stdout.splitlines()) if r["id"] == key]
            if len(matches) != 1 or not accepted(matches[0]):
                raise ValueError((key, name))
            if i >= 0:
                times[name].append(matches[0]["elapsed_us"])
    return dict(id=key, group=group, cpu=sorted(os.sched_getaffinity(0)), samples_us=times,
                median_us={name: statistics.median(t) for name, t in times.items()})


def paired_group(group, paths):
    """Pin the three programs for one ID to the same CPU, rotating first place."""
    base = read_batch(group, "baseline")
    rust = read_batch(group, "rust")
    inputs("repairs" if group == "repairs" else "original")
    cpus = sorted(os.sched_getaffinity(0))
    keys = [k for k, r in base.items() if accepted(r) and accepted(rust[k])
            and max(r["elapsed_us"], rust[k]["elapsed_us"]) <= 500_000]
    if len(paths) != 3 or not 1 <= len(cpus) <= 8:
        raise ValueError("expected three versions and one to eight pinned CPUs")

    def worker(i):
        os.sched_setaffinity(0, {cpus[i]})
        return [repeat(group, k, paths, 3) for k in keys[i::len(cpus)]]

    with ThreadPoolExecutor(len(cpus)) as pool:
        results = [r for chunk in pool.map(worker, range(len(cpus))) for r in chunk]
    if sorted(r["id"] for r in results) != sorted(keys):
        raise ValueError(group)
    (OUT / f"paired-{group}-{list(paths)[-1]}-inline.jsonl").write_text(
        "".join(json.dumps(r) + "\n" for r in results))
    print(f"> INFO: [paired] {group} {len(results)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("version")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--repeat", action="store_true")
    mode.add_argument("--paired", choices=["all", "original", "repairs"])
    args = parser.parse_args()
    paths = {"baseline": OUT / "baseline", "rust": RUST}
    if args.version != "baseline":
        paths[args.version] = OUT / args.version
    if args.paired:
        paired_group(args.paired, paths)
        return
    if args.repeat:
        if len(os.sched_getaffinity(0)) != 1:
            raise ValueError("pin repeats to one logical CPU")
        items = []
        for group in ("all", "original", "repairs"):
            data = {name: read_batch(group, name) for name in paths}
            for key, old in data["baseline"].items():
                rust = data["rust"][key]
                if not (accepted(old) and accepted(rust)):
                    continue
                # Freeze the low-speedup cohort before examining candidate timings.
                if rust["elapsed_us"] <= 1.35 * old["elapsed_us"]:
                    items.append((group, key))
        with (OUT / f"repeat-{args.version}-inline.jsonl").open("w") as stream:
            for group, key in items:
                print(json.dumps(repeat(group, key, paths, 6)), file=stream, flush=True)
        print(f"> INFO: [repeat] {len(items)}")
        return
    jobs = []
    for group in ("all", "original", "repairs"):
        cwd = inputs("repairs" if group == "repairs" else "original")
        items = records(cwd / "manifest.jsonl")
        jobs.extend((paths[args.version], group, r) for r in items if (r["task"] == "source") == (group != "all"))
    if len(jobs) != 1991:
        raise ValueError("unexpected workload count")
    with ThreadPoolExecutor(6) as pool:
        results = list(pool.map(lambda t: profile(*t), jobs))
    (OUT / f"profile-{args.version}-inline.jsonl").write_text("".join(json.dumps(r) + "\n" for r in results))
    print("> INFO: [profile]", dict(collections.Counter(r["group"] for r in results)))


if __name__ == "__main__":
    main()
