"""Audit paired measurements without rerunning or discarding any case."""
import argparse
import json
import math
from pathlib import Path
from statistics import geometric_mean, median

from test_acceptance import LOCK, frozen, sha


def read_run(folder, keys, baseline, digest):
    info = json.loads((folder / "inputs.json").read_bytes())
    if info["lock"] != digest or info["baseline"] != baseline:
        raise ValueError("unexpected timing policy")
    names = {"rust_base", "rust", "rattle_base", "rattle"}
    if set(info["binaries"]) != names or not info["cpus"]:
        raise ValueError("incomplete run identity")
    rows = (folder / "measurements.jsonl").read_bytes().splitlines()
    if not keys or len(rows) != len(keys):
        raise ValueError("incomplete case list")
    ratios = {"rust": [], "rattle": []}
    for i, line in enumerate(rows):
        row = json.loads(line)
        if (row["index"], row["id"]) != (i, keys[i]) or row["cpu"] != info["cpus"][i % len(info["cpus"])]:
            raise ValueError(f"case or CPU mismatch at {i}")
        if set(row["samples"]) != names:
            raise ValueError(f"missing measurement at {i}")
        medians = {}
        for name, samples in row["samples"].items():
            if len(samples) != 32 or not all(
                s["valid"] is True and s["timeout"] is False and math.isfinite(s["ms"]) and s["ms"] > 0
                for s in samples
            ):
                raise ValueError(f"invalid run at {i} for {name}")
            medians[name] = median(s["ms"] for s in samples[1:])
        for tool in ratios:
            ratios[tool].append(medians[tool] / medians[tool + "_base"])
    return info, ratios


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paired", type=Path)
    parser.add_argument("crossover", type=Path)
    parser.add_argument("--lock", required=True, help="independently recorded policy SHA-256")
    args = parser.parse_args()
    if sha(LOCK) != args.lock:
        raise ValueError("policy digest mismatch")
    policy = frozen()
    from test_four_tools import cases

    keys = [case[0] for case in cases()]
    first, a = read_run(args.paired, keys, policy["baseline"], args.lock)
    second, b = read_run(args.crossover, keys, policy["baseline"], args.lock)
    if first["binaries"] != second["binaries"] or set(first["cpus"]) & set(second["cpus"]):
        raise ValueError("need the same binaries on disjoint CPU sets")
    failed = False
    for tool in a:
        means = [geometric_mean(v[tool]) for v in (a, b)]
        slower = [(key, x, y) for key, x, y in zip(keys, a[tool], b[tool]) if min(x, y) > 1]
        failed |= bool(slower) or max(means) > 1
        print("> INFO: [gate]", tool, "cases", len(keys), "geomean changes",
              *(f"{x-1:+.3%}" for x in means), "slower twice", len(slower))
        for key, x, y in slower:
            print("> WARNING: [gate]", tool, key, f"{x-1:+.3%}", f"{y-1:+.3%}")
    if failed:
        print("> ERR: [gate] performance non-regression not established")
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
