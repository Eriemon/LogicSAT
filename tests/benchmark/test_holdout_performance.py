"""Paired timing on sealed holdouts, including explicit unsupported results."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path
import tempfile

from test_acceptance import LOCK, frozen, identify, sha, worker


def measure_group(task):
    cpu, jobs, paths, out = task
    for index, row, left in jobs:
        with tempfile.TemporaryDirectory(dir=out) as tmp:
            pair = [Path(tmp)/name for name in ("left.sv", "right.sv")]
            pair[0].write_text(left)
            pair[1].write_text(row["right"])
            spec = (index, row["top"], row["fault"], pair, False, [])
            try:
                worker((cpu, [(index, spec)], paths, out))
            except (ValueError, TimeoutError) as error:
                # Leave an unscored receipt instead of a fabricated duration.
                with (out / f"case-{index:03d}.json").open("x") as stream:
                    print(json.dumps(dict(id=index, cpu=cpu, error=str(error))), file=stream)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for k in ("bundle", "rust_base", "rust", "rattle_base", "rattle", "out"):
        ap.add_argument(k, type=Path)
    ap.add_argument("--seal", required=True)
    args = ap.parse_args()
    frozen()
    if sha(args.bundle) != args.seal:
        raise ValueError("holdout seal mismatch")
    data = json.loads(args.bundle.read_bytes())
    paths = {k: p.resolve(strict=True) for k, p in vars(args).items()
             if k not in ("bundle", "out", "seal")}
    hashes = identify(paths)
    if data["lock"] != sha(LOCK) or data["binaries"] != {k: hashes[k] for k in ("rust", "rattle")}:
        raise ValueError("unexpected candidates or policy")
    cpus = sorted(os.sched_getaffinity(0))
    if len(cpus) > 12:
        ap.error("pin to at most twelve CPUs")
    jobs, keys = [], []
    for group in data["groups"]:
        i = group["source"]
        for pair in group["pairs"]:
            if "fault" not in pair:
                raise ValueError("incomplete oracle")
            left = data["sources"][i]["text"] if pair["left"] is None else pair["left"]
            jobs.append((len(jobs), pair, left))
            keys.append((i, pair["mode"]))
    out = args.out.resolve()
    out.mkdir(parents=True)
    receipt = dict(seal=args.seal, lock=sha(LOCK), binaries=hashes, keys=keys, cpus=cpus)
    (out / "inputs.json").write_text(json.dumps(receipt))
    with ProcessPoolExecutor(len(cpus)) as pool:
        list(pool.map(measure_group, [(c, jobs[i::len(cpus)], paths, out) for i, c in enumerate(cpus)]))
    frozen()
    if identify(paths) != hashes or sha(args.bundle) != args.seal or sha(LOCK) != receipt["lock"]:
        raise ValueError("measurement inputs changed")
    failed = 0
    with (out / "measurements.jsonl").open("xb") as stream:
        for i in range(len(jobs)):
            raw = (out / f"case-{i:03d}.json").read_bytes()
            record = json.loads(raw)
            if record["id"] != i:
                raise ValueError("case order mismatch")
            failed += int("error" in record)
            stream.write(raw)
    print("> INFO: [external] attempted", len(jobs), "unscored", failed)
    return int(failed > 0 or not jobs)


if __name__ == "__main__":
    raise SystemExit(main())
