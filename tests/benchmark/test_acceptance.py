"""Pinned, fail-closed comparison of two LogicSAT builds on the existing corpus."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import random
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
LOCK = Path(__file__).with_name("acceptance.lock.json")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def frozen(root=ROOT):
    lock = json.loads(LOCK.read_bytes())
    mismatches = [path for path, digest in lock["frozen"].items() if sha(root / path) != digest]
    if mismatches:
        raise ValueError(f"frozen benchmark changed: {mismatches}")
    return lock


def identify(paths):
    return {name: sha(path) for name, path in paths.items()}


def profile(cmd, fault, flags):
    """Compare real dispatch with/without instrumentation. Do not time this as a benchmark."""
    import test_four_tools as driver

    env = dict(os.environ)
    env.pop("LOGICSAT_PROFILE", None)
    plain = subprocess.run(cmd, env=env, capture_output=True, timeout=120)
    env["LOGICSAT_PROFILE"] = "stages"
    diag = subprocess.run(cmd, env=env, capture_output=True, timeout=120)
    if (plain.returncode, plain.stdout) != (diag.returncode, diag.stdout):
        raise ValueError("profiling changed output")
    if not driver.valid(2, plain.returncode, plain.stdout.decode(), fault, Path.cwd(), bool(flags)):
        raise ValueError("unexpected CLI result")
    log = diag.stderr.decode()
    stages, = re.findall(r"^> INFO: \[profile\] ns (.*)$", log, re.M)
    elapsed, = re.findall(r"^> INFO: \[process\] main_ns=(\d+)$", log, re.M)
    return dict(main_ns=int(elapsed), stages=dict((k, int(v)) for k, v in re.findall(r"(\w+)=(\d+)", stages)),
                stdout_sha256=hashlib.sha256(plain.stdout).hexdigest(), code=plain.returncode)


def worker(job):
    import test_four_tools as driver

    cpu, jobs, paths, out = job
    os.sched_setaffinity(0, {cpu})
    os.environ.pop("LOGICSAT_PROFILE", None)
    origin = Path.cwd()
    for index, spec in jobs:
        key, top, fault, files, public, flags = spec
        with tempfile.TemporaryDirectory(dir=out) as tmp:
            work = Path(tmp)
            for src, name in zip(files, ("gold.sv", "gate.sv")):
                (work / name).write_bytes(src.read_bytes())
            args = driver.commands(work, top, public and fault, paths["rattle"], flags)[2][1:]
            os.chdir(work)
            try:
                record = dict(id=key, index=index, cpu=cpu, samples={k: [] for k in paths})
                order = list(paths)
                rng = random.Random(index)
                for turn in range(32):
                    if turn % 2 == 0:
                        rng.shuffle(order)
                    for name in order if turn % 2 == 0 else reversed(order):
                        cmd = [paths[name], *args]
                        result = driver.measure(2, cmd, work, turn, fault, 90 if public else 120)
                        record["samples"][name].append(result)
                        if not result["valid"]:
                            raise ValueError((key, name, turn, result))
                record["profiles"] = {k: profile([paths[k], *args], fault, flags)
                                      for k in ("rust", "rattle")}
            finally:
                os.chdir(origin)
        with (out / f"case-{index:03d}.json").open("x") as stream:
            print(json.dumps(record), file=stream)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("rust_base", "rust", "rattle_base", "rattle", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    lock = frozen()
    import test_four_tools as driver

    paths = {k: v.resolve(strict=True) for k, v in vars(args).items() if k != "output"}
    hashes = identify(paths)
    cpus = sorted(os.sched_getaffinity(0))
    if len(cpus) > 12:
        parser.error("pin to at most twelve CPUs")
    jobs = list(enumerate(driver.cases()))
    out = args.output.resolve()
    out.mkdir(parents=True)
    receipt = dict(baseline=lock["baseline"], binaries=hashes, lock=sha(LOCK), cpus=cpus)
    (out / "inputs.json").write_text(json.dumps(receipt, indent=2))
    with ProcessPoolExecutor(len(cpus)) as pool:
        list(pool.map(worker, [(cpu, jobs[i::len(cpus)], paths, out) for i, cpu in enumerate(cpus)]))
    if identify(paths) != hashes or sha(LOCK) != receipt["lock"] or frozen() != lock:
        raise ValueError("inputs changed during timing")
    with (out / "measurements.jsonl").open("xb") as stream:
        for index, spec in jobs:
            data = (out / f"case-{index:03d}.json").read_bytes()
            if json.loads(data)["id"] != spec[0]:
                raise ValueError("inconsistent result order")
            stream.write(data)
    print("> INFO: [acceptance] verified", len(jobs), "pairs with 31 measured runs and stage diagnostics")


if __name__ == "__main__":
    main()
