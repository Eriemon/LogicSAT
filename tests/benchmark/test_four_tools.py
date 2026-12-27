"""Measure the eight README checks and all combinational pairs in the dataset."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
from queue import Empty, Queue
import signal
import statistics
import subprocess
import sys
import time
import tempfile

from test_dataset_json import inputs

ROOT = Path(__file__).resolve().parents[2]
RUST = ROOT / "results/source_release/bin/logicsat-linux-x86_64-musl"
OUT = ROOT / "results/rattle/comparison"
TOOLS = ("EQY", "Yosys SAT", "LogicSAT-rust", "LogicSAT-rattle")


def cases():
    for top, fault in itertools.product(("sat_mac", "shift32", "rr8", "secded13"), (False, True)):
        files = [ROOT / "tests/complex_rtl" / f"test_{s}.sv" for s in ("gold", "gate")]
        yield top + ("/fault" if fault else "/proof"), top, fault, files, True, []
    data = inputs()
    rows = [json.loads(s) for s in (data / "manifest.jsonl").read_text().splitlines()]
    pairs = [r for r in rows if r["task"] == "equiv" and r["origin"].get("kind") == "comb"]
    if len(pairs) != 506 or len({r["id"] for r in pairs}) != len(pairs):
        raise ValueError("incomplete combinational manifest")
    for r in pairs:
        cmd, top, a, sep, b, *flags = r["argv"]
        if (cmd, sep) != ("equiv", "--") or not re.fullmatch(r"[a-zA-Z_]\w*", top):
            raise ValueError(r["id"])
        if flags not in ([], ["-enable_undef", "-set-def-inputs"]):
            raise ValueError(flags)
        files = [data / a, data / b]
        for path in files:
            if path.parent != data / "files" or hashlib.sha256(path.read_bytes()).hexdigest() != path.stem:
                raise ValueError(path)
        yield r["id"], top, r["expect"] == "counterexample", files, False, flags


def commands(folder, top, inject, binary, public, flags):
    flag = "-DINJECT_FAULT=1 " if inject else ""
    gold = f"read_verilog -sv gold.sv\nprep -top {top}"
    gate = f"read_verilog -sv {flag}gate.sv\nprep -top {top}"
    # Lower ROMs before SAT import in the defined-input suite. Both sides
    # receive the same operation, including when EQY prepares its partitions.
    if flags or top.startswith(("div_", "divider_")):
        gold += "\nmemory_map\nopt_clean"
        gate += "\nmemory_map\nopt_clean"
    collect = f"[collect {top}]\ngroup *\n\n" if not public or top == "rr8" else ""
    (folder / "check.eqy").write_text(
        f"[gold]\n{gold}\n\n[gate]\n{gate}\n\n{collect}[strategy simple]\nuse sat\ndepth 1\n")
    # Stashing only the renamed top otherwise loses instantiated helpers.
    gold = gold.replace("prep -top ", "prep -flatten -top ")
    gate = gate.replace("prep -top ", "prep -flatten -top ")
    (folder / "check.ys").write_text(
        f"{gold}\nrename {top} gold\ndesign -stash original\n{gate}\nrename {top} gate\n"
        "design -copy-from original gold\nmiter -equiv -flatten gold gate miter\n"
        f"prep -top miter\nsat {' '.join(flags)} -prove trigger 0 -verify\n")
    args = ["equiv", top, "gold.sv", "--", "gate.sv", *flag.split(), *flags, "-verify"]
    return [["eqy", "-j", "1", "check.eqy"], ["yosys", "-Q", "-T", "-s", "check.ys"],
            [RUST, *args], [binary, *args]]


def valid(which, rc, log, fault, work, strict_x):
    if which == 0:
        state = "FAIL" if fault else "PASS"
        if rc != (2 if fault else 0) or f"DONE ({state}," not in log or not (work / state).is_file():
            return False
        if not fault:
            return "Successfully proved designs equivalent" in log
        return any("model found for base case: FAIL!" in p.read_text()
                   for p in (work / "strategies").rglob("run.log"))
    if which == 1:
        if fault:
            return rc == 1 and "proof did fail" in log and bool(re.search(r"\\trigger\s+1\s+", log))
        return rc == 0 and "no model found: SUCCESS!" in log
    states = [s for s in log.splitlines() if s.startswith("s ")]
    if not fault:
        return rc == 0 and states == ["s EQUIVALENT"]
    alphabet = "[01x]" if strict_x else "[01]"
    outputs = re.findall(rf"^v 1 \S+ gold=({alphabet}+) gate=({alphabet}+)$", log, re.MULTILINE)
    return (rc == 1 and states == ["s COUNTEREXAMPLE"] and "c first_diff frame=1 " in log
            and any(len(a) == len(b) and a != b for a, b in outputs))


def stop_session(proc):
    # EQY starts make in a separate process group. Stop the whole private
    # session, including strategy workers, without targeting unrelated jobs.
    sid = proc.pid
    try:
        os.killpg(sid, signal.SIGSTOP)
    except ProcessLookupError:
        pass
    for entry in Path("/proc").glob("[0-9]*"):
        pid = int(entry.name)
        try:
            if pid != sid and os.getsid(pid) == sid and os.getpgid(pid) == pid:
                os.killpg(pid, signal.SIGKILL)
        except ProcessLookupError:
            continue
    try:
        os.killpg(sid, signal.SIGKILL)
    except ProcessLookupError:
        pass


def measure(which, args, folder, index, fault, limit):
    work = folder / f"eqy-{index}"
    cmd = [*args[:-1], "-d", work.name, args[-1]] if which == 0 else args
    start = time.perf_counter_ns()
    proc = subprocess.Popen(cmd, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            start_new_session=True)
    try:
        output = proc.communicate(timeout=limit)[0]
        timeout = False
    except subprocess.TimeoutExpired:
        stop_session(proc)
        output = proc.communicate()[0]
        timeout = True
    ms = (time.perf_counter_ns() - start) / 1e6
    (folder / f"{index}-{which}.log").write_bytes(output)
    ok = not timeout and valid(which, proc.returncode, output.decode(errors="replace"), fault, work, "-enable_undef" in args)
    return dict(ms=ms, valid=ok, timeout=timeout, code=proc.returncode,
                diagnostic="" if ok else output[-400:].decode(errors="replace"))


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    start, stop = map(int, sys.argv[2:4])
    cpus = sorted(os.sched_getaffinity(0))
    if not 1 <= len(cpus) <= 16:
        raise ValueError("pin the runner to 1–16 logical CPUs")
    root = OUT / ("inline-" + binary.name)
    root.mkdir(parents=True, exist_ok=True)
    versions = {p.name: [p.stat().st_size, hashlib.sha256(p.read_bytes()).hexdigest()]
                for p in (RUST, binary)}
    jobs = Queue()
    for i, spec in enumerate(cases()):
        if start <= i < stop:
            jobs.put((i, spec))

    def run(pos, spec):
        result = root / f"job-{pos:03d}.json"
        if result.exists():
            raise FileExistsError(result)
        with tempfile.TemporaryDirectory(prefix=f"check-{pos:03d}-", dir=root) as tmp:
            row = benchmark(pos, spec, Path(tmp))
        result.write_text(json.dumps(row) + "\n")
        print("> INFO: [timing]", row["id"], row["ms"], flush=True)

    def benchmark(pos, spec, folder):
        key, top, fault, sources, public, flags = spec
        for src, target in zip(sources, ("gold.sv", "gate.sv")):
            (folder / target).write_bytes(src.read_bytes())
        cmds = commands(folder, top, public and fault, binary, public, flags)
        samples = {name: [] for name in TOOLS}
        for i in range(8 if public else 4):
            for j in range(4):
                k = (i + j + pos) % 4
                history = samples[TOOLS[k]]
                if history and not history[-1]["valid"]:
                    continue
                history.append(measure(k, cmds[k], folder, i, fault, 90 if public else 12))
        times = {k: statistics.median(v["ms"] for v in vals[1:])
                 if len(vals) == (8 if public else 4) and all(v["valid"] for v in vals) else None
                 for k, vals in samples.items()}
        row = dict(id=key, top=top, flags=flags, public=public, fault=fault, samples=samples, ms=times,
                   binaries=versions, cpu=sorted(os.sched_getaffinity(0)), index=pos)
        return row

    def worker(cpu):
        # On Linux PID zero selects the calling thread. Each child inherits
        # that thread's affinity and all four tools for the pair run serially.
        os.sched_setaffinity(0, {cpu})
        while True:
            try:
                pos, spec = jobs.get_nowait()
            except Empty:
                return
            run(pos, spec)

    with ThreadPoolExecutor(len(cpus)) as pool:
        list(pool.map(worker, cpus))


if __name__ == "__main__":
    main()
