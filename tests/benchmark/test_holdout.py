"""Build and verify private, source-pinned combinational RTL holdouts."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import random
import re
import secrets
import subprocess
import tempfile

from test_acceptance import ROOT, LOCK, frozen, identify, sha


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def download(lock, path):
    """Fetch only approved blobs, never execute repository scripts or checkout hooks."""
    records = []
    for pin in lock["sources"]:
        result = subprocess.check_output(["gh", "api", "-H", "Accept: application/vnd.github.raw+json",
                                          f'repos/{pin["repository"]}/git/blobs/{pin["blob"]}'], timeout=60)
        text = result.decode()
        if digest(text) != pin["sha256"]:
            raise ValueError(pin["path"])
        records.append(dict(pin, text=text))
    with path.open("x", encoding="utf8") as stream:
        json.dump(records, stream, ensure_ascii=False)


def signature(s):
    """Ignore names, whitespace and comments when screening for close copies."""
    s = re.sub(r"/\*.*?\*/|//[^\n]*", "", s, flags=re.S)
    ids = {}
    tokens = re.findall(r"[A-Za-z_]\w*|\d+|\S", s)
    return digest(" ".join(ids.setdefault(t, f"n{len(ids)}") if t[0].isalpha() else t for t in tokens))


def screen(text, work):
    # No test benches, file-reading tasks, external includes or multi-clock designs.
    if re.search(r"\b(posedge|negedge|initial)\b|\x60include|\$(?!(?:clog2|signed|unsigned)\b)\w+", text):
        raise ValueError("outside combinational subset")
    (work/"input.sv").write_text(text)
    script = ("read_verilog -sv input.sv; hierarchy -check -auto-top; proc; flatten; "
              "opt; memory_map; opt; techmap; opt; aigmap; clean; check -assert; write_json graph.json")
    p = subprocess.run(["yosys", "-q", "-p", script], cwd=work, capture_output=True, timeout=45)
    if p.returncode:
        raise ValueError("elaboration: "+p.stderr.decode(errors="replace")[-200:])
    modules = json.loads((work/"graph.json").read_bytes())["modules"]
    if len(modules) != 1:
        raise ValueError("unflattened module")
    top, mod = next(iter(modules.items()))
    ports = mod["ports"]
    if not all(re.fullmatch(r"[a-zA-Z_]\w*", k) for k in [top, *ports]):
        raise ValueError("escaped port or top")
    if set(v["direction"] for v in ports.values()) != {"input", "output"}:
        raise ValueError("requires input and output")
    gates = {}
    for cell in mod["cells"].values():
        if cell["type"] == "$scopeinfo":
            continue
        if cell["type"] not in ("$_NOT_", "$_AND_"):
            raise ValueError("non-Boolean cell "+cell["type"])
        pins = cell["connections"]
        bit, = pins["Y"]
        if bit in gates:
            raise ValueError("duplicate driver")
        gates[bit] = tuple(pins["A"] + pins.get("B", []))
    if not gates:
        raise ValueError("no combinational cone")
    return top, ports, gates


def variants(top, ports, gates, rng):
    """Generate unlabelled modules. The caller obtains all labels from an independent miter."""
    def symbol():
        return f"w_{rng.getrandbits(64):016x}"

    def emit(mode):
        names = {b: f"1'b{b}" for b in ("0", "1")}
        header, outputs, inputs = [], [], []
        for k, port in ports.items():
            bits = port["bits"]
            w = len(bits)
            header.append(f'{port["direction"]} [{w-1}:0] {k}')
            for i, b in enumerate(bits):
                ref = f"{k}[{i}]"
                if port["direction"] == "input":
                    names[b] = ref
                    inputs.append(ref)
                else:
                    outputs.append((ref, b))
        body = [f"module {top}("+", ".join(header)+");"]
        todo = list(gates)
        rng.shuffle(todo)
        changed = rng.choice(todo)
        while todo:
            pending = []
            for bit in todo:
                pins = gates[bit]
                if not all(k in names for k in pins):
                    pending.append(bit)
                    continue
                args = [names[k] for k in pins]
                if rng.getrandbits(1):
                    args.reverse()
                if len(args) == 1:
                    expr = "~"+args[0]
                elif mode == "demorgan" and rng.getrandbits(1):
                    expr = f"~(~{args[0]} | ~{args[1]})"
                else:
                    expr = " & ".join(args)
                if mode == "internal" and bit == changed:
                    expr = f"~({expr})"
                if mode == "buffers" and rng.randrange(4) == 0:
                    expr = f"~(~({expr}))"
                names[bit] = symbol()
                body.append(f"wire {names[bit]} = {expr};")
            if len(pending) == len(todo):
                raise ValueError("cycle, unknown or undriven net")
            todo = pending
        j = rng.randrange(len(outputs))
        for i, (lhs, bit) in enumerate(outputs):
            if bit not in names:
                raise ValueError("undefined output")
            rhs = names[bit]
            if mode == "invert" and i == j:
                rhs = "~" + rhs
            if mode == "trigger" and i == j:
                tests = [pin if rng.getrandbits(1) else "~"+pin
                         for pin in rng.sample(inputs, min(10, len(inputs)))]
                rhs += " ^ (" + " & ".join(tests) + ")"
            body.append(f"assign {lhs} = {rhs};")
        return "\n".join(body+["endmodule", ""])

    base = emit("plain")
    yield "original", None, base
    for mode in ("rename", "demorgan", "buffers", "invert", "trigger", "internal"):
        alt = emit(mode)
        alias = symbol()
        # Both sides have anonymous and consistent port names.
        aliases = {k: symbol() for k in ports}
        aliases[top] = alias
        def rename(s):
            return re.sub(r"\b[A-Za-z_]\w*\b", lambda m: aliases.get(m[0], m[0]), s)
        x, y = rename(base), rename(alt)
        if rng.getrandbits(1):
            x, y = y, x
        yield mode, x, y


def oracle(folder, top, left, right):
    from test_four_tools import commands, valid

    (folder/"gold.sv").write_text(left)
    (folder/"gate.sv").write_text(right)
    args = commands(folder, top, False, None, [])[1]
    # Constant mismatches have no free model variables to display by default.
    script = folder / "check.ys"
    script.write_text(script.read_text().replace("-prove trigger", "-show trigger -prove trigger"))
    p = subprocess.run(args, cwd=folder, capture_output=True, timeout=60)
    log = (p.stdout + p.stderr).decode(errors="replace")
    for fault in (False, True):
        if valid(1, p.returncode, log, fault, folder, False):
            return fault
    raise ValueError("oracle inconclusive: "+log[-240:])


def derive(job):
    idx, record, seed = job
    result = dict(source=idx, pairs=[])
    try:
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            src = record["text"]
            # Escaped scalar names containing brackets cannot be used as
            # ordinary vector references. Rename tokens, never bit selects.
            aliases = {}
            def escape(match):
                return aliases.setdefault(match[0], "escaped_" + match[0][1:].encode().hex())
            src = re.sub(r"\\[A-Za-z_]\w*\[\d+\](?=\s)", escape, src)
            if any(v in record["text"] for v in aliases.values()):
                raise ValueError("alias collision")
            result["aliases"] = aliases
            top, ports, gates = screen(src, folder)
            result.update(top=top, gates=len(gates))
            rng = random.Random(seed)
            for mode, x, y in variants(top, ports, gates, rng):
                left = src if x is None else x
                module = top if x is None else x.split("(")[0].split()[1]
                if aliases and mode == "original":
                    mode, x = "escaped", left
                pair = dict(mode=mode, top=module, left=x, right=y)
                try:
                    fault = oracle(folder, module, left, y)
                    if mode != "internal" and fault != (mode in ("invert", "trigger")):
                        raise ValueError("unexpected transform semantics")
                    pair["fault"] = fault
                except (ValueError, subprocess.TimeoutExpired) as exc:
                    pair["error"] = str(exc)
                result["pairs"].append(pair)
    except (ValueError, subprocess.TimeoutExpired) as exc:
        result["error"] = str(exc)
    return result


def build(args, lock, binaries):
    records = json.loads(args.source.read_bytes())
    if len(records) != len(lock["sources"]):
        raise ValueError("source count")
    for pin, record in zip(lock["sources"], records):
        if any(record.get(k) != v for k, v in pin.items()) or digest(record["text"]) != pin["sha256"]:
            raise ValueError("source changed: "+pin["path"])
    previous = json.loads((ROOT/"dataset/logicsat-dataset.json").read_bytes())
    seen = {signature(r[k]) for group in ("original", "repairs") for r in previous[group]
            for k in ("gold", "gate", "source") if isinstance(r.get(k), str)}
    seen.update(signature(p.read_text()) for p in (ROOT/"tests/complex_rtl").glob("*.sv"))
    seed = secrets.randbits(128) if args.seed is None else args.seed
    jobs, excluded = [], []
    for i, record in enumerate(records):
        if not record["path"].endswith((".v", ".sv")):
            continue
        key = signature(record["text"])
        if key in seen:
            excluded.append(dict(source=i, error="duplicate normalized source"))
            continue
        seen.add(key)
        jobs.append((i, record, seed+i))
    with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
        groups = list(pool.map(derive, jobs))
    bundle = dict(seed=seed, binaries=binaries, lock=sha(LOCK), sources=records,
                  excluded=excluded, groups=groups)
    with args.bundle.open("x", encoding="utf8") as stream:
        json.dump(bundle, stream, ensure_ascii=False)
    print("> INFO: [holdout] seed", seed, "groups", len(groups),
          "pairs", sum(len(x["pairs"]) for x in groups), "sha256", sha(args.bundle))


def check(job):
    from test_integrity import replay
    from test_four_tools import valid

    idx, mode, top, left, right, fault, paths = job
    row = dict(source=idx, mode=mode, fault=fault)
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        files = [folder / (secrets.token_hex(10)+".sv") for _ in range(2)]
        files[0].write_text(left)
        files[1].write_text(right)
        replays = {}
        for name, path in paths.items():
            try:
                cmd = [path, "equiv", top, files[0].name, "--", files[1].name, "-verify"]
                p = subprocess.run(cmd, cwd=folder, env={"PATH": "/missing"}, timeout=60,
                                   capture_output=True, text=True)
                ok = valid(2, p.returncode, p.stdout, fault, folder, False)
                detail = dict(status=p.returncode, valid=ok, states=p.stdout.splitlines()[:2])
                if not ok:
                    detail["error"] = p.stderr[-240:]
                elif fault:
                    replays[name] = p.stdout
                row[name] = detail
            except subprocess.TimeoutExpired:
                row[name] = dict(valid=False, timeout=True)
        for name, stdout in replays.items():
            try:
                row[name]["replay"] = replay(folder, top, files, [], stdout)
            except subprocess.TimeoutExpired:
                row[name]["replay"] = "timeout"
            row[name]["valid"] = row[name]["replay"] == "confirmed"
    return row


def evaluate(args, paths, identities):
    payload = args.bundle.read_bytes()
    if hashlib.sha256(payload).hexdigest() != args.seal:
        raise ValueError("holdout differs from the independently stored seal")
    bundle = json.loads(payload)
    if bundle["binaries"] != identities or bundle["lock"] != sha(LOCK):
        raise ValueError("different binaries or policy; create a fresh holdout")
    jobs = []
    missing = []
    for group in bundle["groups"]:
        if "error" in group:
            continue
        idx = group["source"]
        for pair in group["pairs"]:
            if "fault" not in pair:
                missing.append((idx, pair["mode"]))
                continue
            left = pair["left"] if pair["left"] is not None else bundle["sources"][idx]["text"]
            jobs.append((idx, pair["mode"], pair["top"], left, pair["right"], pair["fault"], paths))
    if not jobs:
        raise ValueError("no independent cases")
    failures = 0
    with args.output.open("x") as out, concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
        print(json.dumps(dict(bundle=args.seal, binaries=identities, missing=missing)), file=out)
        for row in pool.map(check, jobs):
            print(json.dumps(row), file=out, flush=True)
            failures += sum(not row[name]["valid"] for name in paths)
    if identify(paths) != identities:
        raise ValueError("binaries changed")
    print("> INFO: [holdout] pairs", len(jobs), "missing labels", len(missing), "failed calls", failures)
    return int(bool(missing or failures))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode", choices=("download", "build", "verify"))
    ap.add_argument("source", type=Path)
    ap.add_argument("--rust", type=Path)
    ap.add_argument("--rattle", type=Path)
    ap.add_argument("--bundle", type=Path)
    ap.add_argument("--output", type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--seal", help="SHA-256 saved when building the holdout")
    ap.add_argument("--seed", type=int)
    args = ap.parse_args()
    lock = frozen()
    if args.mode == "download":
        download(lock, args.source)
        return 0
    if not (args.rust and args.rattle and args.bundle):
        ap.error("--rust, --rattle and --bundle are required")
    paths = {k: p.resolve(strict=True) for k, p in (("rust", args.rust), ("rattle", args.rattle))}
    identities = identify(paths)
    if args.mode == "build":
        build(args, lock, identities)
        return 0
    if not args.output or not args.seal:
        ap.error("--output and --seal are required for verify")
    return evaluate(args, paths, identities)


if __name__ == "__main__":
    raise SystemExit(main())
