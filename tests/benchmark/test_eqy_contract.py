"""Independent EQY diagnostics. Never change the recorded benchmark verdict."""
import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import re
import subprocess

from test_four_tools import cases, commands, measure
from test_partition_bdd import check_partition


def prepare(folder, top, strict):
    """Compare only the declared interface, preserving definedness when requested."""
    text = (folder / "check.eqy").read_text()
    if strict:
        text = text.replace(f"prep -top {top}\nmemory_map\nopt_clean",
                            f"hierarchy -top {top}\nproc -noopt\nmemory_map\n"
                            "xprop -split-outputs -assume-def-inputs -required\nopt_clean")
    return text.replace("\nopt_clean", "\nopt_clean\nrename -hide")


def netlist(side, top):
    script = (f"read_verilog -sv {side}.sv; hierarchy -check -top {top}; "
              f"proc; flatten; opt; memory_map; opt; check -assert; write_json {side}-net.json")
    subprocess.run(["yosys", "-q", "-p", script], check=True, timeout=60)
    mod = json.loads(Path(f"{side}-net.json").read_bytes())["modules"][top]
    if any(not re.fullmatch(r"[A-Za-z_]\w*", name) for name in mod["ports"]):
        raise ValueError("unsupported port")
    return mod


def interface(mod):
    ports = mod["ports"]
    inputs = sorted((len(v["bits"]), name) for name, v in ports.items() if v["direction"] == "input")
    outputs = sorted((len(v["bits"]), name) for name, v in ports.items() if v["direction"] == "output")
    if len(inputs) != 2 or not outputs or len(ports) != 2 + len(outputs):
        raise ValueError("not a two-operand interface")
    if inputs[0][0] >= inputs[1][0]:
        raise ValueError("no narrower operand")
    return inputs, outputs


def boundaries(mod, wide, minimum):
    """Rank each real net by the lowest wide-input bit that can reach it."""
    ports = mod["ports"]
    ranks = {bit: 0 for port in ports.values() if port["direction"] == "input"
             for bit in port["bits"]}
    ranks.update({bit: i for i, bit in enumerate(reversed(ports[wide]["bits"]), 1)})
    ranks.update({"0": 0, "1": 0})
    cells = mod["cells"]
    sources = {}
    pending = {}
    drivers = set(ranks)
    for key, cell in cells.items():
        if cell["type"] not in {"$mux", "$not", "$logic_not", "$reduce_or", "$reduce_bool",
                                "$eq", "$ne", "$ge", "$gt", "$le", "$lt", "$or", "$and",
                                "$add", "$sub", "$xor", "$logic_and", "$logic_or", "$neg"}:
            raise ValueError(cell["type"])
        pins = cell["connections"]
        if set(pins["Y"]) & drivers or len(set(pins["Y"])) != len(pins["Y"]):
            raise ValueError("aliased driver")
        drivers.update(pins["Y"])
        sources[key] = [bit for name, bits in pins.items() if name != "Y" for bit in bits]
        pending[key] = cell
    for p in ports.values():
        if not set(p["bits"]) <= drivers:
            raise ValueError("undriven port")
    cell_rank = {}
    while pending:
        before = len(pending)
        for key, cell in list(pending.items()):
            if all(i in ranks for i in sources[key]):
                level = max(ranks[i] for i in sources[key])
                cell_rank[key] = level
                ranks.update(dict.fromkeys(cell["connections"]["Y"], level))
                del pending[key]
        if before == len(pending):
            raise ValueError("cycle, unknown or undriven input")
    crossing = {i for key, bits in sources.items() for i in bits if ranks[i] < cell_rank[key]}
    candidates = {}
    for key, cell in cells.items():
        level = cell_rank[key]
        bits = cell["connections"]["Y"]
        score = len(set(bits) & crossing)
        # Favor a state bus used by later arithmetic over an accumulated output.
        arithmetic = any(cell_rank[name] > level and cells[name]["type"] in ("$ge", "$sub", "$add")
                         and len(set(bits).intersection(inputs)) >= minimum
                         for name, inputs in sources.items())
        if (1 < level < len(ports[wide]["bits"]) and score >= minimum
                and cell["type"] in ("$mux", "$sub")):
            if level not in candidates or (arithmetic, score) > candidates[level][0]:
                candidates[level] = (arithmetic, score), bits
    return cell_rank, {level: bits for level, (_, bits) in candidates.items()}


def expose(mod, rank, cuts):
    """Break only forward edges. The producer is still observable before each cut."""
    ports = mod["ports"]
    next_id = 1 + max(i for cell in mod["cells"].values()
                      for bits in cell["connections"].values() for i in bits if isinstance(i, int))
    replacements = {}
    for level, bits in cuts.items():
        extra = list(range(next_id, next_id + len(bits)))
        next_id += len(bits)
        replacements.update({b: (level, e) for b, e in zip(bits, extra)})
        for prefix, direction, signals in [("prior", "input", extra), ("actual", "output", bits)]:
            name = prefix + str(level)
            if name in ports or name in mod["netnames"]:
                raise ValueError("cut name collision")
            ports[name] = {"direction": direction, "bits": signals}
            mod["netnames"][name] = {"hide_name": 0, "bits": signals, "attributes": {}}
    for key, cell in mod["cells"].items():
        for port, pins in cell["connections"].items():
            if port != "Y":
                for j, bit in enumerate(pins):
                    if bit in replacements and replacements[bit][0] < rank[key]:
                        pins[j] = replacements[bit][1]


def wrapper(side, mod, spec, cuts, span):
    """Check all data outputs and both parts of every inductive invariant."""
    ((m, small), (n, large)), outputs = spec
    params = [f"input [{n-1}:0] x", f"input [{m-1}:0] d"]
    body = []
    bind = [f".{large}(x)", f".{small}(d)" if cuts else f".{small}({m}'d0)"]
    for j, (w, name) in enumerate(outputs):
        params.append(f"output [{w-1}:0] y{j}")
        bind.append(f".{name}(y{j})")
    for i, bits in cuts.items():
        w = len(bits)
        if side == "gold" and w < m + 1:
            raise ValueError("signed remainder too narrow")
        params += [f"input [{m-1}:0] r{i}", f"input neg{i}",
                   f"output [{span-1}:0] value{i}", f"output bad_left{i}, bad_right{i}"]
        body += [f"wire [{w-1}:0] u{i} = r{i} < d ? r{i} : 0;",
                 f"wire [{w-1}:0] s{i};", f"wire [{w-1}:0] p{i};"]
        if side == "gold":
            body += [f"assign p{i} = neg{i} ? u{i}-d : u{i};",
                     f"wire [{w-1}:0] a{i} = s{i}[{w-1}] ? s{i}+d : s{i};",
                     f"assign bad_left{i} = (d!=0) && (a{i}>=d);", f"assign bad_right{i} = 0;"]
        else:
            body += [f"assign p{i} = u{i};", f"wire [{w-1}:0] a{i} = s{i};",
                     f"assign bad_right{i} = (d!=0) && (a{i}>=d);", f"assign bad_left{i} = 0;"]
        body.append(f"assign value{i} = (d!=0) ? a{i} : 0;")
        bind += [f".prior{i}(p{i})", f".actual{i}(s{i})"]
    if cuts:
        for j, (w, name) in enumerate(outputs):
            body += [f"wire [{w-1}:0] z{j};", f"assign y{j} = d!=0 ? z{j} : 0;"]
            bind[2+j] = f".{name}(z{j})"
    mod["attributes"] = {}
    Path(side+"-proof.json").write_text(json.dumps({"modules": {"circuit": mod}}))
    body.append("circuit dut("+",".join(bind)+");")
    Path(side+"-proof.sv").write_text("module contract("+",".join(params)+");\n"
                                      + "\n".join(body)+"\nendmodule\n")
    return (f"[{side}]\nread_json {side}-proof.json\nread_verilog -sv {side}-proof.sv\n"
            "prep -flatten -top contract\nrename -hide\n\n")


def compositional(top, limit):
    mods = [netlist(side, top) for side in ("gold", "gate")]
    spec = interface(mods[0])
    if interface(mods[1]) != spec:
        raise ValueError("mismatched ports")
    (m, _), (_, wide) = spec[0]
    info = [boundaries(mod, wide, m) for mod in mods]
    levels = sorted(set(info[0][1]) & set(info[1][1]))
    if not levels:
        raise ValueError("no compatible cuts")
    span = max(len(items[j]) for _, items in info for j in levels)
    result = {"levels": levels}
    for name, active, index in [("zero", [], 2), ("induction", levels, 3)]:
        config = ""
        for side, mod, (rank, available) in zip(("gold", "gate"), mods, info):
            cuts = {j: available[j] for j in active}
            expose(mod, rank, cuts)
            config += wrapper(side, mod, spec, cuts, span)
            for suffix in ("json", "sv"):
                Path(f"{name}-{side}.{suffix}").write_bytes(Path(f"{side}-proof.{suffix}").read_bytes())
        config += "[collect contract]\ngroup *\n\n[strategy simple]\nuse sat\ndepth 1\n"
        config = config.replace("gold-proof.", name+"-gold.").replace("gate-proof.", name+"-gate.")
        Path(name+".eqy").write_text(config)
        if not active:
            result[name] = measure(0, ["eqy", "-j", "1", name+".eqy"], Path.cwd(), index, False, limit)
            if not result[name]["valid"]:
                break
        else:
            directory = Path("eqy-3")
            with open("setup.log", "wb") as log:
                subprocess.run(["eqy", "-m", "-d", str(directory), name+".eqy"],
                               stdout=log, stderr=subprocess.STDOUT, check=True, timeout=limit)
            expected = {f"y{j}": w for j, (w, _) in enumerate(spec[1])}
            for j in levels:
                expected.update({f"value{j}": span, f"bad_left{j}": 1, f"bad_right{j}": 1})
            result["bdd"] = check_partition(directory, expected)
    return result


def diagnose(job):
    import test_integrity as integrity

    folder, spec, limit, rust, rattle = job
    key, top, fault, sources, public, flags = spec
    if public:
        raise ValueError("expected a dataset pair")
    folder.mkdir()
    previous = Path.cwd()
    os.chdir(folder)
    row = dict(id=key, top=top, expected="different" if fault else "equal", flags=flags)
    try:
        for src, target in zip(sources, ("gold.sv", "gate.sv")):
            Path(target).write_bytes(src.read_bytes())
        cmd = commands(folder, top, False, rattle, flags)
        cmd[2][0] = rust
        row["original"] = measure(0, cmd[0], folder, 0, fault, limit)
        raw = folder / "eqy-0"
        row["original_partition"] = (raw / "partition.list").read_text().strip()
        row["original_verdict"] = "PASS" if (raw/"PASS").exists() else "FAIL" if (raw/"FAIL").exists() else "unknown"
        row["differing_nets"] = {}
        for log in (raw / "strategies").rglob("run.log"):
            nets = {}
            for side, net, value in re.findall(r"^\s*1\s+\\(gold|gate)\.__po_(\w+)\s+(-?\d+)",
                                               log.read_text(), re.M):
                nets.setdefault(net, {})[side] = int(value)
            row["differing_nets"].update({k: v for k, v in nets.items() if len(set(v.values())) > 1})
        for name, args in zip(("rust", "rattle"), cmd[2:]):
            result = subprocess.run(args, capture_output=True, text=True, timeout=limit)
            Path(name+".log").write_text(result.stdout + result.stderr)
            row[name] = integrity.valid(2, result.returncode, result.stdout, fault, folder, bool(flags))
            if fault and row[name]:
                row[name+"_replay"] = integrity.replay(folder, top, [folder/"gold.sv", folder/"gate.sv"],
                                                       flags, result.stdout)
                row["witness"] = result.stdout
        Path("ports.eqy").write_text(prepare(folder, top, bool(flags)))
        row["ports"] = measure(0, ["eqy", "-j", "1", "ports.eqy"], folder, 1, fault, limit)
        row["ports_partition"] = (folder/"eqy-1"/"partition.list").read_text().strip()
        row["method"] = "xprop" if flags else "ports"
        proved = row["ports"]["valid"]
        # Never replace an actual counterexample by a weaker test.
        if row["ports"]["timeout"] and not flags:
            proof = compositional(top, limit)
            row["proof"] = proof
            proved = proof["zero"]["valid"] and proof.get("bdd", {}).get("status") == "proved"
            row["method"] = "EQY partition + BDD"
            proved = proved and not fault
        row["resolved"] = (proved and row["rust"] and row["rattle"] and
                           all(row.get(k+"_replay") == "confirmed" for k in ("rust", "rattle") if fault))
    except (OSError, KeyError, ValueError, RuntimeError, subprocess.SubprocessError) as err:
        row.update(resolved=False, error=str(err))
    finally:
        os.chdir(previous)
    (folder/"receipt.json").write_text(json.dumps(row, indent=2))
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("prior", "rust", "rattle", "output"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--limit", type=int, default=120)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    old = list(map(json.loads, args.prior.read_bytes().splitlines()))
    specs = list(cases())
    if len(specs) != len(old) or any((x["id"], x["top"], x["fault"], x["flags"]) !=
                                     (s[0], s[1], s[2], s[5]) for x, s in zip(old, specs)):
        raise ValueError("inconsistent prior cases")
    out = args.output.resolve()
    out.mkdir(parents=True)
    selected = [(out / r["id"], spec, args.limit, args.rust.resolve(strict=True),
                 args.rattle.resolve(strict=True)) for spec, r in zip(specs, old)
                if r["ms"]["EQY"] is None and not r["samples"]["EQY"][-1]["timeout"]]
    if not selected:
        raise ValueError("no EQY conflicts")
    with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(diagnose, selected))
    (out/"results.json").write_text(json.dumps(rows, indent=2))
    print("> INFO: [eqy] resolved", sum(r["resolved"] for r in rows), "of", len(rows))
    return int(not all(r["resolved"] for r in rows))


if __name__ == "__main__":
    raise SystemExit(main())
