"""Compare original HDL edges with independently evaluated Rattle BLIF truth tables."""
from pathlib import Path
import json
import random
import subprocess
import tempfile
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmark"))
from test_dataset_json import inputs

EXE = Path(sys.argv[1]).resolve()
OUT = Path("results/rattle/sources")
CASES = {
    "adaaf9e6": ("presetn", 0, ("pclk",), ("control_register", "train_history")),
    "7f4965b6": ("presetn", 0, ("pclk",), ("error_flag",)),
    "a0237d89": ("reset", 1, ("clk",), ("visit_pending", "right_visit_pending")),
    "ba0a44cc": ("rst_n", 0, ("clk_A", "clk_B"), ("a_count", "b_count")),
    "3b67b162": ("rst", 1, ("clk",), ("pass_cnt", "pair_idx", "done")),
}


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def ports(keys):
    widths = {}
    for key in keys:
        name, k = key.rsplit("_", 1)
        widths[name] = max(widths.get(name, 0), int(k)+1)
    return widths


def evaluate(lines, vectors):
    """Use one Python integer per net, one independent bit per stimulus."""
    full = (1 << len(vectors)) - 1
    nets = {}
    for key in lines[1].split()[1:]:
        name, k = key.rsplit("_", 1)
        nets[key] = sum(((row[name] >> int(k)) & 1) << i for i, row in enumerate(vectors))
    i = 3
    while lines[i] != ".end":
        kind, *args, dest = lines[i].split()
        require(kind == ".names" and dest not in nets, lines[i])
        i += 1
        result = 0
        while not lines[i].startswith("."):
            *pattern, high = lines[i].split()
            bits = "".join(pattern)
            require(high == "1" and len(bits) == len(args) and set(bits) <= {"0", "1"}, lines[i])
            cube = full
            for bit, pin in zip(bits, args):
                cube &= nets[pin] if bit == "1" else full ^ nets[pin]
            result |= cube
            i += 1
        nets[dest] = result
    return nets


def replay(work, row, fields):
    reset, active, clocks, targets = fields
    path = (inputs() / row["file"]).resolve()
    lines = subprocess.check_output([EXE, "blif", "-hierarchy-top", path], text=True, timeout=20).splitlines()
    top = lines[0].split()[1]
    widths = ports(lines[1].split()[1:])
    outputs = ports(lines[2].split()[1:])
    pins = {k[2:]: n for k, n in widths.items() if k.startswith("i_")}
    watch = sorted(k[2:] for k in outputs if k.startswith("o_"))
    tb = ["module tb;"]
    for pin, width in pins.items():
        tb.append(f"reg [{width-1}:0] {pin};")
    tb.append(top + " dut(" + ",".join(f".{k}({k})" for k in pins) + ");")
    tb.append("initial begin")
    vectors, events = [], []
    rng = random.Random(11679)
    for i in range(192):
        values = {k: rng.getrandbits(n) for k, n in widths.items()}
        mask = 1 + (i % ((1 << len(clocks))-1))
        do_reset = (i // 3) % 4 == 0
        for clk in clocks:
            values["i_"+clk] = 0
        values["i_"+reset] = 1-active
        if "i_pclk" in values:
            values.update(i_clk_gate_en=0, i_history_shift_valid=0, i_paddr=i % 4,
                          q_state=(i//4) % 3, i_pselx=1, i_penable=1, i_pwrite=1)
        if "q_search_state" in values:
            values["q_search_state"] = i % 5
            for var in ("i_root", "q_current_left_node", "q_current_right_node", "q_sp_left", "q_sp_right"):
                values[var] %= 15
        for key, n in widths.items():
            if key.startswith("i_"):
                tb.append(f"{key[2:]}={n}'h{values[key]:x};")
        tb.append("#1;")
        for key, n in widths.items():
            if key.startswith("q_$storage_"):
                values[key] = 0
            elif key.startswith("q_"):
                tb.append(f"dut.{key[2:]}={n}'h{values[key]:x};")
        tb.append("#1;")
        pre = ", ".join("dut."+name for name in watch)
        tb.append('$write("' + "%b "*len(watch) + '", ' + pre + ');')
        if do_reset:
            tb.append(f"{reset}={active};")
        else:
            for j, clk in enumerate(clocks):
                if mask & (1 << j):
                    tb.append(f"{clk}=1;")
        tb.append('#1; $display("' + " ".join(["%b"]*len(targets)) + '", '
                  + ", ".join("dut."+k for k in targets) + ');')
        events.append((mask, do_reset))
        vectors.append(values)
    tb += ["$finish;", "end", "endmodule"]
    bench = work / "probe.sv"
    bench.write_text("\n".join(tb))
    image = work / "sim"
    subprocess.run(["iverilog", "-g2012", "-s", "tb", "-o", image, path, bench],
                   check=True, capture_output=True, timeout=20)
    log = subprocess.check_output(["vvp", image], text=True, timeout=20).splitlines()
    log = [line.split() for line in log if line.strip() and set(line) <= set("01xz ")]
    require(len(log) == len(vectors), (top, len(log)))
    # Outputs are sampled before asserting asynchronous reset or clock.
    before = evaluate(lines, vectors)
    for values, (_, do_reset) in zip(vectors, events):
        if do_reset:
            values["i_"+reset] = active
    after = evaluate(lines, vectors)
    changed = {target: 0 for target in targets}
    for i, (mask, do_reset) in enumerate(events):
        def word(table, prefix):
            return sum(((table[f"{prefix}_{j}"] >> i) & 1) << j for j in range(outputs[prefix]))

        require(len(log[i]) == len(watch)+len(targets), (i, log[i]))
        for idx, name in enumerate(watch):
            actual = log[i][idx]
            require(set(actual) <= {"0", "1"} and int(actual, 2) == word(before, "o_"+name),
                    (top, i, "output", name, actual, word(before, "o_"+name)))
        for idx, name in enumerate(targets):
            prior = vectors[i]["q_"+name]
            if "d_"+name in outputs:
                value = word(after, "d_"+name)
            elif len(clocks) == 2:
                # Original processes 0 and 3 observe A, 1 and 2 observe B.
                data = 3 if name == "a_count" else 2
                other = 1 if name == "a_count" else 0
                writes = []
                for proc in (data, other):
                    event = 1 if proc in (0, 3) else 2
                    if do_reset or mask & event:
                        updated = word(after, f"e{proc}_next:{name}")
                        if do_reset or proc == data:
                            writes.append(updated)
                        else:
                            require(updated == prior, (top, i, name, "spurious write"))
                require(len(set(writes)) <= 1, (top, i, name, writes))
                value = writes[0] if writes else prior
            else:
                keys = [k for k in outputs if k.endswith("_next:"+name)]
                require(len(keys) == 1, keys)
                value = word(after, keys[0])
            actual = log[i][idx+len(watch)]
            require(set(actual) <= {"0", "1"} and int(actual, 2) == value, (top, i, name, actual, value))
            changed[name] += int(value != prior and not do_reset)
    require(all(changed.values()), changed)
    return dict(id=row["id"], top=top, vectors=len(vectors), resets=sum(x[1] for x in events),
                before=watch, after=targets, data_changes=changed)


def regression(work):
    header = "module m(input a,b,r,d,output reg [7:0] y);"
    first = "always @(posedge a or negedge r) if(!r) y<=0;"
    second = "always @(posedge a or negedge r) if(!r) y<=0;else y<=y+d;"
    other = second.replace("posedge a", "posedge b")
    trials = [
        (first + second, True),
        (second + first, True),
        (first + other, True),
        (first + second.replace("y<=0;", "y<=1;"), False),
        (first.replace("y<=0;", "y<=1;") + other, False),
        (first + "else y<=1;" + other, False),
        (first + "else y<=2;" + second, False),
        (first + other.replace("negedge r", "posedge r").replace("!r", "r"), False),
        ((first + second).replace("always", "always_ff"), False),
        (first + second.replace("always", "always_ff"), False),
        (first + second.replace("if(!r)", "if(d)"), False),
        (first.replace("y<=0;", "y[2]<=0;") + second, False),
        (first.replace("y<=0;", "y<=0;y<=1;").replace("if(!r)", "if(!r)begin ") + " end " + second, False),
    ]
    src = work / "event.sv"
    for i, (statements, ok) in enumerate(trials):
        src.write_text(header + statements + "endmodule")
        run = subprocess.run([EXE, "blif", "m", src], capture_output=True, timeout=5)
        require(run.returncode == (0 if ok else 2), (i, run.returncode, run.stderr[:300]))
        if ok:
            result = subprocess.run([EXE, "equiv-blif", "m", src], input=run.stdout, capture_output=True, timeout=5)
            require(result.returncode == 0 and b"_EQUIVALENT" in result.stdout, (i, result))
        else:
            require(not run.stdout and b"drivers" in run.stderr, (i, run.stderr))
    return len(trials)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=OUT) as directory:
        work = Path(directory).resolve()
        print(f"> INFO: [event] checks={regression(work)}", flush=True)
        records = []
        for row in map(json.loads, (inputs() / "manifest.jsonl").read_text().splitlines()):
            if row["task"] == "source" and Path(row["file"]).stem[:8] in CASES:
                records.append(replay(work, row, CASES[Path(row["file"]).stem[:8]]))
                print(json.dumps(records[-1]), flush=True)
        require(len(records) == len(CASES), records)
        (OUT / "replay.json").write_text(json.dumps(records, indent=2) + "\n")
