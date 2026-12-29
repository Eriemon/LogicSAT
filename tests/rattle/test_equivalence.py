"""Cross-check the standalone CLI. Run from the repository root on Linux."""
import hashlib
import itertools
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

from test_sat import OUTPUT, inputs

ROOT = Path.cwd()
RATTLE = ROOT / "rattle/logicsat"
RUST = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "rust/target/release/logicsat"
GOLD = "tests/complex_rtl/test_gold.sv"
GATE = "tests/complex_rtl/test_gate.sv"
FIRST = dict(sat_mac=1, shift32=1, rr8=1, secded13=1, crc16_stream=2, elastic_pipe=4, dual_ram=2, fifo4=6)


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def execute(tool, args, expected, code=0):
    start = time.perf_counter_ns()
    proc = subprocess.run([tool, *args], capture_output=True, timeout=15)
    ms = (time.perf_counter_ns() - start) / 1e6
    lines = proc.stdout.decode().splitlines()
    status = [line for line in lines if line.startswith("s ")]
    if len(status) == 1 and status[0].startswith("s INDUCTIVE "):
        status = ["s INDUCTIVE"]
    require(proc.returncode == code and status == (["s " + e for e in expected] if expected else []),
            (tool, args, proc.returncode, lines[:5], proc.stderr[:300]))
    return ms, lines


def replay(tmp, top, lines, last):
    """Use Icarus on each original file. Check every bit before each rising edge."""
    frames = {i: {} for i in range(1, last + 1)}
    for line in lines:
        if line.startswith("v "):
            _, i, name, *bits = line.split()
            if last > 1 and (i == "0" or name in ("clk", "clk$sample")):
                continue
            require(name not in frames[int(i)], line)
            frames[int(i)][name] = [b.split("=")[-1] for b in bits]
    require(any(line.startswith(f"c first_diff frame={last} ") for line in lines), lines[:3])
    if last > 1:
        require("v 0 rst 1" in lines, top)
        for i in range(last+1):
            require(f"v {i} clk 0->1" in lines, (top, i))
    for side, path in enumerate([GOLD, GATE]):
        body = ["module tb;"]
        pins = []
        for name, values in frames[1].items():
            kind = "reg" if len(values) == 1 else "wire"
            body.append(f"{kind} [{len(values[0])-1}:0] {name};")
            pins.append(f".{name}({name})")
        if last > 1:
            pins.append(".clk(clk)")
            body.append("reg clk;")
        body += [f"{top} dut({','.join(pins)});", "initial begin"]
        if last > 1:
            body.append("clk=0; rst=1; #1; clk=1; #1; clk=0;")
        for i, pins in frames.items():
            require(pins.keys() == frames[1].keys(), top)
            for name, values in pins.items():
                if len(values) == 1:
                    body.append(f"{name}={len(values[0])}'b{values[0]};")
            body.append("#1;")
            differing = []
            for name, values in pins.items():
                if len(values) == 2:
                    val = values[side]
                    body.append(f"if ({name} !== {len(val)}'b{val}) $fatal(1,\"{top} {i} {name}\");")
                    if values[0] != values[1]:
                        differing.append(name)
            require(bool(differing) == (i == last), (top, i))
            if last > 1:
                body.append("clk=1; #1; clk=0;")
        require("signals=" + ",".join(differing) == lines[1].split()[-1], lines[1])
        body += ["$finish;", "end", "endmodule"]
        bench = tmp / "replay.sv"
        bench.write_text("\n".join(body))
        image = tmp / "sim"
        subprocess.run(["iverilog", "-g2012", "-s", "tb", "-o", image,
                        *(["-DINJECT_FAULT=1"] if side else []), path, bench], check=True, timeout=10)
        subprocess.run(["vvp", image], check=True, timeout=10, stdout=subprocess.PIPE)


def public(tmp):
    checks = []
    for top, last in FIRST.items():
        for fault in (False, True):
            mode = "induct" if last > 1 and not fault else "equiv"
            args = [mode, top, GOLD, "--", GATE]
            if fault:
                args.append("-DINJECT_FAULT=1")
            if last > 1:
                args += ["-reset", "rst", "1"]
                if fault:
                    for exe in (RATTLE, RUST):
                        execute(exe, args + ["-seq", str(last-1), "-verify"], [f"BOUNDED {last-1}"])
                    args += ["-seq", "10"]
            args.append("-verify")
            expected = "COUNTEREXAMPLE" if fault else "INDUCTIVE" if last > 1 else "EQUIVALENT"
            for exe in (RATTLE, RUST):
                _, lines = execute(exe, args, [expected], int(fault))
                if fault and exe == RATTLE:
                    replay(tmp, top, lines, last)
            checks.append((top, fault, args, expected))
    return checks


def adversarial(tmp):
    a, b = tmp / "a.sv", tmp / "b.sv"
    head = "module m(input [3:0] a,b, output [4:0] y); "
    a.write_text(head + "assign y=a+b; endmodule")
    args = ["equiv", "m", str(a), "--", str(b), "-verify"]
    for source in ["assign y=a;", "assign y=(a+b)^5'd16;", "assign y=(a+b)&5'd15;"]:
        b.write_text(head + source + " endmodule")
        execute(RATTLE, args, ["COUNTEREXAMPLE"], 1)
    # The general path handles constants, division and out-of-range selects
    # using the same default two-state interpretation as the Rust release.
    for source in ["assign y=5'bx;", "assign y=a[4];", "assign y=a/b;", "assign y=a[b];"]:
        b.write_text(head + source + " endmodule")
        for tool in (RUST, RATTLE):
            execute(tool, args, ["COUNTEREXAMPLE"], 1)
    for source in ["", "assign y=missing;", "assign y=a; assign y=b;"]:
        b.write_text(head + source + " endmodule")
        execute(RATTLE, args, [], 2)
        # Matching tokens must not turn invalid RTL into a proof.
        for extra in ([], ["-timeout", "10"]):
            execute(RATTLE, ["equiv", "m", str(b), "--", str(b), "-verify", *extra], [], 2)
    for extra in ([], ["-timeout", "10"]):
        b.write_text("// candidate\n" + a.read_text())
        execute(RATTLE, args + extra, ["EQUIVALENT"])
        b.write_text(a.read_text() + "\n" + a.read_text())
        execute(RATTLE, args + extra, [], 2)
        b.write_bytes(a.read_bytes() + b"\n// \xff")
        execute(RATTLE, args + extra, [], 2)
    # The selected module can differ even with the same source file.
    execute(RATTLE, ["equiv", "shift32", GATE, "--", GATE, "-DINJECT_FAULT=1", "-verify"],
            ["COUNTEREXAMPLE"], 1)
    b.write_text(head + "assign y=b+a; endmodule")
    execute(RATTLE, args, ["EQUIVALENT"])
    execute(RATTLE, args + ["-not-a-flag"], [], 2)
    reg = head.replace("output ", "output reg ")
    for form in ("always @(a,b) y <= a+b;", "always_comb {y[4],y[3:0]} = b+a;",
                 "always @* if ((0-1)<0) y=a+b; else y=0;"):
        b.write_text(reg + form + " endmodule")
        execute(RATTLE, args, ["EQUIVALENT"])
    b.write_text(reg + "always @(a) y=a+b; endmodule")
    for tool in (RUST, RATTLE):
        execute(tool, args, ["EQUIVALENT"])
    for form in ("always @(a,b) begin y<=a; y<=y+b; end",
                 "always @* if(a) y=b;", "always @* case(a) 4'd0:y=b; endcase"):
        b.write_text(reg + form + " endmodule")
        execute(RATTLE, args, [], 2)
    b.write_text("module m #(parameter W=4)(input [W-1:0] a,b, output [W:0] y); "
                 "assign y=(a+b) + ((W-5)<0 ? 0 : 1); endmodule")
    execute(RATTLE, args, ["EQUIVALENT"])
    # A rare difference that is missed by simple all-zero and all-one probes.
    wide = "module m(input [31:0] a, output y); assign y="
    a.write_text(wide + "1'b0; endmodule")
    b.write_text(wide + "a==32'h76a24de9; endmodule")
    _, lines = execute(RATTLE, args, ["COUNTEREXAMPLE"], 1)
    require("v 1 a " + format(0x76A24DE9, "032b") in lines, lines)
    sync = "module m(input clk,rst,a, output reg y); always @(posedge clk) if(rst) y<=0; else y<="
    a.write_text(sync + "a; endmodule")
    b.write_text(sync + "~a; endmodule")
    for exe in (RUST, RATTLE):
        _, lines = execute(exe, ["induct", *args[1:], "-reset", "rst", "1"], [], 1)
        require(any(line.startswith("UNKNOWN") for line in lines), lines)

    # Reassociation is valid modulo the result width. Duplicated terms,
    # dropped carries and a difference on a second port must survive.
    network = (
        "module m(input [7:0] a,b,c,output [8:0] y,output flag); "
        "wire [7:0] part [0:2]; genvar j; "
        "generate for(j=0;j<3;j=j+1) begin : copy "
        "assign part[j]=(j==0)?a:((j==1)?b:c); end endgenerate "
        "wire [7:0] low=part[0]+part[1]; "
        "assign y=part[0]+part[1]+part[2]; assign flag=a[0]; endmodule"
    )
    a.write_text(network)
    for expr, fault, equivalent in [
        ("part[2]+(part[1]+part[0])", False, True),
        ("part[2]+(part[1]+part[1])", False, False),
        ("part[2]+low", False, False),
        ("part[2]+(part[1]+part[0])", True, False),
    ]:
        other = network.replace("part[0]+part[1]+part[2]", expr)
        b.write_text(other.replace("flag=a[0]", "flag=a[1]") if fault else other)
        for exe in (RUST, RATTLE):
            execute(exe, args, ["EQUIVALENT" if equivalent else "COUNTEREXAMPLE"], int(not equivalent))


def arithmetic_paths(tmp):
    """Check the fast and general routes on the same functions and loop limits."""
    a, b = tmp / "left.sv", tmp / "right.sv"
    cmd = ["equiv", "m", str(a), "--", str(b), "-verify"]
    # Compare every output bit against modular two's-complement addition.
    # Omitting the increment must fail, including for a one-bit word.
    for width in (1, 3, 7, 13, 24, 33, 65):
        header = f"module m(input [{width-1}:0] x,z, output [{width-1}:0] y); "
        a.write_text(header + "assign y=x-z; endmodule")
        for delta in (1, 0):
            b.write_text(header + f"assign y=x+(~z)+{width}'d{delta}; endmodule")
            for tool in (RUST, RATTLE):
                execute(tool, cmd, ["EQUIVALENT" if delta else "COUNTEREXAMPLE"], 1-delta)

    # The index sequence is constant but only the even bits are copied.
    header = "module m(input [9:0] x, output reg [9:0] y); "
    a.write_text(header + "integer j; always @* begin y=0; "
                 "for(j=0;j<10;j=j+2) y[j]=x[j]; end endmodule")
    for mask in (341, 85):
        b.write_text(header + f"always @* y=x & 10'd{mask}; endmodule")
        for tool in (RUST, RATTLE):
            execute(tool, cmd, ["EQUIVALENT" if mask == 341 else "COUNTEREXAMPLE"], int(mask != 341))

    header = "module m(input [31:0] a,output reg [5:0] y);"
    a.write_text(header + "integer j; always @* begin y=0; "
                 "for(j=0;j<32;j=j+1) y=y+a[j]; end endmodule")
    for end in (32, 31):
        b.write_text(header + "always_comb begin y=0; "
                     f"for(int j=0;j<{end};j++) y=y+a[j]; end endmodule")
        for tool in (RUST, RATTLE):
            _, lines = execute(tool, cmd, ["EQUIVALENT" if end == 32 else "COUNTEREXAMPLE"], int(end == 31))
            if end == 31:
                require(any(line.startswith("v 1 a 1") for line in lines), lines)

    # A free module input must be read in the current scope. A local-only
    # function can omit the outer bindings even when called repeatedly.
    header = "module m(input [7:0] a,b, input c, output [7:0] y);"
    a.write_text(header + "assign y=(a^b) ^ {8{c}}; endmodule")
    for bit in ("c", "1'b0"):
        b.write_text(header + "function automatic [7:0] invert(input [7:0] t); "
                     "invert=~t; endfunction function automatic [7:0] mask(input [7:0] t); "
                     "mask=t ^ {8{" + bit + "}}; endfunction "
                     "assign y=mask(invert(a)^invert(b)); endmodule")
        for tool in (RUST, RATTLE):
            execute(tool, cmd, ["EQUIVALENT" if bit == "c" else "COUNTEREXAMPLE"], int(bit != "c"))

    # Force the general path. An addition of two one-bit comparison
    # results wraps to zero, unlike a 32-bit integer sum.
    a.write_text(header + "assign y={7'b0,a[0]}; endmodule")
    for index, equal in (("((3>2)+(4>1))", True), ("3*2-5", False)):
        b.write_text(header + "assign y={7'b0,a[" + index + "]}; endmodule")
        for tool in (RUST, RATTLE):
            execute(tool, cmd + ["-timeout", "10"], ["EQUIVALENT" if equal else "COUNTEREXAMPLE"], int(not equal))

    # Guarded addition is valid only when the disabled word is the same
    # full-width operand. A carry forced out before the mux stays lost.
    a.write_text(header + "assign y=a+(c ? b : 8'd0); endmodule")
    proc = header.replace("output ", "output reg ")
    for start, add, equivalent in (("a", "a+b", True), ("b", "a+b", False),
                                   ("a", "{1'b0,low}", False)):
        b.write_text(proc + "wire [6:0] low=a+b; always @* begin y=" + start +
                     "; if(c) y=" + add + "; end endmodule")
        for tool in (RUST, RATTLE):
            execute(tool, cmd, ["EQUIVALENT" if equivalent else "COUNTEREXAMPLE"], int(not equivalent))

    # The sign relation is local even though the subtractor has 128 inputs.
    # A rare exception outside that relation must still yield a real model.
    header = ("module m(input [63:0] a,b,output y); wire [63:0] d=a-b; "
              "wire x=a[63],z=b[63],s=d[63]; assign y=")
    a.write_text(header + "(x^z)&(s^x); endmodule")
    for fault in ("", "^(a==64'h197ac0de713b)"):
        b.write_text(header + "((~x&z&s)|(x&~z&~s))" + fault + "; endmodule")
        for tool in (RUST, RATTLE):
            _, lines = execute(tool, cmd, ["COUNTEREXAMPLE" if fault else "EQUIVALENT"], int(bool(fault)))
            if fault:
                require("v 1 a " + format(0x197AC0DE713B, "064b") in lines, lines)


def strict_outputs(tmp):
    """Cross-check every four-entry table over {0, 1, X}, including output replay."""
    a, b = tmp / "left.sv", tmp / "right.sv"
    args = ["equiv", "m", str(a), "--", str(b), "-enable_undef", "-set-def-inputs", "-verify"]
    head = "module m(input [1:0] s, output reg y); always @* begin "
    for values in itertools.product("01x", repeat=4):
        arms = " ".join(f"2'd{i}: y=1'b{x};" for i, x in enumerate(values[:3]))
        a.write_text(head + f"case(s) {arms} default: y=1'b{values[3]}; endcase end endmodule")
        for fault, last in enumerate((values[3], {"0": "x", "x": "1", "1": "0"}[values[3]])):
            b.write_text(head + f"y=1'b{last}; case(s) {arms} endcase end endmodule")
            for exe in (RUST, RATTLE):
                _, lines = execute(exe, args, ["COUNTEREXAMPLE" if fault else "EQUIVALENT"], fault)
                if fault:
                    require("v 1 s 11" in lines and f"v 1 y gold={values[3]} gate={last}" in lines, lines)

    # The X arm is strict, and reading it internally requires the general engine.
    header = "module m(input s, input a, output y); "
    for lhs, rhs, fault in (
        ("s ? a : 1'bx", "s ? a : 1'b0", 1),
        ("s ? a : 1'bx", "~s ? 1'bx : a", 0),
        ("s ? a : 1'bx", "s ? ~a : 1'bx", 1),
    ):
        a.write_text(header + f"assign y={lhs}; endmodule")
        b.write_text(header + f"assign y={rhs}; endmodule")
        for exe in (RUST, RATTLE):
            execute(exe, args + ["-timeout", "10"], ["COUNTEREXAMPLE" if fault else "EQUIVALENT"], fault)
    a.write_text("module m(input s,a, output y,z); assign y=s?a:1'bx; assign z=y&1'b0; endmodule")
    b.write_text("module m(input s,a, output z,y); assign z=0; assign y=s?a:1'bx; endmodule")
    for exe in (RUST, RATTLE):
        execute(exe, args, ["EQUIVALENT"])

    # A prior whole-word assignment remains live for unmatched selector values.
    header = "module m(input [1:0] s, input [15:0] a,b,c, output reg [15:0] y); always @* begin "
    body = "case(s) 0: y=a; 1: y=b; 2: y=c; "
    for fill, explicit in (("'1", "16'hffff"), ("'0", "16'h0000")):
        a.write_text(header + f"y={fill}; " + body + "endcase end endmodule")
        for fault in (0, 1):
            b.write_text(header + body + f"default: y={explicit} ^ 16'd{fault}; endcase end endmodule")
            for exe in (RUST, RATTLE):
                execute(exe, args + ["-timeout", "10"], ["COUNTEREXAMPLE" if fault else "EQUIVALENT"], fault)


def optimization_paths(tmp):
    """Check the timed dispatch, branch overlays, array bounds and mapped names."""
    strict_outputs(tmp)
    fifo = ["equiv", "fifo4", GOLD, "--", GATE, "-DINJECT_FAULT=1",
            "-reset", "rst", "1", "-verify", "-seq", "12"]
    # Delay the first reachable fault to either side of the first window.
    for delay in (1, 3):
        guards = [token for i in range(1, delay + 1) for token in ("-set-at", str(i), "push", "0")]
        _, lines = execute(RATTLE, fifo + guards + ["-set-at", "2", "din", "193",
                                                   "-set-at", "12", "pop", "0"],
                           ["COUNTEREXAMPLE"], 1)
        require("v 2 din 11000001" in lines, lines[:10])
        replay(tmp, "fifo4", lines, FIRST["fifo4"] + delay)
    execute(RATTLE, fifo + ["-set", "push", "0"], ["BOUNDED 12"])
    a, b = tmp / "ref.sv", tmp / "candidate.sv"
    args = ["equiv", "m", str(a), "--", str(b), "-verify", "-timeout", "10"]
    # Constant shift stages may be interleaved with a symbolic selector.
    head = "module m(input [7:0] a, input s, output [7:0] y); assign y="
    for operator in ("<<", ">>"):
        a.write_text(head + f"a {operator} {{1'b1,s,1'b1}}; endmodule")
        expr = f"s ? (a {operator} 7) : (a {operator} 5)"
        for fault in (0, 1):
            b.write_text(head + f"({expr}) ^ 8'd{fault}; endmodule")
            for tool in (RUST, RATTLE):
                execute(tool, args[:-2], ["COUNTEREXAMPLE" if fault else "EQUIVALENT"], fault)
    # A truncated carry must not reappear across a concatenation boundary.
    a.write_text(head + "{s, (a[6:0] + 7'd1)}; endmodule")
    for fault in (0, 1):
        b.write_text(head + ("{s,a[6:0]} + 8'd1" if fault else
                             "{s,7'd0} | ((a + 8'd1) & 8'd127)") + "; endmodule")
        for tool in (RUST, RATTLE):
            execute(tool, args, ["COUNTEREXAMPLE" if fault else "EQUIVALENT"], fault)

    # Reverse parity across enough inputs to grow both BDD tables. An
    # isolated fault requires an exact model, even when probes miss it.
    parity = "module m(input [15:0] a, output y); assign y="
    a.write_text(parity + "^a; endmodule")
    reverse = "^".join(f"a[{i}]" for i in reversed(range(16)))
    for fault in (0, 1):
        extra = " ^ (a==16'hb714)" if fault else ""
        b.write_text(parity + reverse + extra + "; endmodule")
        for exe in (RUST, RATTLE):
            _, lines = execute(exe, args, ["COUNTEREXAMPLE" if fault else "EQUIVALENT"], fault)
            if fault:
                require(f"v 1 a {0xb714:016b}" in lines, lines)

    header = "module m(input [7:0] a, output y); "
    for op, expr in (("~&", "!( &a )"), ("~|", "!( |a )"), ("~^", "!( ^a )"), ("^~", "~^a")):
        a.write_text(header + f"assign y={op}a; endmodule")
        for fault in (0, 1):
            b.write_text(header + f"assign y=({expr}) ^ 1'b{fault}; endmodule")
            for exe in (RUST, RATTLE):
                execute(exe, args, ["COUNTEREXAMPLE" if fault else "EQUIVALENT"], fault)

    a.write_text(header + "/* 位归约 */ assign y=~&a; endmodule", encoding="utf-8")
    b.write_text(header + "assign y=!(&a); // 等价\nendmodule", encoding="utf-8")
    execute(RATTLE, args, ["EQUIVALENT"])
    execute(RATTLE, args[:-1] + ["0"], ["EQUIVALENT"])
    execute(RATTLE, args[:-1] + ["not-a-timeout"], [], 2)
    b.write_text(header + "assign y=&a; endmodule")
    execute(RATTLE, args, ["COUNTEREXAMPLE"], 1)

    # The ninth bit may be dropped only for an eight-bit result. Moving
    # one bit or duplicating a column must invalidate the identity.
    ports = "module m(input [7:0] a,b, output [7:0] y); genvar i; "
    a.write_text(ports + "wire [7:0] x[0:2]; assign x[0]=a; generate "
                 "for(i=1;i<3;i=i+1) begin : row assign x[i]=x[i-1]+b; end "
                 "endgenerate assign y=x[2]; endmodule")
    for output, fault in (("z[7:0]", 0), ("z[8:1]", 1), ("z[7:0]+b", 1)):
        b.write_text(ports + "generate wire [8:0] z={1'b0,a}+({1'b0,b}+{1'b0,b}); "
                     f"endgenerate assign y={output}; endmodule")
        for exe in (RUST, RATTLE):
            execute(exe, args, ["COUNTEREXAMPLE" if fault else "EQUIVALENT"], fault)
    a.write_text(ports + "generate wire [7:0] z=a+b; endgenerate assign y=z; endmodule")
    for low, fault in (("b[3:0]", 0), ("a[3:0]", 1)):
        b.write_text(ports + "generate wire [7:0] z={b[7:4],a[3:0]}+{a[7:4]," + low +
                     "}; endgenerate assign y=z; endmodule")
        for exe in (RUST, RATTLE):
            execute(exe, args, ["COUNTEREXAMPLE" if fault else "EQUIVALENT"], fault)

    # The internal address zero must not alias the first declared element.
    inputs = "module m(input [1:0] addr, input [3:0] a,b,c, output [3:0] y); "
    a.write_text(inputs + "wire [3:0] x[3:1]; assign x[1]=a; assign x[2]=b; assign x[3]=c; "
                 "assign y=addr==0 ? 4'b0 : x[addr]; endmodule")
    for zero, fault in (("0", 0), ("1", 1)):
        b.write_text(inputs + f"assign y=addr==0 ? 4'd{zero} : addr==1 ? a : addr==2 ? b : c; endmodule")
        for exe in (RUST, RATTLE):
            execute(exe, args, ["COUNTEREXAMPLE" if fault else "EQUIVALENT"], fault)

    # Check the one-destination branch and a different else destination.
    ports = "module m(input [7:0] a,b,input s,t,output reg [7:0] y,z); "
    a.write_text(ports + "always @* begin y=a; z=b; if(s) y[3:0]=b[3:0]; else y[7:4]=b[7:4]; "
                 "if(t) y[1]=a[0]; else z[2]=a[3]; end endmodule")
    for fault in (0, 1):
        bit = "a[4]" if fault else "a[3]"
        b.write_text(ports + "always @* begin y=s ? {a[7:4],b[3:0]} : {b[7:4],a[3:0]}; "
                     f"y[1]=t?a[0]:y[1]; z=b; z[2]=t?b[2]:{bit}; end endmodule")
        for exe in (RUST, RATTLE):
            execute(exe, args[:-2], ["COUNTEREXAMPLE" if fault else "EQUIVALENT"], fault)

    # Mix fixed and indexed destinations, then widen a masked byte.
    ports = "module m(input [7:0] a,input [2:0] i,output reg [7:0] y,output [15:0] z); "
    a.write_text(ports + "always @* begin {y[3:0],y[7:4]}=a; y[i]=a[0]; end "
                 "assign z={y[6:0],1'b0} ^ 8'h21; endmodule")
    for mask, fault in (("0021", 0), ("0121", 1)):
        b.write_text(ports + "always @* begin y={a[3:0],a[7:4]}; y[i]=a[0]; end "
                     "assign z={8'b0,y[6:0],1'b0} ^ 16'h" + mask + "; endmodule")
        for tool in (RUST, RATTLE):
            execute(tool, args[:-2], ["COUNTEREXAMPLE" if fault else "EQUIVALENT"], fault)

    # Backward array copy and a constant row bit write use the current
    # integer loop value. The changing index must not be cached across steps.
    head = "module m(input [7:0] d,output [7:0] y); "
    a.write_text(head + "integer j; reg [7:0] x[0:3]; always @* begin "
                 "x[0]=d; x[1]=0; x[2]=0; x[3]=0; "
                 "for(j=1;j<4;j=j+1) begin x[j]=x[j-1]; x[j][j]=1'b1; end "
                 "end assign y=x[3]; endmodule")
    for mask, fault in (("0e", 0), ("0a", 1)):
        b.write_text(head + f"assign y=d | 8'h{mask}; endmodule")
        for tool in (RUST, RATTLE):
            execute(tool, args, ["COUNTEREXAMPLE" if fault else "EQUIVALENT"], fault)

    # Partial writes inherit the intact half. Both arms overwrite an earlier value.
    ports = "module m(input [7:0] a,b, input s,t, output reg [7:0] y); "
    a.write_text(ports + "wire [7:0] late; always @* begin y=a; if(s) begin "
                 "y[3:0]=b[3:0]; if(t) y[7:4]=late[7:4]; end else y[3:0]=b[3:0]; end "
                 "assign late=b; endmodule")
    for selector, fault in (("s && t", 0), ("t", 1)):
        b.write_text(ports + "always @* y={" + selector + " ? b[7:4] : a[7:4], b[3:0]}; endmodule")
        for exe in (RUST, RATTLE):
            execute(exe, args, ["COUNTEREXAMPLE" if fault else "EQUIVALENT"], fault)

    a.write_text("module m(input a,b,output y); assign y=a&b; endmodule")
    # An asserted AND forces both inputs. Its complement leaves choices,
    # and a contradictory input must still be independently rejected.
    for exe in (RUST, RATTLE):
        query = ["sat", "m", a, "-show-ports", "-verify", "-set", "y"]
        _, lines = execute(exe, query + ["1"], ["SATISFIABLE"])
        require(all(f"v 1 {pin} 1" in lines for pin in ("a", "b", "y")), lines)
        execute(exe, query + ["1", "-set", "a", "0"], ["UNSATISFIABLE"], 1)
        _, lines = execute(exe, query + ["0", "-all"], ["SATISFIABLE"] * 3)
        require(lines[-1] == "c EXHAUSTED 3", lines)
    # Every input assignment is visible with -show-ports. With only y,
    # three assignments collapse to one observation and must not repeat.
    _, lines = execute(RATTLE, ["sat", "m", a, "-all", "-show-ports"], ["SATISFIABLE"] * 4)
    models = [tuple(lines[i+1:i+4]) for i, line in enumerate(lines) if line == "s SATISFIABLE"]
    expected = {(f"v 1 a {x}", f"v 1 b {y}", f"v 1 y {x & y}") for x in range(2) for y in range(2)}
    require(set(models) == expected and lines[-1] == "c EXHAUSTED 4", lines)
    _, lines = execute(RATTLE, ["sat", "m", a, "-all", "-show", "y"], ["SATISFIABLE"] * 2)
    require({line for line in lines if line.startswith("v ")} == {"v 1 y 0", "v 1 y 1"}
            and lines[-1] == "c EXHAUSTED 2", lines)

    blif = subprocess.check_output([RATTLE, "blif", "m", a], timeout=15)
    # Net identifiers are hints, never aliases or evidence of equivalence.
    prefix = b".model m\n.inputs i_a_0 i_b_0\n.outputs o_y_0\n"
    body = b".names i_a_0 n2\n1 1\n.names i_b_0 n02\n1 1\n.names n2 n02 o_y_0\n11 1\n.end\n"
    spaced = "\n".join("\u2003" + line + "\t" for line in blif.decode().splitlines()).encode()
    for data, rc in ((blif, 0), (spaced, 0), (prefix + body, 0),
                     (blif.replace(b"\n", b"\r\n"), 0),
                     (blif.replace(b"\n", b"\n# row separator\n"), 0),
                     (blif.rstrip(), 0),
                     (prefix + body.replace(b"11 1", b"11 1\n11 1"), 0),
                     (prefix + body.replace(b"11 1", b"11 10"), 2),
                     (prefix + body.replace(b"n02", b"n+2"), 0),
                     (prefix + body.replace(b"n02", b"n222222222222222222222222"), 0),
                     (prefix + body.replace(b"n02", b"n2"), 2),
                     (prefix + body.replace(b"11 1", b"1- 1"), 1),
                     (prefix + body.replace(b"11 1", b"z0 1"), 2)):
        r = subprocess.run([RATTLE, "equiv-blif", "m", a], input=data, capture_output=True, timeout=15)
        require(r.returncode == rc, (rc, r))

    # Out-of-order outputs can feed later nodes. The ordered fast path
    # must resume name lookup without skipping duplicates or missing pins.
    a.write_text("module m(input a,b,output x,y,z); assign x=a; assign y=b; assign z=~b; endmodule")
    header = b".model m\n.inputs i_a_0 i_b_0\n.outputs o_x_0 o_y_0 o_z_0\n"
    x = b".names i_a_0 o_x_0\n1 1\n"
    y = b".names i_b_0 o_y_0\n1 1\n"
    z = b".names o_y_0 o_z_0\n0 1\n"
    for body, rc in ((x+y+z, 0), (y+z+x, 0), (y+x+z, 0),
                     (y+x+z.replace(b"0 1", b"1 1"), 1),
                     (y+x+y+z, 2), (y+z, 2), (z+y+x, 2)):
        r = subprocess.run([RATTLE, "equiv-blif", "m", a], input=header + body + b".end\n",
                           capture_output=True, timeout=15)
        require(r.returncode == rc, (body, rc, r))

    # Check all sixteen positions of a four-input LUT, including bit order.
    net = (b".model m\n.inputs i_a_0 i_b_0 i_c_0 i_d_0\n.outputs o_y_0\n"
           b".names i_a_0 i_b_0 i_c_0 i_d_0 o_y_0\n")
    for index in range(16):
        a.write_text("module m(input a,b,c,d,output y); "
                     f"assign y=({{d,c,b,a}}==4'd{index}); endmodule")
        for flip in (0, 1):
            bits = f"{index ^ flip:04b}"[::-1].encode()
            r = subprocess.run([RATTLE, "equiv-blif", "m", a], input=net + bits + b" 1\n.end\n",
                               capture_output=True, timeout=15)
            require(r.returncode == flip, (index, flip, r))


def interchange(tmp):
    """Require both directions of FST interchange and captured EQY pin names."""
    (tmp / "d.v").write_text(
        "module test(input clk,rst,output reg [15:0] q,output [15:0] copy); "
        "assign copy=q; always @(posedge clk) if (rst) q<=0; else q<=q+1; endmodule")
    prefix = "read_verilog d.v\nprep -top test\nsim -clock clk "
    (tmp / "write.ys").write_text(prefix + "-reset rst -n 4096 -fst wave.fst\n")
    (tmp / "read.ys").write_text(prefix + "-scope test -r wave.fst -sim-cmp\n")
    for writer, reader in ((RUST, RATTLE), (RATTLE, RUST)):
        subprocess.run([writer, "-s", "write.ys"], cwd=tmp, timeout=15, capture_output=True, check=True)
        reply = subprocess.run([reader, "-s", "read.ys"], cwd=tmp, timeout=15, capture_output=True, check=True)
        require(b"samples=8193 comparisons=16386 " in reply.stdout, reply.stdout)
        (tmp / "wave.fst").unlink()
    for module, port in (("g", "lane_42"), ("i", "pin42")):
        (tmp / (module + ".v")).write_text(
            f"module {module}(input d, output {port});assign {port}=d;endmodule")
    job = ("[gold]\nread_verilog g.v\nprep -top g\n[gate]\nread_verilog i.v\nprep -top i\n"
           "[match *]\nnodefault\ngold-match d\nfinal-gold-match /lane_(?P<idx>[0-9]{2})/ pin\\g<idx>\n"
           "[strategy proof]\nuse sat\ndepth 2\n")
    (tmp / "pins.eqy").write_text(job)
    for exe in (RUST, RATTLE):
        subprocess.run([exe, "eqy", "pins.eqy"], cwd=tmp, capture_output=True, timeout=15, check=True)


def private(*, timed=False):
    counts = {}
    matched = []
    for line in (inputs() / "manifest.jsonl").read_text().splitlines():
        row = json.loads(line)
        if row["task"] != "equiv" or row["origin"].get("kind") != "comb":
            continue
        cmd = [RATTLE, *row["argv"], "-verify"]
        if timed:
            cmd.extend(["-timeout", "60"])
        p = subprocess.run(cmd, cwd=inputs(), capture_output=True, text=True, timeout=15)
        group = counts.setdefault(row["family"], {})
        result = row["expect"]
        require(p.returncode == int(result == "counterexample") and
                [line for line in p.stdout.splitlines() if line.startswith("s ")] == ["s " + result.upper()],
                (row["id"], p))
        if result == "counterexample":
            fixed = []
            outputs = {}
            for line in p.stdout.splitlines():
                if not line.startswith("v 1 "):
                    continue
                _, _, name, *values = line.split()
                if len(values) == 1:
                    bits = values[0]
                    require(set(bits) <= {"0", "1"}, (row["id"], line))
                    fixed.extend(["-set", name, f"{len(bits)}'b{bits}"])
                else:
                    outputs[name] = values
            replayed = subprocess.run([RUST, *row["argv"], *fixed, "-verify"], cwd=inputs(),
                                      capture_output=True, text=True, timeout=15)
            actual = {v[2]: v[3:] for v in map(str.split, replayed.stdout.splitlines())
                      if len(v) == 5 and v[:2] == ["v", "1"]}
            require(replayed.returncode == 1 and "s COUNTEREXAMPLE" in replayed.stdout.splitlines()
                    and outputs and actual == outputs, (row["id"], outputs, actual, replayed.stderr[:160]))
        matched.append(row)
        group[result] = group.get(result, 0) + 1
    require(len(matched) == 506 and len({r["id"] for r in matched}) == 506, counts)
    print(json.dumps(dict(groups=counts)))
    if timed:
        # The dedicated manifest timer measures this route. Only replay here.
        return matched
    rows = []
    for row in matched:
        times = {RUST: [], RATTLE: []}
        for i in range(4):
            for exe in ([RUST, RATTLE] if i % 2 else [RATTLE, RUST]):
                start = time.perf_counter_ns()
                p = subprocess.run([exe, *row["argv"], "-verify"], cwd=inputs(),
                                   capture_output=True, timeout=15)
                elapsed = (time.perf_counter_ns() - start) / 1e6
                require(p.returncode == int(row["expect"] == "counterexample") and
                        [line for line in p.stdout.decode().splitlines() if line.startswith("s ")]
                        == ["s " + row["expect"].upper()], (row["id"], exe, p.stderr[:100]))
                if i:
                    times[exe].append(elapsed)
        rust, rattle = [statistics.median(v) for v in times.values()]
        rows.append(dict(id=row["id"], result=row["expect"], rust=rust, rattle=rattle, ratio=rust/rattle,
                         samples={"rust": times[RUST], "rattle": times[RATTLE]}))
    if rows:
        print("> INFO: [private] matched={} faster={} geomean={:.3f}x total_ms={:.3f}/{:.3f}".format(
            len(rows), sum(r["ratio"] > 1 for r in rows), statistics.geometric_mean(r["ratio"] for r in rows),
            sum(r["rust"] for r in rows), sum(r["rattle"] for r in rows)))
    return rows


def benchmark(checks, paired):
    report = {"cpu": sorted(os.sched_getaffinity(0)), "sha256": {}, "cases": [], "paired": paired}
    for path in [RUST, RATTLE, Path(GOLD), Path(GATE)]:
        report["sha256"][path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
    require(len(report["cpu"]) == 1, "pin to one CPU using taskset")
    for top, fault, args, expected in checks:
        samples = {"rust": [], "rattle": []}
        for i in range(12):
            order = [(RUST, "rust"), (RATTLE, "rattle")]
            for exe, label in (order if i % 2 else reversed(order)):
                ms, _ = execute(exe, args, [expected], int(fault))
                if i:
                    samples[label].append(ms)
        rust, rattle = map(statistics.median, samples.values())
        report["cases"].append(dict(top=top, fault=fault, rust=rust, rattle=rattle,
                                    ratio=rust/rattle, samples=samples))
        print(f"> INFO: [ms] {top} {fault} {rust:.4f} {rattle:.4f} {rust/rattle:.3f}x")
    output = Path("results/rattle")
    output.mkdir(exist_ok=True, parents=True)
    (output / "benchmark.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        adversarial(Path(directory))
        arithmetic_paths(Path(directory))
        optimization_paths(Path(directory))
        interchange(Path(directory))
        tasks = public(Path(directory))
    pairs = private() if OUTPUT.is_file() else []
    benchmark(tasks, pairs)
