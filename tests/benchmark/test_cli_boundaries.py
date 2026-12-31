"""Exercise lexical boundaries, exhaustive lanes and original CLI witness spelling."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from test_integrity import replay


def check(work, programs, left, right, expected, flags=(), witness=None):
    paths = [work / "left.sv", work / "right.sv"]
    for p, text in zip(paths, (left, right)):
        p.write_bytes(text.encode())
    answers = []
    for tool in programs:
        cmd = [tool, "equiv", "unit_top", paths[0], "--", paths[1], *flags, "-verify"]
        p = subprocess.run(cmd, cwd=work, capture_output=True, text=True, timeout=40)
        if p.returncode != expected:
            raise ValueError((tool.name, flags, expected, p.stdout[:120], p.stderr[:120]))
        answers.append(p.stdout)
    if answers[0] != answers[1]:
        raise ValueError(("output changed", answers))
    if expected == 2:
        if any(s.startswith("s ") for s in answers[1].splitlines()):
            raise ValueError("invalid input received a verdict")
        return
    states = [s for s in answers[1].splitlines() if s.startswith("s ")]
    if states != ["s COUNTEREXAMPLE" if expected else "s EQUIVALENT"]:
        raise ValueError(states)
    if "-seq" in flags:
        return answers[1].splitlines()
    if expected:
        if witness is not None and "v 1 x " + witness not in answers[1].splitlines():
            raise ValueError(("wrong input", witness, answers[1]))
        if replay(work, "unit_top", paths, flags, answers[1]) != "confirmed":
            raise ValueError(("counterexample replay failed", left[:120], answers[1][:120]))


def exhaust(work, programs):
    count = 0
    for width in range(1, 14):
        head = f"module unit_top(input [{width-1}:0] x,output y);"
        zero = head + " assign y=1'b0; endmodule"
        limit = (1 << width) - 1
        for value in sorted({0, 1, 63, 64, 127, 128, 191, 192, 255, 256, 511, limit}):
            if value <= limit:
                bits = f"{value:0{width}b}"
                other = head + f" assign y=(x=={width}'b{bits}); endmodule"
                check(work, programs, zero, other, 1, witness=bits)
                count += 1
        # Independent XOR forms exercise negative edges and equality.
        spec = head + " assign y=^x; endmodule"
        impl = head + " assign y=~(~^x); endmodule"
        check(work, programs, spec, impl, 0)
        count += 1
    return count


def scan(work, programs):
    top = "module unit_top(input x, output y); assign y=x; endmodule\n"
    other = "module hidden; wire uncommon_module_name; endmodule\n"
    error = "module unit_top(input x, output y); assign y=~x; endmodule\n"
    count = 0
    for offset in range(64):
        pad = " " * offset
        line = "//" + pad + "多字节 module unit_top /* hidden */\n"
        block = "/*" + pad + "module unit_top */"
        inactive = "\x60ifdef HIDE\n" + error + "\x60endif\n"
        source = other + pad + block + line + inactive + pad + top + line + "//no newline"
        check(work, programs, top, source, 0)
        check(work, programs, top, other + pad + error + line, 1)
        check(work, programs, top, top + other + pad + error, 2)
        count += 3
    for tail in ("/* unclosed", "\x60ifdef HIDE\n"):
        check(work, programs, top, top + other + tail, 2)
        count += 1
    return count


def verify_trace(work, programs):
    prefix = """module unit_top(input clk, rst, x, output y);
reg [11:0] q;
always @(posedge clk) begin
  if (rst) q <= 12'd0;
  else q <= {q[10:0],x};
end
"""
    lines = check(work, programs, prefix + "assign y=q[11]; endmodule",
                  prefix + "assign y=1'b0; endmodule", 1,
                  flags=("-reset", "rst", "1", "-seq", "13"))
    if "c first_diff frame=13 signals=y" not in lines:
        raise ValueError(lines[:5])
    q = 0
    for i in range(1, 14):
        if f"v {i} y gold={q >> 11} gate=0" not in lines:
            raise ValueError(("shift register mismatch", i))
        bit, = [s.split()[-1] for s in lines if s.startswith(f"v {i} x ")]
        q = ((q << 1) & 4095) | int(bit)
    return len(lines)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("base", type=Path)
    ap.add_argument("candidate", type=Path)
    args = ap.parse_args()
    programs = [args.base.resolve(strict=True), args.candidate.resolve(strict=True)]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        print("> INFO: [lanes] pairs", exhaust(root, programs), flush=True)
        print("> INFO: [scan] pairs", scan(root, programs), flush=True)

        print("> INFO: [trace] lines", verify_trace(root, programs))


if __name__ == "__main__":
    main()
