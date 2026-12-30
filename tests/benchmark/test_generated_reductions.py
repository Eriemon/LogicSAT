"""Independent checks for generated reductions versus unsigned expressions."""
import argparse
from pathlib import Path
import random
import subprocess
import tempfile

from test_integrity import replay


def pairs(rng):
    for left, right in ((3, 4), (5, 8), (9, 3), (11, 7), (13, 16), (17, 11)):
        for width in (max(left, right), left + right, left + right + 1):
            name = f"u_{rng.getrandbits(64):016x}"
            head = (f"module {name}(input [{left-1}:0] x, input [{right-1}:0] y, "
                    f"input [{width-1}:0] bias, output [{width-1}:0] q);\n")
            generated = head + f"""
wire [{width-1}:0] v[0:{right}];
wire [{width-1}:0] a = x;
assign v[0] = bias;
genvar j;
generate for(j=0; j<{right}; j=j+1) begin : line
  wire [{width-1}:0] term = (a & {{{width}{{y[j]}}}}) << j;
  assign v[j+1] = v[j] + term;
end endgenerate
assign q = v[{right}];
endmodule
"""
            op = "x * y" if rng.getrandbits(1) else "y * x"
            for mutation in ("equal", "flip", "omit"):
                expr = f"bias + ({op})"
                if mutation == "flip":
                    expr = f"({expr}) ^ {width}'d{1 << rng.randrange(width)}"
                if mutation == "omit":
                    expr = f"bias + (x * (y & {right}'d{(1 << (right-1))-1}))"
                direct = head + f"assign q = {expr}; endmodule\n"
                sources = [generated, direct]
                rng.shuffle(sources)
                yield name, sources, mutation != "equal"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("binaries", nargs="+", type=Path)
    ap.add_argument("--seed", type=int, required=True)
    args = ap.parse_args()
    calls = faults = 0
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        files = [root / n for n in ("left.sv", "right.sv")]
        for top, sources, fault in pairs(random.Random(args.seed)):
            for file, source in zip(files, sources):
                file.write_text(source)
            for binary in args.binaries:
                cmd = [binary.resolve(), "equiv", top, files[0], "--", files[1], "-verify"]
                run = subprocess.run(cmd, cwd=root, capture_output=True, text=True, timeout=45)
                expected = "s COUNTEREXAMPLE" if fault else "s EQUIVALENT"
                if run.returncode != int(fault) or [s for s in run.stdout.splitlines()
                                                    if s.startswith("s ")] != [expected]:
                    raise ValueError((top, sources, binary, run.stdout[:150], run.stderr[:150]))
                if fault:
                    if replay(root, top, files, [], run.stdout) != "confirmed":
                        raise ValueError(("wrong replay", top, sources, binary))
                    faults += 1
                calls += 1
    print("> INFO: [reductions] seed", args.seed, "calls", calls, "replayed", faults)


if __name__ == "__main__":
    main()
