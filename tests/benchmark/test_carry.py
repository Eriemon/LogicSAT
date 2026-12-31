"""End-to-end checks of carry-in folding and the second overflow predicate."""
import argparse
import json
import os
from pathlib import Path
import subprocess


def module(width, mode):
    high = width - 1
    start = f"""module m(input [{high}:0] a, b, input cin,
    output [{high}:0] y, output roll);
wire [{high}:0] tmp = a + b;
"""
    if mode == "reference":
        equations = [f"wire [{width}:0] c;", "assign c[0] = cin;"]
        for i in range(width):
            equations.append(f"assign y[{i}] = (a[{i}] ^ b[{i}]) ^ c[{i}];")
            equations.append(f"assign c[{i+1}] = (a[{i}] & b[{i}]) | ((a[{i}] ^ b[{i}]) & c[{i}]);")
        equations.append("assign roll = (&tmp) & cin;")
    else:
        addend = "cin" if width == 1 else f"{{{high}'d0, cin}}"
        expression = f"{addend} + tmp" if mode == "reverse" else f"tmp + {addend}"
        # Reporting overflow from the first addition as well must be rejected.
        overflow = "(y < tmp) | (tmp < a)" if mode == "wrong" else "y < tmp"
        equations = [f"assign y = {expression};", f"assign roll = {overflow};"]
    return start + "\n".join(equations) + "\nendmodule\n"


def exhaust(folder, n):
    count = 1 << (2*n+1)
    tb = f"""module tb;
reg [{n-1}:0] a,b;
reg c;
wire [{n-1}:0] y;
wire overflow;
integer k;
m dut(a,b,c,y,overflow);
initial begin
  for(k=0;k<{count};k=k+1) begin
    {{a,b,c}}=k;
    #1; $display("%b%b",overflow,y);
  end
end
endmodule
"""
    (folder / "tb.sv").write_text(tb)
    for mode in ("reference", "normal", "reverse", "wrong"):
        subprocess.run(["iverilog", "-g2012", "-s", "tb", "-o", "sim", mode+".sv", "tb.sv"],
                       cwd=folder, check=True, timeout=20)
        out = subprocess.check_output(["vvp", "sim"], cwd=folder, text=True, timeout=20)
        failures = 0
        mask = (1 << n) - 1
        for k, line in zip(range(count), out.splitlines(), strict=True):
            a, b, cin = k >> (n+1), (k >> 1) & mask, k & 1
            expected = ((a+b) & mask) + cin
            failures += int(line, 2) != expected
        if bool(failures) != (mode == "wrong"):
            raise ValueError((n, mode, failures))
    return count


def run(args):
    args.out.mkdir()
    env = os.environ.copy()
    env.pop("LOGICSAT_PROFILE", None)
    total = 0
    results = []
    for n in (1, 2, 3, 4, 5, 6, 8, 11, 16, 23, 32):
        case = args.out / str(n)
        case.mkdir()
        for mode in ("reference", "normal", "reverse", "wrong"):
            (case / (mode+".sv")).write_text(module(n, mode))
        if n <= 6:
            total += exhaust(case, n)
        for program in args.programs:
            for mode in ("normal", "reverse", "wrong"):
                r = subprocess.run([program.resolve(), "equiv", "m", "reference.sv", "--", mode+".sv", "-verify"],
                                   cwd=case, text=True, capture_output=True, env=env, timeout=30)
                result = dict(width=n, program=str(program), mode=mode, code=r.returncode,
                              response=r.stdout, diagnostic=r.stderr)
                results.append(result)
                status = "s COUNTEREXAMPLE" if mode == "wrong" else "s EQUIVALENT"
                if r.returncode != int(mode == "wrong") or status not in r.stdout.splitlines():
                    raise ValueError(result)
    (args.out / "results.json").write_text(json.dumps(results, indent=2) + "\n")
    print(f"> INFO: [carry] exhaustive inputs per description={total} comparisons={len(results)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("programs", type=Path, nargs="+")
    run(parser.parse_args())
