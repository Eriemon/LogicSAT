"""Check generate scopes, initialized wires and the lexer using independent pairs."""
import argparse
from pathlib import Path
import random
import subprocess
import tempfile

from test_generated_reductions import pairs
from test_integrity import replay


def verify(root, binary, top, sources, fault):
    files = [root / "first.sv", root / "second.sv"]
    for file, source in zip(files, sources):
        file.write_text(source)
    command = [binary, "equiv", top, files[0], "--", files[1], "-verify"]
    p = subprocess.run(command, cwd=root, text=True, capture_output=True, timeout=45)
    statuses = [s for s in p.stdout.splitlines() if s.startswith("s ")]
    expected = ["s COUNTEREXAMPLE"] if fault else ["s EQUIVALENT"]
    if p.returncode != int(fault) or statuses != expected:
        raise ValueError((top, sources, p.stdout[:160], p.stderr[:160]))
    if fault and replay(root, top, files, [], p.stdout) != "confirmed":
        raise ValueError(("replay failed", top))


def variants(seed):
    for top, pair, fault in pairs(random.Random(seed)):
        for decl in ("generate genvar j;\nfor(j=", "generate for(genvar j="):
            sources = [s.replace("genvar j;\ngenerate for(j=", decl) for s in pair]
            if sources == pair:
                raise ValueError("no generation loop changed")
            yield top, sources, fault
    for width in (1, 3, 7, 17, 32, 65):
        header = f"module m(input [{width-1}:0] a,b,output [{width-1}:0] y);\n"
        src = header + f"""generate
for (genvar i=0; i<{width}; i++) begin : first
  wire t = a[i] ^~ b[i];
  assign y[i] = t;
end
for (genvar i=0; i<{width}; i=i+1) begin : second
  wire t = ~(b[i] ^ a[i]);
end
endgenerate
endmodule"""
        for fault in (False, True):
            ref = header + "assign y = " + ("a ^ b" if fault else "a ~^ b") + "; endmodule"
            yield "m", [src, ref], fault
    for op in ("==", "!=", "<=", ">=", "<<", ">>", "&&", "||", "~^", "^~", "**"):
        header = "module m(input [3:0] x, output [3:0] y);\n"
        # The alternate has an explicit wire and a UTF-8 comment.
        # The general frontend supports constant exponentiation only.
        expr = "x ^ (2 ** 2)" if op == "**" else f"x {op} 2"
        left = header + f"assign y = {expr}; endmodule"
        for fault in (False, True):
            right = header + f"wire [3:0] w = {expr}; /* 逻辑 */ assign y = {'~' if fault else ''}w; endmodule"
            yield "m", [left, right], fault


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("binary", type=Path)
    ap.add_argument("--seed", type=int, required=True)
    args = ap.parse_args()
    calls = faults = 0
    with tempfile.TemporaryDirectory() as tmp:
        for name, sources, fault in variants(args.seed):
            verify(Path(tmp), args.binary.resolve(strict=True), name, sources, fault)
            calls += 1
            faults += int(fault)
        root = Path(tmp)
        first, second = root / "first.sv", root / "second.sv"
        head = "module m(input [3:0] x, output [3:0] y); "
        first.write_text(head + "assign y = x ** 2; endmodule")
        second.write_text(head + "wire [3:0] w = x ** 2; assign y = w; endmodule")
        check = subprocess.run([args.binary.resolve(), "equiv", "m", first, "--", second, "-verify"],
                               cwd=root, text=True, capture_output=True, timeout=30)
        if check.returncode != 2 or "non-constant range or index" not in check.stderr:
            raise ValueError("unexpected result for unsupported variable power")
    print("> INFO: [frontend] calls", calls, "replayed", faults, "seed", args.seed,
          "unsupported variable power rejected")


if __name__ == "__main__":
    main()
