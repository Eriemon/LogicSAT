"""Independent checks for packed instance arrays and scoped constants."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from test_integrity import replay


def designs():
    for width in (1, 2, 3):
        for count in (2, 5):
            for ascending in (True, False):
                n = width * count
                vector = f"[2:{n+1}]" if ascending else f"[{n+1}:2]"
                lanes = f"[{count+3}:4]" if ascending else f"[4:{count+3}]"
                prefix = f"module m(input c, input {vector} a, output {vector} y);\n"
                block = (f"module unit_cell(input en, input [{width-1}:0] d, output [{width-1}:0] q);\n"
                         f"assign q = en ? ~d : d; endmodule\n")
                source = prefix + f"unit_cell u {lanes} (.q(y),.en(c),.d(a)); endmodule\n" + block
                yield source, prefix, "(c ? ~a : a)"
    # Assignment context widens the operands before the complement.
    for width in (1, 4, 13):
        for op in ("&", "|", "^"):
            prefix = f"module m(input [{width-1}:0] a,b, output [{width+2}:0] y);\n"
            source = prefix + f"assign y = ~a {op} b; endmodule\n"
            high = "3'b000" if op == "&" else "3'b111"
            yield source, prefix, f"{{{high}, ((~a) {op} b)}}"
    for width in (3, 5, 8):
        prefix = f"module m(input [{width-1}:0] a, output [{width-1}:0] y);\n"
        source = prefix + f"""localparam N = {width+2};
generate if (1) begin : chosen
    localparam N = {width};
    function automatic [N-1:0] rotate;
        input [N-1:0] arg;
        rotate = {{arg[N-2:0], arg[N-1]}};
    endfunction
    wire [N-1:0] t;
    assign t = rotate(a);
end endgenerate
assign y=chosen.t;
endmodule
"""
        yield source, prefix, f"{{a[{width-2}:0],a[{width-1}]}}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    args = parser.parse_args()
    count = 0
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        files = [folder / name for name in ("impl.sv", "spec.sv")]
        for src, prefix, value in designs():
            files[0].write_text(src)
            for fault in (False, True):
                files[1].write_text(prefix + f"assign y={'~' if fault else ''}{value}; endmodule\n")
                for binary in args.binaries:
                    cmd = [binary.resolve(), "equiv", "m", files[0], "--", files[1], "-verify"]
                    p = subprocess.run(cmd, capture_output=True, text=True, timeout=30, cwd=folder)
                    state = "s COUNTEREXAMPLE" if fault else "s EQUIVALENT"
                    if p.returncode != int(fault) or state not in p.stdout.splitlines():
                        raise ValueError((src, binary, p.stdout[:160], p.stderr[:180]))
                    if fault and replay(folder, "m", files, [], p.stdout) != "confirmed":
                        raise ValueError(("simulation mismatch", src, binary))
                    count += 1
    print("> INFO: [scope] validated", count, "equivalence and fault checks")


if __name__ == "__main__":
    main()
