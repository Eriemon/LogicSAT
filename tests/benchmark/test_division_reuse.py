"""Exhaustive small unsigned division against an independent integer truth table."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def circuits(w, reverse):
    prefix = f"module m(input [{w-1}:0] a,b,output [{3*w-1}:0] y);\n"
    # Include a different divisor after the first pair.
    operations = ["a/b", "a%b", "b%a"]
    if reverse:
        operations[:2] = operations[1::-1]
    left = prefix + "assign y={" + ",".join(operations) + "}; endmodule\n"
    table = [prefix, f"reg [{3*w-1}:0] v; always @* case ({{a,b}})"]
    for a in range(1 << w):
        for b in range(1 << w):
            q, r = divmod(a, b) if b else (0, 0)
            high, middle = (r, q) if reverse else (q, r)
            low = b % a if a else 0
            expected = high << (2*w) | middle << w | low
            table.append(f"{2*w}'d{a << w | b}: v={3*w}'d{expected};")
    table.append("default: v=0; endcase")
    return left, "\n".join(table)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    args = parser.parse_args()
    tested = 0
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for width in range(1, 6):
            for reverse in (False, True):
                left, table = circuits(width, reverse)
                (root/"left.sv").write_text(left)
                for fault in (False, True):
                    rhs = "v ^ ((a==0) && (b==0))" if fault else "v"
                    (root/"right.sv").write_text(table + f"\nassign y={rhs}; endmodule\n")
                    for binary in args.binaries:
                        query = [binary.resolve(), "equiv", "m", "left.sv", "--", "right.sv", "-verify"]
                        p = subprocess.run(query, cwd=root, timeout=60, capture_output=True, text=True)
                        status = [line for line in p.stdout.splitlines() if line.startswith("s ")]
                        expected = "s COUNTEREXAMPLE" if fault else "s EQUIVALENT"
                        if p.returncode != int(fault) or status != [expected]:
                            raise ValueError((width, reverse, fault, binary, p.stdout[:180], p.stderr[:180]))
                        if fault and any(f"v 1 {k} " + "0"*width not in p.stdout.splitlines() for k in ("a", "b")):
                            raise ValueError("wrong zero-divisor witness")
                        tested += 1
    print("> INFO: [division] verified", tested, "calls")


if __name__ == "__main__":
    main()
