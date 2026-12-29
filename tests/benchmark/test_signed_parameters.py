"""Check contextual extension of integer parameters and case expressions."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


def designs():
    for width in (32, 33, 48, 64, 65, 128, 256, 257):
        for value in (0x7fffffff, 0x80000000, 0x81234567, 0xffffffff):
            header = f"module m(output [{width-1}:0] y); "
            left = header + f"localparam integer P=32'h{value:08x}; assign y=P; endmodule"
            signed = value - 2**32 if value >= 2**31 else value
            expected = signed % (1 << width)
            # Distinguish zero and sign extension. For a nonnegative
            # value or a 32-bit output, flip one bit as a negative control.
            other = value if expected != value else value ^ 1
            for target in (expected, other):
                right = header + f"assign y={width}'h{target:x}; endmodule"
                yield left, right, dict(width=width, literal=hex(value), target=hex(target),
                                        equal=expected == target)

    # A comma continues the integer type.
    for decl, expected in (("integer A=0, P=32'hffffffff", "64'hffffffffffffffff"),
                           ("integer P=32'h80000000", "64'hffffffff80000000")):
        header = "module m(output [63:0] y); "
        left = header + f"localparam {decl}; assign y=P; endmodule"
        for target in (expected, "64'h0"):
            right = header + f"assign y={target}; endmodule"
            yield left, right, dict(declaration=decl, target=target, equal=target == expected)

    header = "module m(input a,b,output "
    for selector, label, expected, wrong in (
            ("a+b", "2'd2", "a&b", "1'b0"),
            ("{a,b}", "1'b1+1'b1", "a&~b", "~a&~b")):
        left = (header + f"reg y); always @* case({selector}) {label}: y=1; "
                "default:y=0; endcase endmodule")
        for target in (expected, wrong):
            right = header + f"y); assign y={target}; endmodule"
            yield left, right, dict(selector=selector, label=label, target=target, equal=target == expected)

    # All labels contribute to the width, even when a previous item matches.
    for selector, first, second, expected, wrong in (
            ("a+b", "1'b0", "2'd2", "~a&~b", "~(a^b)"),
            ("a", "1'b1+1'b1", "2'd3", "1'b0", "~a")):
        left = (header + f"reg y); always @* case({selector}) {first}: y=1; "
                f"{second}: y=0; default:y=0; endcase endmodule")
        for target in (expected, wrong):
            right = header + f"y); assign y={target}; endmodule"
            yield left, right, dict(selector=selector, labels=[first, second], target=target,
                                    equal=target == expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rust", type=Path)
    parser.add_argument("rattle", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    paths = {"rust": args.rust.resolve(strict=True), "rattle": args.rattle.resolve(strict=True)}
    meta = {k: hashlib.sha256(v.read_bytes()).hexdigest() for k, v in paths.items()}
    failures = 0
    with tempfile.TemporaryDirectory() as tmp, args.output.open("x") as out:
        root = Path(tmp)
        print(json.dumps(dict(binaries=meta)), file=out)
        for left, right, entry in designs():
            (root / "left.sv").write_text(left)
            (root / "right.sv").write_text(right)
            same = entry["equal"]
            state = "s EQUIVALENT" if same else "s COUNTEREXAMPLE"
            for tool, path in paths.items():
                for mode in ("default", "timeout_last", "timeout_first", "profile"):
                    if mode == "profile" and tool == "rust":
                        continue
                    flags = ["-verify"]
                    if mode == "timeout_last":
                        flags.extend(["-timeout", "60"])
                    if mode == "timeout_first":
                        flags = ["-timeout", "60", *flags]
                    env = {"PATH": "/missing"}
                    if mode == "profile":
                        env["LOGICSAT_PROFILE"] = "1"
                    cmd = [path, "equiv", "m", "left.sv", "--", "right.sv", *flags]
                    p = subprocess.run(cmd, cwd=root, capture_output=True, env=env,
                                       text=True, timeout=65)
                    states = [s for s in p.stdout.splitlines() if s.startswith("s ")]
                    ok = p.returncode == int(not same) and states == [state]
                    entry[tool + "_" + mode] = dict(valid=ok, rc=p.returncode, states=states)
                    failures += int(not ok)
            print(json.dumps(entry), file=out, flush=True)
    print(f"> INFO: [signed] mismatching calls={failures}")
    return int(failures > 0)


if __name__ == "__main__":
    raise SystemExit(main())
