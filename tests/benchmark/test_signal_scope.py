"""Independent wire chains and repeated local names, with known outputs."""
import argparse
import json
import os
from pathlib import Path
import tempfile

from test_acceptance import frozen, identify, worker


def chain(count):
    # Every two inversions leave the original input unchanged.
    body = []
    previous = "x"
    for i in range(count):
        body.append(f"wire w{i}; assign w{i} = ~{previous};")
        previous = f"w{i}"
    return "\n".join(body) + f"\nassign y={previous};"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("rust_base", "rust", "rattle_base", "rattle", "out"):
        ap.add_argument(name, type=Path)
    args = ap.parse_args()
    lock = frozen()
    paths = {k: v.resolve(strict=True) for k, v in vars(args).items() if k != "out"}
    receipt = identify(paths)
    out = args.out.resolve()
    out.mkdir(parents=True)
    (out / "binaries.json").write_text(json.dumps(receipt))
    prefix = "module m(input x, output y);\n"
    scope = """genvar j;
        generate for (j=0; j<3; j=j+1) begin: block_name
            wire local_value;
            assign local_value=x;
        end endgenerate
        wire local_value;
        assign local_value=x;
        assign y=~local_value;"""
    cpu, = os.sched_getaffinity(0)
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        left, right = (Path(tmp) / name for name in ("left.sv", "right.sv"))
        left.write_text(prefix + "assign y=x; endmodule\n")
        for i, count in enumerate((16, 64, 256, 1024, 4096, 128)):
            local = i == 5
            body = chain(count)
            if local:
                body = body.rsplit("assign y=", 1)[0] + scope
            right.write_text(prefix + body + "\nendmodule\n")
            spec = (count, "m", local, [left, right], False, [])
            worker((cpu, [(i, spec)], paths, out))
    if frozen() != lock or identify(paths) != receipt:
        raise ValueError("input changed during run")
    print("> INFO: [scope] verified 6 declaration and scope checks")


if __name__ == "__main__":
    main()
