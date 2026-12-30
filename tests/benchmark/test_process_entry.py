"""Supplementary process-cost probes, separate from the frozen acceptance runs."""
import argparse
import json
import os
from pathlib import Path
import random
import resource
import subprocess
import tempfile

from test_acceptance import frozen, identify
from test_four_tools import measure


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output", type=Path)
    ap.add_argument("binaries", type=Path, nargs="+")
    args = ap.parse_args()
    cpu, = os.sched_getaffinity(0)
    os.environ.pop("LOGICSAT_PROFILE", None)
    policy = frozen()
    paths = {str(p): p.resolve(strict=True) for p in args.binaries}
    hashes = identify(paths)
    order = list(paths)
    rng = random.Random(87401)
    original = Path.cwd()
    with args.output.open("x") as stream, tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(dict(binaries=hashes, cpu=cpu)), file=stream)
        os.chdir(tmp)
        try:
            for width in (0, 1, 7, 33, 128):
                if width:
                    header = f"module m(input [{width-1}:0] a,b,output [{width-1}:0] y);"
                    Path("a.sv").write_text(header + "assign y=~(a|b); endmodule")
                    Path("b.sv").write_text(header + "assign y=(~a)&(~b); endmodule")
                for i in range(32):
                    if i % 2 == 0:
                        rng.shuffle(order)
                    for name in order if i % 2 == 0 else reversed(order):
                        exe = paths[name]
                        before = resource.getrusage(resource.RUSAGE_CHILDREN)
                        if width:
                            cmd = [exe, "equiv", "m", "a.sv", "--", "b.sv", "-verify"]
                            result = measure(2, cmd, Path(tmp), i, False, 60)
                            if not result["valid"]:
                                raise ValueError(result)
                        else:
                            # No verification task. Use only kernel resource counters.
                            p = subprocess.run([exe, "--version"], capture_output=True, timeout=10, check=True)
                            if not p.stdout.startswith(b"LogicSAT "):
                                raise ValueError(p.stdout)
                            result = {}
                        after = resource.getrusage(resource.RUSAGE_CHILDREN)
                        print(json.dumps(dict(result, width=width, name=name, i=i,
                                              user_us=(after.ru_utime-before.ru_utime)*1e6,
                                              system_us=(after.ru_stime-before.ru_stime)*1e6,
                                              minor=after.ru_minflt-before.ru_minflt,
                                              major=after.ru_majflt-before.ru_majflt)), file=stream)
        finally:
            os.chdir(original)
    if identify(paths) != hashes or frozen() != policy:
        raise ValueError("inputs changed")


if __name__ == "__main__":
    main()
