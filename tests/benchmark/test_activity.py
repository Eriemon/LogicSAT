"""Exercise the Rust and Rattle activity operations against an integer oracle."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

if __package__:
    from .test_refinement import rounded, units
else:
    from test_refinement import rounded, units


SIGN = 1 << 63
INF = 2047 << 52
QUIET = 1 << 51
LIMIT = 5953594944729471431

HARNESS = r"""
fn main() {
    use std::io::{self, BufRead};
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_ascii_whitespace().map(|s| s.parse::<u64>().unwrap());
        let x = f64::from_bits(fields.next().unwrap());
        let y = f64::from_bits(fields.next().unwrap());
        let mut scores = [y];
        let bump = next_bump(&mut scores, x);
        println!("{} {} {} {} {} {} {} {}",
            x.to_bits(), y.to_bits(), x.add(y).to_bits(), x.grow().to_bits(),
            x.shrink().to_bits(), x.large() as u8, bump.to_bits(), scores[0].to_bits());
    }
}
"""


def encode(n, shift, negative):
    """Pack a rounded, nonnegative count of minimum subnormals."""
    m = rounded(n, shift)
    sign = SIGN if negative else 0
    if m >= 1 << 2098:
        return sign | INF
    distance = max(0, m.bit_length() - 53)
    return sign | ((distance << 52) + (m >> distance))


def addition(a, b):
    x, y = a & (SIGN - 1), b & (SIGN - 1)
    if max(x, y) > INF or (x == y == INF and a != b):
        return None
    if x == INF or y == INF:
        return a if x == INF else b
    z = (-units(x) if a & SIGN else units(x)) + (-units(y) if b & SIGN else units(y))
    return encode(abs(z), 0, z < 0 or (a == b == SIGN))


def multiply(word, factor, shift):
    magnitude = word & (SIGN - 1)
    if magnitude > INF:
        return None
    if magnitude == INF:
        return word
    return encode(units(magnitude) * factor, shift, word & SIGN)


def expected(a, b):
    grow = multiply(a, 4661225614328463, 52)
    rescale = grow is not None and LIMIT < grow <= INF
    def shrink(x):
        return multiply(x, 4586997231980143, 351)

    return (addition(a, b), grow, shrink(a), int(LIMIT < a <= INF),
            shrink(grow) if rescale else grow, shrink(b) if rescale else b)


def vectors():
    for sign in [0, SIGN]:
        for exponent in range(2048):
            for fraction in [0, 1, 2, QUIET - 1, QUIET, QUIET + 1, (1 << 52) - 1]:
                a = sign | (exponent << 52) | fraction
                for b in [a, a ^ SIGN, sign | (max(0, exponent - 53) << 52)]:
                    yield a, b
    for a in range(LIMIT - 2, LIMIT + 3):
        for b in [0, SIGN, 1, INF - 1, INF, INF + 1]:
            yield a, b


def rattle_probe(root, out, tool):
    """Extract the concrete update statements, retaining their order."""
    text = (root / "rattle/src/general/sat.rt").read_text()
    update = next(line.strip() for line in text.splitlines() if "self.activity[x] +=" in line)
    start = text.index("            bump *=")
    end = text.index("            let forced", start)
    block = text[start:end].replace("&mut s.activity", "&mut scores")
    grow, limit = block.strip().splitlines()[:2]
    scale = next(line.strip() for line in block.splitlines() if "bump *=" in line and line.strip() != grow)
    condition = limit.strip().removeprefix("if ").removesuffix(" {")
    source = """#![dialect(Rust)]
use std::io::Read;

fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    for line in text.lines() {
        let mut words = line.split_ascii_whitespace();
        let x = f64::from_bits(words.next().unwrap().parse::<u64>().unwrap());
        let y = f64::from_bits(words.next().unwrap().parse::<u64>().unwrap());
        let mut scores = [y];
        let mut sum = x;
        let mut grown = x;
        let mut shrunk = x;
        let mut bump = x;
        @ADD@
        @GROW@
        @SCALE@
        let above = @LARGE@;
        @BLOCK@
        println!("{} {} {} {} {} {} {} {}", x.to_bits(), y.to_bits(), sum.to_bits(),
            grown.to_bits(), shrunk.to_bits(), above as u8, bump.to_bits(), scores[0].to_bits());
    }
}
"""
    source = (source.replace("@ADD@", update.replace("self.activity[x]", "sum").replace("bump", "y"))
              .replace("@GROW@", grow.replace("bump", "grown"))
              .replace("@SCALE@", scale.replace("bump", "shrunk"))
              .replace("@LARGE@", condition.replace("bump", "x")).replace("@BLOCK@", block))
    src = out / "activity.rt"
    src.write_text(source)
    deps = {"core": "", "os": "core", "access": "core,os", "heap": "core,access,os",
            "global": "core", "alloc": "core,os,access,heap,global", "std": "core,access,alloc,global,heap,os"}
    libraries = [f"{name}={tool}/library/{name}/src/lib.rt" + ("," + req if req else "")
                 for name, req in deps.items()]
    exe = out / "activity"
    subprocess.run([tool / "build/rattle", "build", "--unproved", "-O3", "--whole-program",
                    "--threads", "4", "--crate-name", "activity", "--output", exe,
                    "--library-crates", ",".join(deps), *libraries, f"activity={src},core,std"], check=True)
    return exe, source


def verify(root, out, tool=None):
    out.mkdir()
    if tool is None:
        text = (root / "rust/src/sat.rs").read_text()
        start = text.index("trait Activity: Copy")
        end = text.index("struct Search<", start)
        methods = text[start:end]
        src = out / "activity.rs"
        src.write_text(methods + HARNESS)
        exe = out / "activity"
        subprocess.run(["rustc", "--edition=2021", "-C", "linker=gcc", "-O", str(src), "-o", str(exe)],
                       check=True)
    else:
        exe, methods = rattle_probe(root, out, tool)
    raw = out / "observations.txt"
    with raw.open("x") as stream:
        subprocess.run([str(exe.resolve())], input="".join(f"{a} {b}\n" for a, b in vectors()),
                       text=True, check=True, stdout=stream)
    count = special = 0
    with raw.open() as stream:
        for pair, line in zip(vectors(), stream, strict=True):
            a, b, *got = map(int, line.split())
            if pair != (a, b):
                raise ValueError("mismatched machine inputs")
            for k, (gold, value) in enumerate(zip(expected(a, b), got, strict=True)):
                if gold is None:
                    special += 1
                    # Arithmetic NaNs must be quiet. Payloads are not portable.
                    if (value & (INF | QUIET)) != (INF | QUIET):
                        raise ValueError((a, b, k, "quiet NaN", value))
                elif gold != value:
                    raise ValueError((a, b, k, gold, value))
            count += 1
    result = dict(source=hashlib.sha256(methods.encode()).hexdigest(),
                  vectors=count, observations=count*6, nan_classes=special)
    (out / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"> INFO: [activity] {result}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--rattle", type=Path)
    args = parser.parse_args()
    try:
        verify(Path.cwd(), args.out, args.rattle)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        print(f"> ERR: [activity] {exc}", file=sys.stderr)
        sys.exit(1)
