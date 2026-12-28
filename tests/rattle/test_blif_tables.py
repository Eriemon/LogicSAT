"""Exhaustively test the production four-input BLIF encoder and reader."""
from pathlib import Path
import argparse
import subprocess
import tempfile


def harness(source, compact):
    """Build a standalone test from the actual encoder and decoder bodies."""
    def block(begin, end):
        start = source.index(begin)
        return source[start:source.index(end, start)]

    helpers = block("fn fragments(", "fn emit(")
    reader = block("fn cover(", "// Only canonical") + block("fn next_line", "fn check(")
    rows = block("    let mut rows = [[[0u8;", "    let parts =")
    code = r'''#![dialect(Rust)]
use std::io::{self, Write};
type Res<T> = Result<T, String>;
'''
    code += helpers + reader
    if compact:
        start = compact.index("fn compact_rows(")
        code += compact[start:compact.index("fn emit(", start)]
    code += "fn main() {\n" + rows + r'''
    let table = fragments(&rows[4]);
    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut bytes = Vec::new();
    for bits in 0..=u16::MAX {
        bytes.clear();
        write_four(&mut bytes, &table, bits).unwrap();
'''
    if compact:
        code += r'''
        let mut encoded = [0u8; 112];
        let length = compact_rows(bits, &mut encoded);
        bytes = encoded[..length].to_vec();
'''
    code += r'''
        let mut text = std::str::from_utf8(&bytes).unwrap();
        assert_eq!(read_cover(&mut text, 4).unwrap(), bits);
        assert!(text.is_empty());
        out.write_all(&[bytes.len() as u8]).unwrap();
        out.write_all(&bytes).unwrap();
    }
    out.flush().unwrap();
}
'''
    return code


def verify(data, compact):
    """Interpret each bit pattern independently, with the first input at bit zero."""
    masks = {}
    for row in range(16):
        word = f"{row:04b}"[::-1].encode()
        for ignored in range(16):
            cube = bytes(45 if ignored >> i & 1 else v for i, v in enumerate(word))
            masks[cube + b" 1\n"] = masks.get(cube + b" 1\n", 0) | (1 << row)
    position = 0
    for expected in range(65536):
        size = data[position]
        position += 1
        payload = data[position:position + size]
        position += size
        mask = 0
        for i in range(0, size, 7):
            mask |= masks[payload[i:i + 7]]
        if mask != expected:
            raise AssertionError((expected, mask))
        if not compact:
            canonical = b"".join(f"{i:04b}"[::-1].encode() + b" 1\n"
                                 for i in range(16) if expected >> i & 1)
            if canonical != payload:
                raise AssertionError(expected)
    if position != len(data):
        raise AssertionError("extra bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("toolchain", type=Path)
    parser.add_argument("--compact", type=Path)
    args = parser.parse_args()
    root = args.toolchain
    with tempfile.TemporaryDirectory() as work:
        main = Path(work) / "main.rt"
        binary = Path(work) / "tables"
        main.write_text(harness(args.source.read_text(), args.compact.read_text() if args.compact else None))
        deps = dict(core="", os=",core", access=",core,os", heap=",core,access,os",
                    global_=",core", alloc=",core,global", std=",core,access,alloc,global,heap,os")
        libs = {k.rstrip("_"): v for k, v in deps.items()}
        subprocess.run([root / "build/rattle", "build", "--unproved", "-O3", "--whole-program",
                        "--crate-name", "tables", "--output", binary, "--library-crates", ",".join(libs),
                        *(f"{k}={root}/library/{k}/src/lib.rt{v}" for k, v in libs.items()),
                        f"tables={main},core,std"], check=True, timeout=120)
        verify(subprocess.check_output([binary], timeout=30), args.compact is not None)
        print("> INFO: [BLIF] checked 65536 functions")
