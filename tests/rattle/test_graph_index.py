"""Exercise the production gate index with deterministic collisions and growth."""
from pathlib import Path
import subprocess
import sys
import tempfile


def harness(src):
    start = src.index("use std::cell::RefCell;")
    end = src.index("    pub fn any(")
    count = src.index("    pub(crate) fn input_count(")
    return ("#![dialect(Rust)]\ntype Lit = i32;\n" + src[start:end] +
            src[count:src.index("    pub fn node(", count)] + "}\n" + r"""
fn main() {
    let g = Logic::new(false);
    assert!(g.inputs(0).is_empty());
    let words = g.inputs(512);
    assert_eq!(words[0].one, 2);
    assert_eq!(words[511].one, 513);
    // Force the compact index to see two different operations with
    // the same tag and initial slot before exercising the real transition.
    let mut index = Graph::default();
    index.ops = vec![Op::Input; 514];
    index.intern = vec![0; 4096];
    let a = Op::And(-493, 161);
    let b = Op::And(-182, 181);
    let route_mask = !Graph::ID | 4095;
    assert_eq!(Graph::route(a) & route_mask, Graph::route(b) & route_mask);
    assert_eq!(index.intern_gate(a, 514), 514);
    index.ops.push(a);
    assert_eq!(index.intern_gate(b, 515), 515);
    index.ops.push(b);
    assert_eq!(index.intern_gate(a, 516), 514);
    assert_eq!(index.intern_gate(b, 516), 515);
    let mut ids = Vec::new();
    // The first sign pair, reversed order and duplicate calls must
    // still resolve to one literal, even after the last resize.
    for i in 2..514 {
        for j in i+1..514 {
            let a = g.and(i, -j);
            let b = g.xor(-i, j);
            assert!(a > 0 && b < 0 && a != -b);
            ids.push((i, j, a, b));
        }
    }
    assert_eq!(g.data.borrow().gates, ids.len() * 2);
    assert!(g.data.borrow().small.is_empty());
    assert!(!g.data.borrow().intern.is_empty());
    for (i, j, a, b) in ids {
        assert_eq!(g.and(-j, i), a);
        assert_eq!(g.xor(j, -i), b);
        assert_eq!(g.xor(-j, -i), -b);
    }
    assert_eq!(g.input_count(), 512);
    let remaining = 4_000_000 - g.data.borrow().ops.len();
    let last = g.inputs(remaining);
    assert_eq!(last.last().unwrap().one, 3_999_999);
    assert_eq!(g.input_count(), remaining + 512);
    assert!(g.inputs(0).is_empty());
    if std::env::args().len() > 1 { g.inputs(1); }
    println!("complete");
}
""")


def check(source, toolchain):
    with tempfile.TemporaryDirectory() as work:
        main = Path(work) / "main.rt"
        binary = Path(work) / "gates"
        main.write_text(harness(source.read_text()))
        libs = {"core": "", "os": ",core", "access": ",core,os", "heap": ",core,access,os",
                "global": ",core", "alloc": ",core,global", "std": ",core,access,alloc,global,heap,os"}
        subprocess.run([toolchain / "build/rattle", "build", "--unproved", "-O3", "--whole-program",
                        "--crate-name", "gates", "--output", binary, "--library-crates", ",".join(libs),
                        *(f"{k}={toolchain}/library/{k}/src/lib.rt{v}" for k, v in libs.items()),
                        f"gates={main},core,std"], check=True, timeout=120)
        if subprocess.check_output([binary], timeout=30) != b"complete\n":
            raise AssertionError("incomplete gate check")
        p = subprocess.run([binary, "overflow"], cwd=work, capture_output=True, timeout=30)
        if p.returncode == 0 or b"logic node budget" not in p.stderr:
            raise AssertionError((p.returncode, p.stderr[:300]))
        print("> INFO: [graph] 261632 gates checked, node limit enforced")


if __name__ == "__main__":
    check(Path(sys.argv[1]), Path(sys.argv[2]))
