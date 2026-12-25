# LogicSAT

[简体中文](README-CN.md) · [Releases](https://github.com/Eriemon/LogicSAT/releases) · [CLI guide](rust/README.md) · [Supported features](docs/compatibility.md)

LogicSAT is a standalone Rust tool for RTL equivalence checking and SAT-based verification. It reads Verilog, a subset of SystemVerilog and supported RTLIL constructs. It can prove equivalence, check properties, or show the shortest failing prefix of a bounded query. Its native solver, RTL frontend and proof checker run without Yosys or EQY installed.

## Download

Choose one executable from the [latest stable release](https://github.com/Eriemon/LogicSAT/releases/latest). Download [SHA256SUMS](https://github.com/Eriemon/LogicSAT/releases/latest/download/SHA256SUMS) from the same release to verify it.

| Platform | File | When to choose it |
| --- | --- | --- |
| Linux x86-64 | [logicsat-linux-x86_64-musl](https://github.com/Eriemon/LogicSAT/releases/latest/download/logicsat-linux-x86_64-musl) | Static build for portability |
| Linux x86-64 | [logicsat-linux-x86_64-gnu](https://github.com/Eriemon/LogicSAT/releases/latest/download/logicsat-linux-x86_64-gnu) | Static glibc build for GNU/Linux |
| Windows x64 | [logicsat-windows-x86_64.exe](https://github.com/Eriemon/LogicSAT/releases/latest/download/logicsat-windows-x86_64.exe) | Native console executable, tested under Wine |

The executable takes your design files as input. On Linux, make the downloaded file executable. You can rename it to `logicsat` or `logicsat.exe`.

## Build and try the FIFO example

With a current Rust toolchain, run these commands from the repository root. Cargo uses the checked-in lockfile. The tests include their own RTL fixtures.

```sh
cargo build --release --locked --manifest-path rust/Cargo.toml
cargo test --release --locked --manifest-path rust/Cargo.toml
v=./rust/target/release/logicsat
"$v" --version
"$v" induct fifo4 tests/complex_rtl/test_gold.sv -- tests/complex_rtl/test_gate.sv -reset rst 1 -verify
```

The correct implementation reports `s INDUCTIVE`. Now enable a fault that drops a write when a full FIFO is read and written on the same edge.

```sh
"$v" equiv fifo4 tests/complex_rtl/test_gold.sv -- tests/complex_rtl/test_gate.sv -DINJECT_FAULT=1 -reset rst 1 -seq 10 -dump_vcd fifo.vcd -verify
```

The second command intentionally exits with code 1. It reports the first mismatch on frame 6.

```text
s COUNTEREXAMPLE
c first_diff frame=6 signals=full,level
```

The reset transition is frame 0. The next four writes fill the FIFO. On frame 5 both sides read, but only the reference accepts the replacement write. On frame 6 the reference holds four words and the faulty implementation holds three. [More examples](docs/tests/complex_rtl/README.md)

## Commands and results

| Command | Purpose |
| --- | --- |
| `read`, `sat` | Elaborate RTL, solve DIMACS or RTL queries, and check properties |
| `equiv`, `induct` | Compare two designs combinationally, across a bounded trace or by induction |
| `equiv-json`, `blif`, `equiv-blif` | Compare against a supplied JSON netlist or export and recheck BLIF |
| `prove`, `cnf`, `check`, `drup`, `drat`, `derive`, `lrat` | Generate problems and verify supported proof formats |
| `-p`, `-s`, `eqy` | Run supported Yosys-style scripts or EQY configurations |

Read the status line in addition to the exit code. `BOUNDED N` covers N samples only. `UNKNOWN` is inconclusive. For designs that test X values, select the intended semantics explicitly with `-enable_undef` and, when appropriate, `-set-def-inputs`. See [coverage and known differences](docs/compatibility.md).

## Repository

- [Rust](rust/) contains the production implementation. [Rattle](rattle/) is reserved for a future independent implementation.
- [Tests](tests/) contains the public regression suite, RTL fixtures and optional benchmark drivers. The [benchmark format](dataset/README.md) is public. Private inputs, external reference designs and raw run logs are excluded.
- [Documentation](docs/README.md) covers the implementation, limitations and [release procedure](docs/release/README.md).

[Apache License 2.0](LICENSE)
