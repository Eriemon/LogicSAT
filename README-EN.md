<p align="center">
  <a href="README.md">Chinese</a> &nbsp; | &nbsp; <a href="README-EN.md"><strong>English</strong></a>
</p>

<p align="center">
  <img src="assets/readme/overview.png" width="100%" alt="LogicSAT. RTL equivalence checking.">
</p>

<p align="center">
  <a href="LICENSE"><img alt="Apache-2.0 license" src="https://img.shields.io/badge/license-Apache--2.0-2ad4ee"></a>
  <a href="https://github.com/Eriemon/LogicSAT/tree/v1.3.0"><img alt="LogicSAT v1.3.0" src="https://img.shields.io/badge/version-v1.3.0-8ce85d"></a>
  <img alt="Written in Rust and Rattle" src="https://img.shields.io/badge/language-Rust%20%2B%20Rattle-ffb85c">
  <img alt="RTL equivalence checking" src="https://img.shields.io/badge/target-RTL%20equivalence-8ce85d">
</p>

<p align="center">
  <strong>Compare RTL → Find the first mismatch → Verify the fix</strong><br>
  With the same inputs, when do the two designs first produce different outputs?
</p>

LogicSAT is an open-source RTL equivalence checker with independent Rust and Rattle implementations. It can prove that two designs agree under the conditions you specify. If it finds a counterexample, it shows which outputs differ first. You can export the trace as a waveform and inspect it cycle by cycle.

## History

| Version | Highlights |
| --- | --- |
| [**v1.3.0**](https://github.com/Eriemon/LogicSAT/tree/v1.3.0) | Checks induction patterns by register behavior and data dependencies. Improves RTL tokenization, array access and counterexample replay. Adds Lean proofs and differential tests. [Release notes](docs/release/v1.3.0.md) |
| [**v1.2.0**](https://github.com/Eriemon/LogicSAT/releases/tag/v1.2.0) | Fixes case-expression widths in both implementations and signed parameter extension in Rattle. Reduces RTL elaboration and BLIF validation overhead. [Release notes](docs/release/v1.2.0.md) |
| [**v1.1.0**](https://github.com/Eriemon/LogicSAT/releases/tag/v1.1.0) | Adds an experimental Rattle executable for Linux x86-64, with faster combinational checks, counterexample replay and netlist validation. [Release notes](docs/release/v1.1.0.md) |
| [**v1.0.0**](https://github.com/Eriemon/LogicSAT/releases/tag/v1.0.0) | First standalone Rust release. Combinational and sequential equivalence, shortest counterexamples, waveform export and proof checking. [Release notes](docs/release/v1.0.0.md) |

## Demo

A four-entry FIFO is full when a read and a write arrive on the same clock edge. The read frees a slot for the new word. Changing `push & (take | !full)` to `push & !full` blocks that write.

The [reference](tests/complex_rtl/test_gold.sv) and [candidate](tests/complex_rtl/test_gate.sv) each contain eight modules. From the repository root, run the Linux executable on the `fifo4` pair. The second invocation enables a fault in the candidate.

```sh
v=./logicsat-linux-x86_64-musl
chmod +x "$v"
gold=tests/complex_rtl/test_gold.sv
gate=tests/complex_rtl/test_gate.sv
"$v" induct fifo4 "$gold" -- "$gate" -reset rst 1 -verify
"$v" equiv fifo4 "$gold" -- "$gate" -DINJECT_FAULT=1 -reset rst 1 -seq 10 -dump_vcd fifo.vcd -verify
```

The first command reports `s INDUCTIVE`. The second intentionally exits with code 1. Here are the first mismatched outputs from the trace.

```text
s COUNTEREXAMPLE
c first_diff frame=6 signals=full,level
...
v 6 full gold=1 gate=0
v 6 level gold=100 gate=011
```

A five-frame check only reports `BOUNDED 5`. With a bound of 10, 20 or 32, the shortest trace still ends on frame six. [Try the other seven examples](docs/tests/complex_rtl/README.md)

### Video walkthrough

**LogicSAT · Logic Lab** · 2:48 · English narration · Chinese and English subtitles

https://github.com/user-attachments/assets/3365f84a-5225-40d4-a42b-9d7651b8507b

## Download

For **v1.3.0**, [get the tagged source](https://github.com/Eriemon/LogicSAT/tree/v1.3.0) and follow the build instructions below. The binary links track the latest published release.

Choose one executable from the [latest stable release](https://github.com/Eriemon/LogicSAT/releases/latest). Download [SHA256SUMS](https://github.com/Eriemon/LogicSAT/releases/latest/download/SHA256SUMS) from the same release to verify it.

| Platform | File | When to choose it |
| --- | --- | --- |
| Linux x86-64 | [logicsat-linux-x86_64-musl](https://github.com/Eriemon/LogicSAT/releases/latest/download/logicsat-linux-x86_64-musl) | Static build for portability |
| Linux x86-64 | [logicsat-linux-x86_64-gnu](https://github.com/Eriemon/LogicSAT/releases/latest/download/logicsat-linux-x86_64-gnu) | Static glibc build for GNU/Linux |
| Linux x86-64 | [logicsat-rattle-linux-x86_64](https://github.com/Eriemon/LogicSAT/releases/latest/download/logicsat-rattle-linux-x86_64) | Experimental static Rattle build |
| Windows x64 | [logicsat-windows-x86_64.exe](https://github.com/Eriemon/LogicSAT/releases/latest/download/logicsat-windows-x86_64.exe) | Native console executable, tested under Wine |

The executable takes your design files as input. On Linux, make the downloaded file executable. You can rename it to `logicsat` or `logicsat.exe`.

## Build from source

Use a current Rust toolchain from the repository root. Cargo uses the checked-in lockfile and the tests use the included RTL fixtures. See the [Rattle build instructions](rattle/README.md) for the separate toolchain.

```sh
cargo build --release --locked --manifest-path rust/Cargo.toml
cargo test --release --locked --manifest-path rust/Cargo.toml
./rust/target/release/logicsat --version
```

## Benchmarks

Both v1.3.0 implementations matched the expected results on 506 combinational pairs and 8 public checks. Rattle was faster on **511/514** checks, with a **2.38×** geometric mean speedup over Rust. Each time is the median of 31 measured runs after one warm-up. Some checks regressed during development. [Method and limitations](docs/release/v1.3.0.md#english)

**Earlier four-tool benchmark.** The figure uses the last run that timed all four tools together. EQY and Yosys SAT were not rerun for v1.3.0.

<p align="center">
  <img src="assets/readme/benchmark.png" width="100%" alt="LogicSAT-rust and LogicSAT-rattle compared with Yosys SAT and EQY on 410 checks with valid results from all four tools.">
</p>

In that run, the Rust and Rattle builds matched all 506 combinational pairs and 8 public checks on the same Linux host. All four tools passed 410 checks. Each valid time is the median of 31 measured runs. Rattle was faster than Rust on 410 of those checks, with a geometric mean speedup of **2.37×**. The figure highlights the highest speedup per category. The other 104 checks timed out or failed reference validation. [Full results](docs/rattle/comparison.md) · [Optimizations and regressions](docs/rattle/spawn-latency.md) · [LS-1278 replay discrepancy](docs/rattle/integrity-audit.md)

## Commands and results

- **Find the first mismatch.** Incremental SAT searches for the shortest failing prefix under the full set of constraints. See the signal names and both values, or export VCD and WaveJSON.
- **Choose the proof.** Use `equiv` for a combinational comparison or a bounded trace. Use `induct` to prove a state relation after reset. You can also check RTL against an independent netlist.
- **Run one executable.** The Linux Rust musl build is 6.63 MB and the Rattle build is 7.09 MB. The frontend, SAT solver and proof checker handle supported Yosys SAT scripts and EQY jobs without either external tool installed.

[Command-line guide](rust/README.md)

| Command | Purpose |
| --- | --- |
| `read`, `sat` | Elaborate RTL, solve DIMACS or RTL queries, and check properties |
| `equiv`, `induct` | Compare two designs combinationally, across a bounded trace or by induction |
| `equiv-json`, `blif`, `equiv-blif` | Compare against a supplied JSON netlist or export and recheck BLIF |
| `prove`, `cnf`, `check`, `drup`, `drat`, `derive`, `lrat` | Generate problems and verify supported proof formats |
| `-p`, `-s`, `eqy` | Run supported Yosys-style scripts or EQY configurations |

Read the status line in addition to the exit code. `BOUNDED N` covers N samples only. `UNKNOWN` is inconclusive. For designs that test X values, select the intended semantics explicitly with `-enable_undef` and, when appropriate, `-set-def-inputs`. See [coverage and known differences](docs/compatibility.md).

## Repository

- [Rust](rust/) contains the production implementation. [Rattle](rattle/) is an independent experimental implementation that passed [506 combinational comparisons and 153 CLI regression tests](docs/rattle/comparison.md). See the [roadmap](docs/roadmap.md).
- [Tests](tests/) contains the public regression suite, RTL fixtures and optional benchmark drivers. The [benchmark format](dataset/README.md) is public. Private inputs, external reference designs and raw run logs are excluded.
- [Documentation](docs/README.md) covers the implementation, limitations and [release procedure](docs/release/README.md).

## Star History

<a href="https://www.star-history.com/?repos=Eriemon/LogicSAT&amp;type=date">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://api.star-history.com/chart?repos=Eriemon/LogicSAT&amp;type=date&amp;theme=dark">
    <img alt="GitHub stars for Eriemon/LogicSAT over time" src="https://api.star-history.com/chart?repos=Eriemon/LogicSAT&amp;type=date">
  </picture>
</a>

## Authors and citation

Jiyuan Liu and He Li · Southeast University · HIQC (Heterogeneous Intelligence and Quantum Computing Laboratory)

### Software citation

If you use LogicSAT in research, teaching or engineering, cite the software using [CITATION.cff](CITATION.cff) and specify the version you used.

```bibtex
@software{liu_2026_logicsat,
  author  = {Liu, Jiyuan and Li, He},
  title   = {{LogicSAT}: {RTL} Equivalence Checking in {Rust} and {Rattle}},
  year    = {2026},
  version = {1.3.0},
  url     = {https://github.com/Eriemon/LogicSAT},
  license = {Apache-2.0},
  note    = {Standalone RTL equivalence checker and SAT solver}
}
```

---

<p align="center">
  <a href="rust/README.md">CLI guide</a>
  <span>&nbsp;&bull;&nbsp;</span>
  <a href="LICENSE">Apache License 2.0 (Apache-2.0)</a>
  <span>&nbsp;&bull;&nbsp;</span>
  <a href="CITATION.cff">Citation</a>
  <span>&nbsp;&bull;&nbsp;</span>
  <a href="mailto:erie@seu.edu.cn">Contact</a>
</p>
