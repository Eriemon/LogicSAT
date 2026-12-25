<p align="center">
  <a href="README.md">Chinese</a> &nbsp; | &nbsp; <a href="README-EN.md"><strong>English</strong></a>
</p>

<p align="center">
  <img src="assets/readme/overview.png" width="100%" alt="LogicSAT. RTL equivalence checking.">
</p>

**LogicSAT checks whether two RTL designs behave the same.** Run a single Rust executable on Linux or Windows with a reference design, a candidate and the reset conditions.

> A one-line change to a FIFO makes the write enable read `push & !full`. What happens if a read frees a slot on that very edge? In the included example, both designs agree for five frames. On frame six, the original holds four words and the edited version holds three.

**[Download the latest release](https://github.com/Eriemon/LogicSAT/releases/latest)** · [Try the FIFO](#demo) · [CLI guide](rust/README.md) · [Supported features](docs/compatibility.md) · [Cite](#authors-and-citation)

- **Find the first mismatch.** Incremental SAT searches for the shortest failing prefix under the full set of constraints. See the signal names and both values, or export VCD and WaveJSON.
- **Choose the proof.** Use `equiv` for a combinational comparison or a bounded trace. Use `induct` to prove a state relation after reset. You can also check RTL against an independent netlist.
- **Run one executable.** The Linux musl build is 6.63 MB. The Rust frontend, SAT solver and proof checker handle supported Yosys SAT scripts and EQY jobs without either external tool installed.

<p align="center">
  <img src="assets/readme/benchmark.png" width="100%" alt="Four small combinational designs, each with and without an injected fault. LogicSAT had lower median end-to-end time on all eight checks. Geometric mean speedups were 19.0× over Yosys SAT and 74.9× over EQY.">
</p>

Each of the four small combinational designs was checked twice, once as written and once with an injected fault. All three tools agreed on all eight outcomes. Speedups are geometric means of per-check median time ratios, including startup and RTL parsing. [Measurements, commands and scope](docs/release/validation.md)

## History

| Version | Highlights |
| --- | --- |
| [**v1.0.0**](https://github.com/Eriemon/LogicSAT/releases/tag/v1.0.0) | First standalone Rust release. Combinational and sequential equivalence, shortest counterexamples, waveform export and proof checking. [Release notes](docs/release/v1.0.0.md) |

## Demo

<!-- Video link reserved for the approved public location. Keep the binary out of Git and GitHub Releases. -->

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

## Download

Choose one executable from the [latest stable release](https://github.com/Eriemon/LogicSAT/releases/latest). Download [SHA256SUMS](https://github.com/Eriemon/LogicSAT/releases/latest/download/SHA256SUMS) from the same release to verify it.

| Platform | File | When to choose it |
| --- | --- | --- |
| Linux x86-64 | [logicsat-linux-x86_64-musl](https://github.com/Eriemon/LogicSAT/releases/latest/download/logicsat-linux-x86_64-musl) | Static build for portability |
| Linux x86-64 | [logicsat-linux-x86_64-gnu](https://github.com/Eriemon/LogicSAT/releases/latest/download/logicsat-linux-x86_64-gnu) | Static glibc build for GNU/Linux |
| Windows x64 | [logicsat-windows-x86_64.exe](https://github.com/Eriemon/LogicSAT/releases/latest/download/logicsat-windows-x86_64.exe) | Native console executable, tested under Wine |

The executable takes your design files as input. On Linux, make the downloaded file executable. You can rename it to `logicsat` or `logicsat.exe`.

## Build from source

Use a current Rust toolchain from the repository root. Cargo uses the checked-in lockfile and the tests use the included RTL fixtures.

```sh
cargo build --release --locked --manifest-path rust/Cargo.toml
cargo test --release --locked --manifest-path rust/Cargo.toml
./rust/target/release/logicsat --version
```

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

## Star History

<a href="https://www.star-history.com/?repos=Eriemon/LogicSAT&amp;type=date">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://api.star-history.com/chart?repos=Eriemon/LogicSAT&amp;type=date&amp;theme=dark">
    <img alt="GitHub stars for Eriemon/LogicSAT over time" src="https://api.star-history.com/chart?repos=Eriemon/LogicSAT&amp;type=date">
  </picture>
</a>

## Authors and citation

Jiyuan Liu and He Li · Southeast University · HIQC (Heterogeneous Intelligence and Quantum Computing Laboratory)

### Related research and future work

[Fibo](https://eriemon.github.io/fibo-fpt2026.html) studies how multiple agents can coordinate the generation and refinement of FPGA RTL. After a revision, engineers often need to check whether the new implementation preserves the original behavior. LogicSAT can compare the two designs and return a replayable input sequence when their outputs diverge.

Planned work includes broader clock and memory support and an independent Rattle implementation. See the [roadmap](docs/roadmap.md).

### FPT 2026 paper citation

Use this entry when citing the Fibo research.

```bibtex
@inproceedings{liu2026fibo,
  author    = {Liu, Jiyuan and Gu, Fangtian and Tang, Yongming and Li, He},
  title     = {{Fibo}: A Role-Orchestrated Agentic Reasoning Framework for Autonomous {FPGA} {RTL} Design},
  booktitle = {2026 International Conference on Field Programmable Technology (FPT)},
  year      = {2026},
  month     = dec,
  address   = {Honolulu, Hawaii, USA}
}
```

### Software citation

If you use LogicSAT in research, teaching or engineering, cite the software using [CITATION.cff](CITATION.cff) and specify the version you used.

```bibtex
@software{liu_2026_logicsat,
  author  = {Liu, Jiyuan and Li, He},
  title   = {{LogicSAT}: {RTL} Equivalence Checking in {Rust}},
  year    = {2026},
  version = {1.0.0},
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
