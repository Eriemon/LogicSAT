

https://github.com/user-attachments/assets/3365f84a-5225-40d4-a42b-9d7651b8507b



<p align="center">
  <a href="README.md"><strong>中文</strong></a> &nbsp; | &nbsp; <a href="README-EN.md">English</a>
</p>

<p align="center">
  <img src="assets/readme/overview.png" width="100%" alt="LogicSAT. RTL equivalence checking.">
</p>

**LogicSAT 是一款用 Rust 编写的 RTL 逻辑等价性验证工具。** 传入修改前后的两份设计，检查它们在相同输入下的输出是否一致。

> 把 FIFO 的写使能简化成 `push & !full`，满时就不会再写入。但如果这一拍恰好也有人读呢？仓库里的例子只改了这一行。第六帧，原设计还有四项，改过的设计只剩三项。

**[下载最新版本](https://github.com/Eriemon/LogicSAT/releases/latest)** · [运行 FIFO 示例](#演示) · [命令手册](rust/README.md) · [功能边界](docs/compatibility.md) · [引用](#作者与引用)

- **最短反例。** 保留全部输入和时序约束，用增量 SAT 查找最早的可见差异，列出信号名和两侧的值。可导出 VCD 和 WaveJSON。
- **等价性证明。** 用 `equiv` 比较组合逻辑或检查指定帧数，用 `induct` 从复位起点证明状态关系。也可直接核对 RTL 与独立网表。
- **单文件运行。** Linux musl 版为 6.63 MB。RTL 前端、SAT 求解和证明复核集成在程序中，可运行受支持的 Yosys SAT 脚本和 EQY 配置，无需另装这两种工具。

<p align="center">
  <img src="assets/readme/benchmark.png" width="100%" alt="Four small combinational designs, each with and without an injected fault. LogicSAT had lower median end-to-end time on all eight checks. Geometric mean speedups were 19.0× over Yosys SAT and 74.9× over EQY.">
</p>

选取仓库中的 4 组小型组合电路，每组先证明等价，再注入一处故障。三款工具的 8 项判定一致。图中加速比按各项耗时中位数的比值取几何平均，包含进程启动和 RTL 解析，仅适用于这组用例。[逐项数据与复现方法](docs/release/validation.md)

## 版本历史

| 版本 | 主要变化 |
| --- | --- |
| [**v1.0.0**](https://github.com/Eriemon/LogicSAT/releases/tag/v1.0.0) | 首次发布 Rust 单文件版。支持组合与时序等价检查、最短反例、波形导出和证明复核。[完整说明](docs/release/v1.0.0.md) |

## 演示

<!-- Video link reserved for the approved public location. Keep the binary out of Git and GitHub Releases. -->

用[参考 RTL](tests/complex_rtl/test_gold.sv)和[候选 RTL](tests/complex_rtl/test_gate.sv)做两次检查。两个文件各有八个顶层，这里选 `fifo4`。下载程序后在仓库根目录打开 PowerShell。

```powershell
$v = ".\logicsat-windows-x86_64.exe"
$gold = "tests/complex_rtl/test_gold.sv"
$gate = "tests/complex_rtl/test_gate.sv"
& $v induct fifo4 $gold -- $gate -reset rst 1 -verify
& $v equiv fifo4 $gold -- $gate -DINJECT_FAULT=1 -reset rst 1 -seq 10 -dump_vcd fifo.vcd -verify
$LASTEXITCODE
```

第一条检查返回 `s INDUCTIVE`。第二条在候选侧注入故障，预期退出码为 1。以下摘录保留了首次差异和两侧的值。

```text
s COUNTEREXAMPLE
c first_diff frame=6 signals=full,level
...
v 6 full gold=1 gate=0
v 6 level gold=100 gate=011
```

`-seq 5` 只会得到 `BOUNDED 5`。换成 10、20 或 32 帧，最短反例都停在第六帧。[查看其余七个例子](docs/tests/complex_rtl/README.md)

## 下载

从[最新稳定版](https://github.com/Eriemon/LogicSAT/releases/latest)选择一个文件，使用同一版本的 [SHA256SUMS](https://github.com/Eriemon/LogicSAT/releases/latest/download/SHA256SUMS) 核对下载内容。

| 平台 | 文件 | 适用场景 |
| --- | --- | --- |
| Linux x86-64 | [logicsat-linux-x86_64-musl](https://github.com/Eriemon/LogicSAT/releases/latest/download/logicsat-linux-x86_64-musl) | 静态链接，优先考虑跨发行版使用 |
| Linux x86-64 | [logicsat-linux-x86_64-gnu](https://github.com/Eriemon/LogicSAT/releases/latest/download/logicsat-linux-x86_64-gnu) | 静态 glibc 构建，适合 GNU/Linux 环境 |
| Windows x64 | [logicsat-windows-x86_64.exe](https://github.com/Eriemon/LogicSAT/releases/latest/download/logicsat-windows-x86_64.exe) | 原生控制台程序，在 Wine 下验收 |

单文件直接读取用户提供的 RTL。Linux 下载后需赋予可执行权限。可将程序改名为 `logicsat` 或 `logicsat.exe`。

## 从源码构建

在仓库根目录使用近期的 Rust 工具链。Cargo 使用仓库内的锁文件。标准测试自带 RTL，无需私有数据。

```sh
cargo build --release --locked --manifest-path rust/Cargo.toml
cargo test --release --locked --manifest-path rust/Cargo.toml
```

## 功能入口

| 命令 | 用途 |
| --- | --- |
| `read`、`sat` | 读取 RTL，求解 DIMACS、信号约束与性质 |
| `equiv`、`induct` | 做组合比较、有限展开和归纳证明 |
| `equiv-json`、`blif`、`equiv-blif` | 读取独立 JSON 网表，导出和重新核对 BLIF |
| `prove`、`cnf`、`check`、`drup`、`drat`、`derive`、`lrat` | 导出公式，生成与复核支持的证明格式 |
| `-p`、`-s`、`eqy` | 执行受支持的 Yosys 风格脚本和 EQY 配置 |

查看退出码时也要看状态行。`BOUNDED N` 只覆盖 N 个采样点，`UNKNOWN` 表示未决。如果设计显式判断 X 值，请根据预期语义选择 `-enable_undef`，主输入必须确定时可配合 `-set-def-inputs`。详见[兼容性与已知差异](docs/compatibility.md)。

## 目录与许可

- [Rust](rust/) 是当前产品。[Rattle](rattle/) 预留给将来的独立实现。
- [测试目录](tests/) 提供公开回归、RTL 样例和独立基准驱动。[数据格式](dataset/README.md)公开，私有样本、参考设计和运行日志单独保存。
- [文档索引](docs/README.md)包含技术说明、适用范围与[发布流程](docs/release/README.md)。

## Star 历史

<a href="https://www.star-history.com/?repos=Eriemon/LogicSAT&amp;type=date">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://api.star-history.com/chart?repos=Eriemon/LogicSAT&amp;type=date&amp;theme=dark">
    <img alt="GitHub stars for Eriemon/LogicSAT over time" src="https://api.star-history.com/chart?repos=Eriemon/LogicSAT&amp;type=date">
  </picture>
</a>

## 作者与引用

Jiyuan Liu、He Li · Southeast University（东南大学）· HIQC（Heterogeneous Intelligence and Quantum Computing Laboratory）

### 相关论文与后续工作

[Fibo](https://eriemon.github.io/fibo-fpt2026.html) 研究如何协调多个智能体生成和修订 FPGA RTL。修订之后，工程师还需要判断哪些改动保留了原设计的行为。LogicSAT 可以用参考设计和修订后的 RTL 检查这一点，并在发现差异时给出可重放的输入序列。

后续工作包括扩展时钟与存储器语义，以及开发独立的 Rattle 实现。详见[路线图](docs/roadmap.md)。

### FPT 2026 论文引用

引用 Fibo 的研究方法时，请使用以下论文条目。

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

### 软件引用

如果在研究、教学或工程中使用了 LogicSAT，请引用 [CITATION.cff](CITATION.cff) 中的软件条目，并注明实际使用的版本。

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
  <a href="rust/README.md">使用手册</a>
  <span>&nbsp;&bull;&nbsp;</span>
  <a href="LICENSE">Apache License 2.0 (Apache-2.0)</a>
  <span>&nbsp;&bull;&nbsp;</span>
  <a href="CITATION.cff">引用</a>
  <span>&nbsp;&bull;&nbsp;</span>
  <a href="mailto:erie@seu.edu.cn">联系</a>
</p>
