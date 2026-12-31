<p align="center">
  <a href="README.md"><strong>中文</strong></a> &nbsp; | &nbsp; <a href="README-EN.md">English</a>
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
  <strong>比较两份 RTL → 定位首次差异 → 验证修复</strong><br>
  输入相同，两份设计的输出会从哪一拍开始不同？
</p>

LogicSAT 是一款开源 RTL 等价性验证工具，提供 Rust 和 Rattle 两种独立实现。它可以证明两份设计在给定条件下等价，也可以找出让输出不同的输入序列，标出首次出现差异的信号，并导出波形供你逐拍查看。

## History

| 版本 | 主要变化 |
| --- | --- |
| [**v1.3.0**](https://github.com/Eriemon/LogicSAT/tree/v1.3.0) | 按寄存器行为和数据依赖识别归纳模板，改进 RTL 词法分析、数组选位与反例重放，新增 Lean 证明和差分测试。[完整说明](docs/release/v1.3.0.md) |
| [**v1.2.0**](https://github.com/Eriemon/LogicSAT/releases/tag/v1.2.0) | 修正两版 `case` 比较位宽和 Rattle 有符号参数扩展，减少 RTL 展开与 BLIF 核验开销。[完整说明](docs/release/v1.2.0.md) |
| [**v1.1.0**](https://github.com/Eriemon/LogicSAT/releases/tag/v1.1.0) | 新增 Linux x86-64 Rattle 实验版，优化组合等价证明、反例重放和网表核验。[完整说明](docs/release/v1.1.0.md) |
| [**v1.0.0**](https://github.com/Eriemon/LogicSAT/releases/tag/v1.0.0) | 首次发布 Rust 单文件版。支持组合与时序等价检查、最短反例、波形导出和证明复核。[完整说明](docs/release/v1.0.0.md) |

## 演示

深度为 4 的 FIFO 已经写满。此时读写请求同时到达，读操作刚好腾出一个位置。把写使能从 `push & (take | !full)` 改成 `push & !full`，这一拍的写入就会被丢弃。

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

### 视频演示

**LogicSAT · Logic Lab** · 2 分 48 秒 · 英语旁白 · 中英双语字幕

https://github.com/user-attachments/assets/3365f84a-5225-40d4-a42b-9d7651b8507b

## 下载

要使用 **v1.3.0**，请获取[该标签的源码](https://github.com/Eriemon/LogicSAT/tree/v1.3.0)，按下方说明构建。以下二进制链接指向最近发布的预编译版本。

从[最新稳定版](https://github.com/Eriemon/LogicSAT/releases/latest)选择一个文件，使用同一版本的 [SHA256SUMS](https://github.com/Eriemon/LogicSAT/releases/latest/download/SHA256SUMS) 核对下载内容。

| 平台 | 文件 | 适用场景 |
| --- | --- | --- |
| Linux x86-64 | [logicsat-linux-x86_64-musl](https://github.com/Eriemon/LogicSAT/releases/latest/download/logicsat-linux-x86_64-musl) | 静态链接，优先考虑跨发行版使用 |
| Linux x86-64 | [logicsat-linux-x86_64-gnu](https://github.com/Eriemon/LogicSAT/releases/latest/download/logicsat-linux-x86_64-gnu) | 静态 glibc 构建，适合 GNU/Linux 环境 |
| Linux x86-64 | [logicsat-rattle-linux-x86_64](https://github.com/Eriemon/LogicSAT/releases/latest/download/logicsat-rattle-linux-x86_64) | Rattle 实验版，静态链接 |
| Windows x64 | [logicsat-windows-x86_64.exe](https://github.com/Eriemon/LogicSAT/releases/latest/download/logicsat-windows-x86_64.exe) | 原生控制台程序，在 Wine 下验收 |

单文件直接读取用户提供的 RTL。Linux 下载后需赋予可执行权限。可将程序改名为 `logicsat` 或 `logicsat.exe`。

## 从源码构建

在仓库根目录使用近期的 Rust 工具链。Cargo 使用仓库内的锁文件。标准测试自带 RTL，无需私有数据。 Rattle 的构建命令见[独立说明](rattle/README.md)。

```sh
cargo build --release --locked --manifest-path rust/Cargo.toml
cargo test --release --locked --manifest-path rust/Cargo.toml
```

## 性能对比

v1.3.0 的 Rust 和 Rattle 均通过 506 对组合设计和 8 项公开检查。Rattle 在 **511/514** 项上快于 Rust，几何平均加速 **2.38×**。每项预热一次，取 31 次正式计时的中位数。开发过程中仍有部分项目出现回退。[测量方法与限制](docs/release/v1.3.0.md#简体中文)

**历史四工具对照**　下图来自最近一次四款工具同批实测。v1.3.0 未重新计时 EQY 和 Yosys SAT。

<p align="center">
  <img src="assets/readme/benchmark.png" width="100%" alt="LogicSAT-rust and LogicSAT-rattle compared with Yosys SAT and EQY on 410 checks with valid results from all four tools.">
</p>

该批次在同一台 Linux 主机上进行，Rust 和 Rattle 构建均在 506 对组合 RTL 和 8 项公开检查中给出清单预期结果。四款工具共同通过 410 项，每个有效结果取 31 次计时的中位数。Rattle 在其中 410 项快于 Rust，几何平均加速比为 **2.37×**。每类展示加速最高的一例。其余 104 项因参考工具超时或未通过验收而未计入四方汇总。[测量方法与完整结果](docs/rattle/comparison.md) · [优化与回退](docs/rattle/spawn-latency.md) · [LS-1278 仿真差异](docs/rattle/integrity-audit.md)

## 功能入口

- **最短反例。** 保留全部输入和时序约束，用增量 SAT 查找最早的可见差异，列出信号名和两侧的值。可导出 VCD 和 WaveJSON。
- **等价性证明。** 用 `equiv` 比较组合逻辑或检查指定帧数，用 `induct` 从复位起点证明状态关系。也可直接核对 RTL 与独立网表。
- **单文件运行。** Linux 的 Rust musl 版为 6.63 MB，Rattle 版为 7.09 MB。RTL 前端、SAT 求解和证明复核集成在程序中，可运行受支持的 Yosys SAT 脚本和 EQY 配置，无需另装这两种工具。

[命令行手册](rust/README.md)

| 命令 | 用途 |
| --- | --- |
| `read`、`sat` | 读取 RTL，求解 DIMACS、信号约束与性质 |
| `equiv`、`induct` | 做组合比较、有限展开和归纳证明 |
| `equiv-json`、`blif`、`equiv-blif` | 读取独立 JSON 网表，导出和重新核对 BLIF |
| `prove`、`cnf`、`check`、`drup`、`drat`、`derive`、`lrat` | 导出公式，生成与复核支持的证明格式 |
| `-p`、`-s`、`eqy` | 执行受支持的 Yosys 风格脚本和 EQY 配置 |

查看退出码时也要看状态行。`BOUNDED N` 只覆盖 N 个采样点，`UNKNOWN` 表示未决。如果设计显式判断 X 值，请根据预期语义选择 `-enable_undef`，主输入必须确定时可配合 `-set-def-inputs`。详见[兼容性与已知差异](docs/compatibility.md)。

## 目录与许可

- [Rust](rust/) 是稳定实现。[Rattle](rattle/) 是独立的实验实现，已通过 [506 对组合 RTL 和 153 项命令行回归](docs/rattle/comparison.md)。详见[路线图](docs/roadmap.md)。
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

### 软件引用

如果在研究、教学或工程中使用了 LogicSAT，请引用 [CITATION.cff](CITATION.cff) 中的软件条目，并注明实际使用的版本。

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
  <a href="rust/README.md">使用手册</a>
  <span>&nbsp;&bull;&nbsp;</span>
  <a href="LICENSE">Apache License 2.0 (Apache-2.0)</a>
  <span>&nbsp;&bull;&nbsp;</span>
  <a href="CITATION.cff">引用</a>
  <span>&nbsp;&bull;&nbsp;</span>
  <a href="mailto:erie@seu.edu.cn">联系</a>
</p>
