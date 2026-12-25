# LogicSAT

[English](README.md) · [正式发布](https://github.com/Eriemon/LogicSAT/releases) · [命令行手册](rust/README.md) · [功能范围](docs/compatibility.md)

LogicSAT 是独立的 Rust RTL 逻辑等价性验证和 SAT 求解工具，支持 Verilog、部分 SystemVerilog 和部分 RTLIL 结构。它可以证明两份设计等价、验证性质，也可以在给定时间窗内找到最早的输出差异。运行时无需安装 Yosys 或 EQY。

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

## 用 FIFO 验证正反例

下例适用于 PowerShell。将下载的 EXE 放在可访问的位置，把 `$v` 设为实际路径，然后在仓库根目录使用两个样例文件。

```powershell
$v = ".\logicsat-windows-x86_64.exe"
& $v --version
& $v induct fifo4 tests/complex_rtl/test_gold.sv -- tests/complex_rtl/test_gate.sv -reset rst 1 -verify
& $v equiv fifo4 tests/complex_rtl/test_gold.sv -- tests/complex_rtl/test_gate.sv -DINJECT_FAULT=1 -reset rst 1 -seq 10 -dump_vcd fifo.vcd -verify
$LASTEXITCODE
```

第一份正确设计返回 `s INDUCTIVE`。第二次在候选侧开启故障，预期退出码为 1，首差如下。

```text
s COUNTEREXAMPLE
c first_diff frame=6 signals=full,level
```

第 0 帧执行复位，第 1 至 4 帧写满队列。第 5 帧同时读写，故障设计丢弃了替换写入。第 6 帧两边分别剩下 4 个和 3 个数据。详见[八个示例](docs/tests/complex_rtl/README.md)。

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

[Apache License 2.0](LICENSE)
