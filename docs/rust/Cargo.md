# rust/Cargo.toml 与 rust/Cargo.lock

源码分支 `release/v1.2.0` 的包版本为 `1.2.0`，采用 Apache-2.0。命令行 `--version` 由 Cargo 在编译时写入。锁文件的根包版本和清单一致，第三方依赖保持原有版本和校验值。

`logicsat` 是 Rust 2021 二进制工程。关闭自动二进制发现，唯一产品入口为 `src/main.rs`。`publish = false` 避免误发包。直接依赖包括用于 [EQY 规则](src/rules.md) 的 `regex`、[fst-reader 0.17.1](https://docs.rs/fst-reader/0.17.1/fst_reader/) 和 [wavefst 0.4.0](https://docs.rs/wavefst/0.4.0/wavefst/)。读取器和写入器均锁定精确版本，写入器关闭默认功能，只启用 `writer`、`lz4`。波形压缩由 Rust 实现，未启用 C 压缩后端。RTL 解析、布尔建模、SAT 搜索和证书复核由本包完成，运行时不调用外部工具。

服务器生成的锁文件固定 `regex 1.13.2`、`aho-corasick 1.1.5`、`memchr 2.8.4`、`regex-automata 0.4.19` 和 `regex-syntax 0.8.12`。使用 `--locked --offline` 时要求本工程的 Cargo 缓存中已有对应版本，缺项或锁文件不一致时停止。`serde_json` 现与[基准驱动](../tests/benchmark/Cargo.md)共用精确版本 1.0.151。产品本次仅新增该库、`itoa 1.0.18` 和 `zmij 1.0.23`，使用原产品已锁定的 `serde_core` 等共享包。服务器分别核对原 Cargo 缓存和基准本地源中包的校验记录，离线生成项目内的目录源，最终运行用 `results/defined/registry.toml` 指向同一份已核对的缓存。没有安装全局软件，用户在其他环境构建时仍可使用普通 Cargo 源与本仓库锁文件。

测试目标 `rtl_contract` 在 `tests/rust/test_equivalence.rs` 中定义，通过 Cargo 注入的可执行文件路径逐次启动测试。单独构建产品无需测试目录、Rattle 或数据集。

本项目仅在指定服务器构建。工具链、目标文件、缓存和验证记录保留在远端。开发机只用于文件编辑和 SSH 管理，不运行项目或 WSL。

## 发布构建的跨模块优化

默认 release 配置使用 ThinLTO，将单个 crate 的代码生成单元数量设为 1。目标是减少通用解析和展开的小函数跨单元调用与重复实现，降低进程首次执行触及的代码量。代价为重新链接时间增加。开发配置、CPU 目标、依赖、锁文件和证明选项不变。该配置应用于所有 release 构建，不读取测试输入或运行历史。
