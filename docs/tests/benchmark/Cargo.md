# tests/benchmark/Cargo.toml 与 Cargo.lock

基准工具与产品的版本同步为 `1.0.0`，采用 Apache-2.0。此包单独构建，锁文件复用主程序中已经锁定的 `memchr`、`serde`、`serde_core`、`serde_derive`、`syn` 和 `unicode-ident` 版本，便于在同一份离线依赖源下编译。运行大规模对照需要另行提供清单和获准使用的文件。产品的公开集成测试可以直接使用仓库内的 RTL 样例。

清单驱动是独立 Rust 二进制 `logicsat-benchmark`，入口为 `test_manifest.rs`。驱动通过 `serde_json` 读写标准 JSON，独立启动求解器。产品也使用相同版本的 `serde_json` 读取网表。锁文件在服务器按已有离线依赖源生成。

运行位置由 Cargo 的清单目录决定。驱动先定位同一工作区中的 `rust/target/release/logicsat`，再切换到 `dataset/` 使用相对参数。只有测试驱动读取预期标签。若要更换产品版本，须先重新构建产品，并将二进制与清单的摘要随本次结果一起保存。

## 手动入口

`tests/benchmark/Cargo.toml` 同时声明 `logicsat-benchmark` 与 `logicsat-run`。保留 `logicsat-benchmark` 作为 `default-run`，命令入口源码位于同级 `test_manual.rs`，使用已有锁文件和 `serde_json`。入口自身是运行工具，不作为 Cargo 的单元测试目标。两个二进制都在同一个输出目录，便于入口通过当前程序路径找到批量驱动。产品仍位于 `rust/target/release/logicsat`。

在已配置匹配本清单锁文件的服务器离线源后，可用 `cargo build --offline --locked --manifest-path tests/benchmark/Cargo.toml --release --bins --target-dir results/manual` 同步编译两个入口。清单驱动的 `Cargo.lock` 与求解器的锁定版本可以不同，不要用不匹配的产品离线目录替换它。当前远端已完成编译。[实现与参数](test_manual.md)记录了调用和退出语义。
