# 工作目录与发布边界

从仓库根目录执行 [Rust 构建和测试](../rust/README.md)。公开源码、自带的样例和测试构成独立的构建输入。

| 路径 | 用途 |
| --- | --- |
| `rust/Cargo.toml`、`rust/Cargo.lock`、`rust/src/` | 独立 Rust 产品，程序名为 `logicsat` |
| [rattle/](../rattle/README.md) | 独立 Rattle 实验版，源码、构建入口与 Rust 分离 |
| [tests/rattle/](tests/rattle/test_equivalence.md) | 原始 RTL 回放、同机基准和 [SAT 交叉复核](tests/rattle/test_sat.md) |
| `tests/rust/` | 单元测试与命令行集成测试，Cargo 的测试目标引用这些文件 |
| `tests/complex_rtl/` | 八组组合及时序样例，在候选端选择是否注入故障 |
| `tests/benchmark/` | 独立清单驱动和手动批量入口，需要另行准备数据 |
| `dataset/README.md` | 清单字段、目录结构、样本统计和验证方法 |
| `docs/rust/`、`docs/tests/` | 对应实现和测试的设计说明 |
| `docs/release/` | [发布流程](release/README.md)、双语说明模板和各版本说明 |

## 私有工作区

`dataset/logicsat-dataset.json` 包含本地私有源码及测试输入。只公开格式文档和测试工具。基准标签由驱动读取，产品只接收设计、约束或证明文件。第三方资料应按其各自授权管理。

构建缓存、服务器绑定、验证记录、历史实验笔记和分发文件分别留在 `target/`、`.settings/`、`results/`、`docs/results/` 与 `dist/` 等忽略路径。工作区同步和 Git 提交独立管理。同步时按清单选取源文件、必要测试与缺失输入，不传整个工程、Git 元数据、缓存或历史归档。

项目维护时本地负责编辑和 Git 管理，构建及测试在指定的 Linux 服务器进行。发布使用独立构建目录，记录源码版本、工具链、测试结果和每个二进制的 SHA-256。仅把经过核对的可执行文件与校验清单上传到版本对应的 GitHub Release。
