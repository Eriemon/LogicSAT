# LogicSAT

LogicSAT is an open-source project to build an RTL equivalence checker in
Rust and [Rattle](https://github.com/anthropics/rattle). Both implementations
will check whether two designs can produce different outputs under the same
inputs, reset sequence and assumptions.

**Project status** · The repository contains the feature plan and workspace
instructions. Neither implementation is available to build or run yet.

| Planned workflow | What the checker should report |
| --- | --- |
| [Yosys SAT](https://yosyshq.readthedocs.io/projects/yosys/en/latest/cmd/index_formal.html#sat-solve-a-sat-problem-in-the-circuit) | A satisfying assignment, an unsatisfiable query, or an inconclusive result. For sequential checks, distinguish the explored time bound from an induction proof. |
| [EQY](https://yosyshq.readthedocs.io/projects/eqy/en/latest/) | The correspondence between reference and candidate signals, the result for each partition, and a replayable trace for a design mismatch. |

## 中文概览

LogicSAT 计划提供 Rust 和 Rattle 两个版本，用于检查 RTL 改写前后的逻辑等价性。
例如，将计数器的使能逻辑改写成多路选择器后，两个设计在相同复位和输入下，
是否会在某个时钟周期输出不同的计数值？

当前仓库处于规划阶段。两个版本将使用同一组设计、约束和判定标准。
如果只检查了有限个周期，报告会明确给出检查深度。

- [功能规划与验收条件](docs/roadmap.md) 覆盖 SAT 查询、时序证明、EQY 分区和反例复现。
- [本地与远端工作目录](docs/workspaces.md) 说明如何对齐提交，隔离配置、私有 RTL 和运行结果。

## License

[Apache License 2.0](LICENSE)
