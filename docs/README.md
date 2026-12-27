# LogicSAT documentation · 文档索引

[English](../README-EN.md) · [简体中文](../README.md) · [CLI](../rust/README.md)

| 主题 | 入口 |
| --- | --- |
| 从示例开始 | [RTL 测试用例](tests/complex_rtl/README.md) · [参考端](tests/complex_rtl/test_gold.md) · [候选端与注入故障](tests/complex_rtl/test_gate.md) |
| Rattle 实验版 | [构建与范围](../rattle/README.md) · [前端](rattle/src/rtl.md) · [布尔图](rattle/src/logic.md) · [SAT](rattle/src/sat.md) · [实测](rattle/comparison.md) |
| 使用范围 | [证明条件与路线图](roadmap.md) · [Yosys SAT 与 EQY 对照](compatibility.md) · [数据集格式](../dataset/README.md) |
| 入口与前端 | [命令行](rust/src/main.md) · [RTL](rust/src/rtl.md) · [展开](rust/src/elab.md) · [RTLIL](rust/src/rtlil.md) · [脚本](rust/src/script.md) |
| 等价性 | [查询](rust/src/equiv.md) · [最短反例](rust/src/counterexample.md) · [归纳](rust/src/induction.md) · [状态转移](rust/src/transition.md) · [EQY 规则](rust/src/rules.md) |
| 求解与复核 | [逻辑图](rust/src/logic.md) · [增量 SAT](rust/src/sat.md) · [RUP](rust/src/rup.md) · [证书](rust/src/proof.md) |
| 测试与性能 | [CLI 回归](tests/rust/test_equivalence.md) · [增量求解](tests/rust/test_incremental.md) · [时序采样](tests/rust/test_simulation.md) · [阶段计时](rust/src/profile.md) |
| 维护 | [Cargo](rust/Cargo.md) · [工作目录](workspaces.md) · [发布流程](release/README.md) · [双语发布模板](release/template.md) · [v1.1.0](release/v1.1.0.md) · [v1.0.0](release/v1.0.0.md) |

[实现文档](rust/src/)与 [Rust 源码](../rust/src/)按文件名对应。测试驱动的[清单模式](tests/benchmark/test_manifest.md)和[手动模式](tests/benchmark/test_manual.md)用于已配置的基准工作区。
