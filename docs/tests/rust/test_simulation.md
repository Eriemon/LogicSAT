# 采样顺序

`tests/rust/test_simulation.rs` 在 `netlist` 测试子模块内直接执行 `Wave::block`。`pin_and_state_history_survive_a_block_boundary` 的四个寄存器分别延迟原始输入、延迟反相输入和交换两个初值相反的状态。连续 64 个有区别的输入字分两块送入，每块 32 拍。逐拍核对输出、状态以及当前输入与延迟输入的异或，边界处不能重置内部历史。每个字包含 64 路并行样本。旧读写次序会在第 1 拍读入新输入而失败，见 前测记录。

## 分区与线程数独立

`cone_partitions_preserve_independent_queries_with_one_or_many_workers` 构造 80 个独立的正文字目标。每三个中的首个受负单位子句约束，其他目标保持自由。分别使用 1、4、20 个分区，在 1、3 或 8 个工作线程下比较实际已证集合与预期集合。单分区、分区多于线程以及可并行初始化的情形都不能多收或遗漏目标。
