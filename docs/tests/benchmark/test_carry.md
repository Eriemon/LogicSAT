# 两次加法的溢出与交换测试

[驱动](../../../tests/benchmark/test_carry.py)在 server_6 的 `results/solver-verification/repair/safety` 执行。`python3 -B tests/benchmark/test_carry.py carry-check target/release/logicsat logicsat.verdict ../diagram/logicsat.verdict ../closure/logicsat.verdict ../carry/logicsat.verdict ../incrementer/logicsat.verdict`。输出路径必须为新目录。传入的六个程序分别是默认 Rust、默认 Rattle 及四个 Rattle 比较版本。

`module` 生成显式逐位加法器参考、两种加数次序和故意把第一次进位计入第二次进位的错误电路。参考以低位全 1 且输入进位为真计算外层溢出。`exhaust` 在 1 至 6 位分别用 Icarus 编译四种描述，并逐向量对照独立的整数运算。每种描述 10,920 组输入，正例不得存在差异，错误电路必须有差异。

`run` 还将同一组描述扩展到 8、11、16、23、32 位，用 `equiv -verify` 检查返回码和终止状态。普通 `equiv` 允许反例以 0 返回，因此测试明确使用 `-verify`。六程序、十一种宽度、三个比较共 198 次。`results.json` 保存命令对应的完整输出和错误信息。此处逐向量模拟的范围为 1 至 6 位，不能据此声称已穷举所有宽度。
