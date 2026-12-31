# 进位折叠的整数语义

[Lean 源码](../../../tests/lean/test_carry.lean)仅依赖 Std，在 `safety/verified` 运行 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_carry.olean ../tests/lean/test_carry.lean`。`carry.log` 记录五条定理。

`digit` 将布尔位解释为 0 或 1。`total` 和 `next` 分别是两个输入位与进位的异或及生成、传播逻辑。`local_sum` 证明和位加两倍进位等于输入之和。`increment` 证明加数为零的位只需一次 XOR 和一次 AND。`weight` 解码低位在前的字，`ripple` 顺序计算一列输入对。`ripple_value` 对任意宽度证明含末次进位的完整和。`bounded` 证明字值小于 $2^n$。

`second_carry` 证明先做等宽加法、截断、再加一位，低位结果等于合并加法。因为 $A+B+c\le 2^{n+1}-1$，两段不可能同时溢出。第二次溢出等于总进位与第一次进位的反相之合取。`Graph::less` 依赖第二次进位，直接使用总进位会错判。这里证明的是布尔电路公式，Rattle 的节点查找和缓存管理另经代码审查和 [RTL 测试](../benchmark/test_carry.md)。
