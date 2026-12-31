# binary64 两种舍入表述的对应

[Lean 源码](../../../tests/lean/test_binary64.lean)在 Lean 4.38.0-rc2 的 `Float.Model` 上工作，导入 `test_incremental` 以复用先前的整数最近偶数模型。命令为 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_binary64.olean ../tests/lean/test_binary64.lean`，在 `results/solver-verification/repair/safety/verified` 执行，日志为 `binary64.log`。

`exactBits` 从没有被舍弃位的尾数开始。`shift_succ` 和 `shift_exact` 证明任意多次右移后，主尾数等于整数商，保护位与黏滞位的逻辑或精确表示余数非零。`rounding` 在移位数为零和正数时分别证明 Lean 的扩展尾数舍入等于 `nearestEven`，覆盖精确一半、非零低位和奇偶进位。

`grid` 和 `grid_eq` 把目标指数化为 $\max(\lfloor\log_2 m\rfloor+e-52,-1074)$，零尾数使用 Lean 的 `Nat.log2` 定义。`scaled` 用整数商余完成第一次舍入，再按新尾数处理可能的进位。`shifted`、`scaled_exact` 和 `encode_exact` 将其接到 Lean 的二进制指数调整。`coefficient` 统一两数的指数，`fromInteger` 和 `normalized` 处理有符号相加与精确相消。

`plus`、`times` 按 NaN、无穷、带符号零和有限数分别定义。`add_spec` 与 `mul_spec` 证明解包后公式，`float_add`、`float_mul` 和 `all_inputs` 给出任意两个 UInt64 输入经过 Lean `Float.ofBits` 后的输出位等式。特殊值使用该版本 Lean 的规范化和打包规则，不承诺保持所有 NaN 的符号或载荷。这里的整数计算仍复用 Lean 的解包与打包。定理没有假设或证明 LLVM、处理器浮点状态和 Lean 逻辑模型相同。实际程序的独立样本检查见[活动度实验](../benchmark/test_activity.md)。
