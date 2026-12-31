# binary64 比较与活动度分支

[实现](../../../tests/lean/test_machine_flags.lean)在 `results/solver-verification/repair/symmetric/verified` 中导入 `test_boundaries`，使用 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_machine_flags.olean ../tests/lean/test_machine_flags.lean`。五条定理的依赖见 `machine_flags.log`。

`flags` 按 [UCOMISD 和 VUCOMISD 的比较结果表](https://www.felixcloutier.com/x86/ucomisd)定义正常完成后的 ZF、PF 和 CF。`above` 采用 [SETA](https://www.felixcloutier.com/x86/setcc) 的双零测试，`belowOrEqual` 是它的互补分支。`flag_cases` 分别处理小于、等于、大于和无序。无序时两个条件的值分别为假和真，后者不能读作普通实数的小于等于。

`reverse_order` 分解 NaN、带符号零、无穷和有限值。对有限同号数使用指数和尾数比较的反向性质，证明交换输入会反转有序结果且保持无序。`threshold` 把以上结论连接到 Lean `Float.lt`。`threshold_words` 量化任意两份 UInt64 输入，解释采用 Lean `Float.ofBits` 的解包规则。`branch_scores` 对接 Aeneas 的泛型 `next_bump`，先取舍入后的增长值，再用标志决定是否重标度，最后一次缩放仍执行单独舍入。

`lanes/compare.log` 记录实际编译程序和诊断程序的局部反汇编。这里使用手写的指令正常完成语义。证明没有解码可执行程序、验证编译器、替代 MXCSR 设置或覆盖未屏蔽异常中断。实际硬件 ADD、MUL 和所有 NaN 载荷的端到端等价性仍未完成。
