# Rust 监视桶和 RUP 文字编号

[证明源码](../../../tests/lean/test_watch_bucket.lean)导入[赋值和文字操作的证明](test_rup_force.md)。本次将 [Rust SAT 的 bucket](../../../rust/src/sat.rs#L72) 加入 Charon 的实际入口列表，与 [RUP 的 key 和 force](../../../rust/src/rup.rs) 一起生成同一个 `Logicsat` 模块。原有 `test_rup_force` 必须针对扩展后的模块重新编译，以免两个检查引用不同定义。

## 需要闭合的条件

设 $m$ 是文字的无符号绝对值，$p$ 是负号位，$n$ 是变量数。`polarity` 给出 $p$，`address` 给出 $2m+p$。搜索器先把 $m$ 转为 `usize` 再乘 2 加标志，检查器在 `u32` 内左移再按位或。单看形式相同不能排除截断。例如 $m=2^{31}$ 时，32 位左移会丢失最高位。因此要求 $m\le n\le 2^{31}-1$。这比当前 DIMACS 输入端的变量上限宽，内部其他调用仍须自行建立范围条件。

| 定理 | 实现关联 |
| --- | --- |
| `size_room` | 证明建模的目标字长能容纳 32 位无符号整数 |
| `bucket_correct` | 使用 Aeneas 的乘法和加法规范，检查乘法、加法各自的溢出条件和搜索器计算的地址 |
| `packed` | 用除以 2 的商和余数证明偶数与 1 取或等于加 1 |
| `key_address` | 检查 32 位左移在界内不发生丢位，并用 `packed` 把最低位取或还原为相加 |
| `same_slot` | 对同一个实际 Rust 文字，搜索桶与检查器编号相同。除以 2 恢复变量号，模 2 恢复极性，编号小于 $2n+2$ |
| `flip_slot` | `opposite` 翻转低位后保留变量编号并交换极性 |
| `force_in_range` | 对长度 $2n+2$ 的表同时推出当前槽和反文字槽的边界，再应用 `force_correct`。仍要求轨迹能再容纳一项 |

这些定理检查索引计算和一次强制赋值。数组长度的实际分配、监视表关联、回跳后原因有效性和完整搜索循环不由这七条定理推出。

## 重现与负例

按[前置证明的工具配置](test_rup_force.md)运行，使用新目录 `indices`，先以绝对路径设置 `OUT` 和 `PROOFS`，并在 Charon 提取参数中增加 `--start-from crate::sat::bucket`，保留原三个入口及标准库调用。使用 Miri 目标标准库和原 Cargo 锁文件。提取阶段限制 8 GiB 虚拟地址空间。Lean 4.38.0-rc2 检查使用两个线程，32 GiB 虚拟地址空间上限。下列命令沿用前置说明的 `OUT`、`PROOFS`、`LEAN_PATH` 设置。

```sh
cd "$OUT"
export LEAN_PATH="$OUT:$LEAN_PATH"
lean -j2 -DwarningAsError=true -o Logicsat.olean Logicsat.lean
lean -j2 -DwarningAsError=true --root="$PROOFS" -o test_rup_force.olean "$PROOFS/test_rup_force.lean"
lean -j2 -DwarningAsError=true --root="$PROOFS" -o test_watch_bucket.olean "$PROOFS/test_watch_bucket.lean"
```

本次生成的 `indices/Logicsat.lean` 摘要为 `b3795049ff31635a20184c9cdd92f13e19d06d41668009bdbe09137cf932e4fd`，包含四个生产函数和四个辅助函数的定义。前置的四条及新增七条定理通过，未使用占位证明。原件的证明结果在 `results/solver-verification/repair/rust-proof/indices/strict.log` 与 `bucket.log`。

只在独立副本把 `bucket` 的 `l < 0` 反转成 `l > 0`。原证明在错误实现上超出心跳上限。超时本身不能证明实现有错，因此另写了独立见证 `bad-index/witness.lean`。`flipped_positive` 用变异后的实际抽取模块证明输入 $+1$ 的桶编号等于 3，而 RUP 编号等于 2。`bad-index/witness.log` 中该定理检查通过。未改生产源码。
