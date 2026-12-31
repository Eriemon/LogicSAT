# binary64 活动度排序键

[证明](../../../tests/lean/test_score_order.lean)对应 Rust 和 Rattle 通用 CDCL 的 `total_cmp` 排序规则。以 [Rust 核心库实现](https://doc.rust-lang.org/src/core/num/f64.rs.html) 为位运算参考。对所有 64 位字处理原始位型，保留带符号零与不同 NaN 载荷的区别。该排序和普通的浮点阈值判断有不同语义。

`key` 先用算术右移复制符号，再逻辑右移一位，最后异或原字。`sign` 和 `payload` 分别证明最高位保留、负数低 63 位逐位翻转。`rank` 把低位值 $p$ 映射为非负时的 $p$ 或负时的 $-1-p$。`signed_split` 将补码值分为符号贡献和低位。`key_rank` 与 `exact` 证明有符号比较与该整数序一致。`involution` 证明变换两次还原，`no_alias` 排除不同比特串得到相同等级。`order` 按分数降序、相同位型时按变量号升序比较。`order_exact` 给出精确的双条件，`transitive` 证明传递性。

在 `symmetric/verified` 运行 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_score_order.olean ../tests/lean/test_score_order.lean`。九条定理记录在 `score_order.log`。证明使用 Lean 位向量建模指令序列，没有把两个编译器实际发出的比较、排序、加法或乘法当作已验证的机器程序。硬件异常环境和指令解码仍待连接。
