# 增量保留层数与 RUP 验证入口

[证明](../../../tests/lean/test_rup_validation.lean)使用 `rewind/verified` 中提取物 `9c608272` 与 `test_query_chain`，运行 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_rup_validation.olean ../tests/lean/test_rup_validation.lean`。八条定理的检查记录在 `rup_validation.log`。

`validate_suffix` 对原验证循环尚未访问的文字个数归纳，证明遇零文字或越界文字立即拒绝，未对赋值、观察表及数据库做写入。合法行直接对应位于行末的真实后续处理，保留它的全部返回行为，包括失败和不终止。`invalid` 将这个结论带入原 `step`，`rejected_prefix` 连接任意多个非法请求及其后的任意查询，证明前面拒绝的请求只在返回列表前增加同样数量的假值。

`checked` 把合法性检查写成列表谓词。`validation_exact` 证明该入口和提取的 `implies` 等价。`checkMany` 仅在检查通过时插入子句，`checked_queries` 证明其行为等于原来的逐行调用。`checked_restart` 从实际重启后的清洁状态开始，顺序加载所有基础行并进入查询。前提包含用于重置的空切片和机器字能容纳 $2n+2$。

`retained` 用 `keepSpec` 明确定义首个不符合条件的请求处应停止的层数。`retained_value` 逐步复用已证明的 `keep_level` 精确规格。`actual_level` 连接保留层数、实际回跳深度、短化证书轨迹和确实回跳时的消费游标。

这些结论仅对所标的可翻译重构和组合调用成立。没有从默认实现的迭代器、实际 `drive` 或可变数据库学习推出整条增量链的无条件正确性。RUP 的合法行仍须证明非空推理、完全传播和插入不变量。
