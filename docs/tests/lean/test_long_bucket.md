# 非空监视桶和原地迁移

[Lean 证明](../../../tests/lean/test_long_bucket.lean)导入 `test_binary_session`。在 server_6 的 `results/solver-verification/repair/symmetric/verified` 对照 `6927a9a7` 提取物，运行 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_long_bucket.olean ../tests/lean/test_long_bucket.lean`。十五条定理及公理依赖在 `long_bucket.log`。

## 阻塞文字命中的连续扫描

`Held` 要求半开区间在实际数组内，并且每个未读项的阻塞文字等于赋值槽读数。它允许跨度非零，不从信号名、输入编号或历史答案导出条件。`Moves` 记录循环的两种返回。`held_step` 验证真实循环体只推进游标或在末端停止。`held_suffix` 将原有范围条件传给缩短的未读区间，`scan_closed` 对任意长的 `LongScan` 轨迹归纳，得到状态不变、起点单调和终点不变。`long_ready` 由此推出原有 `LongReady`，没有把该条件当作新假设。`held_drain` 用未读位置数作递减量，证明真实监视函数完整扫描并返回无冲突和同一状态。

`Logged` 另外要求这些阻塞文字的变量出现在当前轨迹中。`held_grows` 通过旧轨迹赋值不被覆盖和监视表相等，证明其在二元传播后仍成立。`queue_held` 从可达状态、非空队列、原有二元布局和当前事件对应桶的 `Logged` 推出真实队列循环体的一步进展。此处没有要求其他独立初始化的堆都满足长桶安全。仅凭 `Held` 不保证阻塞文字非零或在相应数据库行中，因而不能把命中当作已证明的子句满足性。

## 原地移除和目标追加

`push_outside` 区分有空位的就地写入和扩容后复制，证明其他有效位置没有被覆盖。`SpanInv` 记录跨度、容量内的活动范围和逐槽性质。`relocate_tail` 对迁移的最后一槽和中间槽分别证明，原尾槽补到当前位置后未读区间仍满足给定性质，游标不能额外跳过一位。`Appended` 描述目标逻辑长度、原前缀和新末项。`push_content` 证明原地写和扩容复制两种情形都精确保留旧前缀。`relocate_both` 把两侧结论用于同一次提取的 `relocate` 调用。

前提包括源和目标不同、源活动区与目标容量区分离、游标有效、目标满足 `CanPush`，以及原尾段的逐项性质。没有从生产初始化推导所有跨度分离与未来容量，也未覆盖任意非命中项的换位、强制赋值及后续学习和重启形成的全局不变量。

## 替换目的桶安全

`bucket_magnitude` 把机器无符号绝对值接到有符号文字的自然数绝对值。`bucket_unique` 利用极性和绝对值的唯一编码证明桶号相同意味着文字相同。`distinct_target` 使用已触发的真实赋值和非假替代文字推出目标与源不同，无需先假设迁移地址不同。`slot_from_heap` 使用可达轨迹、当前槽资料、赋值和监视表长度以及实际行条件推出原来的 `SlotSafe`。游标空间由轨迹长度不超过变量槽数且监视跨度数至少为后者两倍推出。仍需证明当前行有效以及非源桶具备可用写入空间。`Held` 本身允许零阻塞文字，不能断言该项来自有效数据库行；`Logged` 要求变量出现在真实赋值轨迹中。
