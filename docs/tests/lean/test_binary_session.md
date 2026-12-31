# 从真实二元监视表到学习证书状态

[实现](../../../tests/lean/test_binary_session.lean)使用 Rust 默认实现提取物 `6927a9a7` 的 `sat.Search.propagate_binary` 和 `propagate_queue_loop.body`。在 server_6 的 `results/solver-verification/repair/symmetric/verified` 中运行 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_binary_session.olean ../tests/lean/test_binary_session.lean`。导入 `test_closure`，十八条定理及其公理依赖见 `binary_session.log`。

## 从监视行恢复实际写入

`Reasons` 描述半开区间内每个监视项和物理数据库行的对应。触发文字为 $l$ 时，数据库该行必须正好由其反文字和另一非零文字构成，两种次序均可。`reason_unit` 从活动赋值和行对应推出后继文字具备单位原因。`forced_step` 从空槽、已验证的原因和轨迹追加等式推出生产 `record` 可成功且与实际写入结果一致，不要求调用者事先给出成功结果。

`visit_closed` 对生成代码的扫描关系归纳。满足分支保持原轨迹。强制分支由前缀增长性质保留触发赋值，再向可达轨迹追加一项。`occupied_abs` 用证书镜像和轨迹反查排除错位赋值。`binary_conflict` 把实际冲突映射到数据库的同一编号，证明行长为二且每个文字都被当前状态置假。`propagate_closed` 将这些结论用于生成函数的正常结束和提前冲突两种返回。

## 尚未自动建立的前提

`dispatch` 用非空队首及容量界证明正负桶编号有效。`span_safe` 用轨迹无重项和数组等长证明二元传播需要的空间条件。`Stored` 仍要求桶区间在分配范围内、槽的变量索引合法、实际行与反文字对应。`unchanged_watches` 对已访问前缀归纳，证明二元传播不改变长桶表。`Followup` 只量化当前队首、递增一次的游标、真实桶地址和本次实际返回无冲突的后继。它还包括输出仍可达、长桶与数据库不变、触发文字仍活动的结论。`ready_of_storage` 用这些推导出的事实和这条局部义务建立 `Ready`。最初草案对所有独立初始化的堆都要求长桶合法，可能因为无关堆没有分配监视表而无法应用，已去掉这项多余要求。`advance_reachable` 对接实际非空队列循环体，结论是原 `Step`。没有从初始化、扩容和任意迁移推出全部 `Stored` 或 `LongReady`，也未把长子句分支的 `Step` 当作完整证书闭包。

## 整轮二元传播

`empty_scan` 证明空窗口不能移动到别的窗口，`empty_ready` 给出空跨度的长桶安全性。`only_binary` 在每个长桶均已分配、长度为零且起点有界时，不要求调用方提供 `Followup`。`EmptyLong` 和 `Live` 把该物理条件、二元存储布局和存在可达轨迹合在一起。`preserve_tables` 对扫描过程归纳证明表、数据库和槽长度保持。`skip_empty` 直接展开生产长桶检查，证明返回无冲突且状态不变。

`Effect` 和 `queue_iteration` 区分继续与提前冲突。`binary_queue` 直接验证生成的 `sat.Search.propagate_queue`，以变量槽数减已消费数量为递减量。即使一次处理追加多个单位文字，该量仍严格减少。返回状态继续满足 `Live`，旧轨迹是新轨迹的前缀且旧值不变。无冲突时游标等于轨迹长度，有冲突时编号指向当前两个文字均为假的数据库行。证明不要求调用方预先给出每一步的执行结果。此结论没有证明每一条逻辑蕴含都被发现，亦未从生产初始化构造全部初始布局条件。
