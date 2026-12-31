# 增量求解的堆状态和查询回放

## 本轮补充

`verifySessions` 在分派前核对事件来源。`Q` 仅允许会话与请求元数据，`CERT` 仅允许物理求解事件。独立的监视、保留和返回记录按原协议核查。已到截止时间时，保留层计算若未要求回跳，则不得出现额外搜索事件。正式日志为 `safety/verified/incremental.log`，负例结果为 `safety/verified/forgeries.log`。后续[回退闭包证明](test_rollback.md)直接复用本文件的 `Stable`。

[Lean 文件](../../../tests/lean/test_incremental.lean)使用生产提取物 `6927a9a7`。本轮正式检查目录为 `results/solver-verification/repair/safety/verified`。先配置已有 Lean 4.38.0-rc2 与 Aeneas 隔离库，按 [test_analysis](test_analysis.md) 的顺序编译依赖，然后运行

```sh
lean -j2 -DwarningAsError=true --root=../tests/lean -o test_incremental.olean ../tests/lean/test_incremental.lean
```

## 生产写入的安全前提

`CompleteSlots` 同时要求生产轨迹中每个索引有效且不重复、消费位置不越界、值与原因和层号表的长度匹配、每个赋值与证书符号一致、非零物理槽一定能在生产轨迹中找到。`Stable` 进一步保留 `representsSearch` 的全部关系并绑定当前决策层。空轨迹但物理槽仍有旧值的反例不满足该条件。

`empty_stable` 处理空轨迹初态，要求物理表已经按容量清理，尚未从所有分配、重启和初始化代码导出这个初态。`free_room` 由未使用索引和不重复轨迹推出追加所需的 usize 空间。`complete_write` 通过分离新下标与旧下标，证明实际写值和证书更新保持双向覆盖。`unique_row` 通过连续偏移的唯一性将两条同编号表示对应到同一物理行。

`unitAt` 只查看实际数据库和赋值，要求原因行包含要写入的文字，其他文字全假且非零。`unit_checked` 从这个物理条件、堆对应关系和空槽推出 `checkPush`。`force_preserves` 应用实际提取的 `sat.Search.record`，得到新的 `Stable`。这里没有假设证书检查已经成功。仍须证明生产二元和长监视路径的所有调用点都会给出上述物理单位条件。

`depth_fits` 从已检查历史推出决策层不超过轨迹长度。`choose` 对应增加层号再调用 `record` 的组合，`decision_preserves` 证明空队列下的合法决策保留映射且恰有一项待传播。`rollback_ready` 从 `CompleteSlots` 给出回退循环对层号和值数组的索引条件并得到实际 `rollback` 的精确结果。尚未把随后的轨迹截断、全部监视链和增量查询的重用证明为同一个闭合不变量。

## 增量结果与穷举

`modelOf` 对固定变量数和掩码生成带符号模型，`matchesFormula` 逐行判断，`denseWord` 按实际稠密编号翻译带符号文字。`validAnswer` 拒绝非布尔答案，要求 SAT 模型属于可行表且包含假设，拒绝时不得存在相容模型，根冲突还必须使整个模型表为空。`answer_sound` 对任意给定表证明这些结论。表覆盖全部模型由本次八输入测试中的 256 次枚举提供，尚未证明任意规模的模型枚举完备性。

`keptPrefix` 遇到首个不匹配、越层或蕴含赋值建立新层时停止。`numeric` 检查整数格式，`sessionSuffix` 根据事件协议跳过两次初始化失败和一次压力运行，展开增量后缀中的连续决策。`verifySessions` 按时间顺序消费 `.queries`，与 `.cert` 的增量后缀及 `.scores` 的返回记录和保留层逐条对应。它重建稠密映射、模型、决策前缀和回跳，核查首次非法输入、预定超时、假设矛盾的实际反极性值和每条答案。求解器关闭后不能重新开始普通搜索。最后要求请求计数、阶段及两份对照流都已结束。两份 `#eval` 与 [生产证书回放](test_cdcl_chain.md) 一起使用。诊断输入受到固定夹具的范围约束，生产求解器不读取测试编号。

## RTL 条件编译

`Block` 表示有序令牌、串接和嵌套分支。`flatten` 生成栈事件，`meaning` 独立选取分支。`interpret` 读取进入、替代、离开及输出事件，使用实际提取的 `rtl.select_arm`。`select_result` 确定分支结果，`balanced` 对任意平衡片段证明可把其语义前接到任意可执行后缀，并恢复进入时的栈。`preprocessor` 得到空栈顶层结果。未处理源字符串到事件流的转换、动态宏表更新、完整类型展开或外部语言标准。
