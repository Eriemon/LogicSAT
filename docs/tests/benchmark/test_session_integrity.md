# 增量回放负例

## 事件来源负例

在 `safety/verified` 用相同命令、输出目录 `forgeries` 执行。新增 `query_rewind`、`query_write`、`hidden_keep`，分别用查询标签伪造回跳、越界赋值后回跳、隐藏真实保留层。`late_search` 同步给物理证书增加回跳，检验两份记录完全对应时，超时后仍不能启动额外搜索。Python 和 Lean 都必须拒绝。原阳性对照及 12 个旧负例保留。

[脚本](../../../tests/benchmark/test_session_integrity.py)上轮在 `session/verified` 使用 `python3 -B ../tests/benchmark/test_session_integrity.py ../ordered/rust negative`，要求 `test_incremental.olean` 已生成。输入为同一根路径的 `.cert` 和 `.queries`，输出目录必须预先不存在。

`main` 先提交未改的阳性对照，再逐项构造翻转答案、非布尔结果、错误编号、假设不一致、保留层错误、超时改判、模型污染、删除非法引脚、删除超时、误报根冲突、截断以及尾部追加伪造会话。`check` 对每个变体同步生成分数侧的 `KEEP` 和 `ANSWER` 行，保证两个日志即使同时被改也要检查请求的逻辑含义。它直接调用 Python 回放器和 Lean 的 `Incremental.verifySessions`，先验证原始输入通过，再要求 Python 拒绝、Lean 返回失败且包含预期报错。工具链错误和其他意外错误不能代替预期拒绝。临时文件只存在于测试自己的隔离目录，原始记录保持不变。
