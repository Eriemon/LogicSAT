# 词法字节扫描的连续性

[实现](../../../tests/lean/test_token_stream.lean)导入 `test_lexer`，目标为 `lexer/proof` 中的候选提取物 `85005eed`。使用 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_token_stream.olean ../tests/lean/test_token_stream.lean`。七条定理及其公理依赖见 `token_stream.log`。

`step` 组合提取的 `protected_len`、`atom_byte`、`digit_tail`、`atom_end` 与 `operator_len`。`startsProtected` 识别引号和转义名称起点。`Extends` 表示含撇号时追加数字后缀，否则保持首段长度。`Boundary` 分开刻画受保护记号、普通词和运算符。`Correct` 同时约束成功与拒绝，只有非 ASCII 起始字节或受保护记号出错才可拒绝。`extent` 与 `protected_size` 给出位置关系，`step_correct` 证明非空输入上的每次成功至少消费一个字节且不越界。

`bytes` 和 `bytes_val` 在保持内容不变的情况下构造有长度索引的列表。`suffix` 和 `suffix_val` 取尚未消费的部分。`splitBytes` 每步减少一次预算，`Scans` 定义完整分段或拒绝关系。`stream_exact` 证明以字节长度为预算足以处理整个输入，失败必须源自某一步的有效拒绝条件。`lossless` 证明所有成功片段均非空，顺序拼接后还原原字节表。

这段组合代码是 Lean 字节模型。它保留空白片段，不实现 Rust 的去空白步骤、跨记号数字拼接、UTF-8 字符串切片及后续语法分析。前端整体语义尚未由此推出。
