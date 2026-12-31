# 从提取的 token_end 到连续字节分段

[证明](../../../tests/lean/test_token_source.lean)在 `scans/verified` 和 `front/verified` 复用同目录中重新生成的 `Logicsat.lean`、`test_lexer` 和 `test_token_stream`。命令为 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_token_source.olean ../tests/lean/test_token_source.lean`。前者八条定理记录于 `token_source.log`，后者为 `test_token_source.log`。

`success` 从已经成立的 Aeneas 规格取出实际成功方程。`extension` 规定受保护前缀含撇号才读取数字后缀。`find_quote` 对剩余字节数归纳，给出扫描首个撇号的精确结果。`second_loop` 检查 Charon 为另一分支生成的循环与前一循环定义相等。`nonempty` 验证新 Rust `token_end` 的非空入口和已有的 `TokenStream.step` 相等，覆盖起始非 ASCII、受保护记号、普通词和运算符。`source_correct` 将以前的边界语义带到生产候选，`empty` 单独覆盖空字节串。

`consume` 用实际提取的字节函数逐次处理剩余输入，`stream_eq` 对预算归纳，`source_stream` 由此推出以源长度为预算时，成功结果的每片都非空且顺序拼接得到原字节串。`consume` 仍是 Lean 组合，保留空白片段。Rust `lex_into` 的 UTF-8 切片、空白过滤、跨记号拼接、预处理、语法解析和展开还没有建立完整的源码精化。
