# 基于真实字节扫描的 RTL 令牌边界

[Lean 文件](../../../tests/lean/test_lexer.lean)使用 `lexer/candidate.patch` 里的 `rust/src/rtl.rs`。有效提取目录为 `results/solver-verification/repair/lexer/proof`，生成摘要前缀为 `85005eed`。最初同时选取了未适配的回跳入口，该次生成物含未实现声明，已排除。有效提取只用本候选支持的入口。`test_rewind` 另在 `rewind` 候选验证。运行 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_lexer.olean ../tests/lean/test_lexer.lean`，记录见 `lexer.log`。

`basic` 描述英文字母、数字与下划线，`atom` 额外允许单引号和美元符，`digit` 则额外允许问号。`basic_exact` 检查提取的字节判断，`digits` 证明给定任一有效起点，`digit_tail` 停在首个不符合后缀规则的字节或输入末尾。

`quoted` 只查已消费前缀，`front` 表示界内、此前全部字节合法，而且布尔标记与单引号是否出现相等。`atom_step` 给出每次推进的状态和递减度量，`main_word` 由此证明主扫描，`token_boundary` 连接可选数字后缀。该证明允许空字节串。实际调用者选择分支时要求第一个字节为词字符。受保护的字符串、转义名称和运算符仍走原路径。没有证明字符串库、预处理或完整语法树解析。
