# 进制前缀候选的字节语法证明

[Lean 文件](../../../tests/lean/test_radix.lean)检查单独归档的 Rust 候选，不计入当前生产源码的定理数。候选未通过性能门禁。正式实现仍然使用字符串分割。

## 进制前缀

`needs_digits` 保持字符串入口，调用 `base_prefix(token.as_bytes())`。只有末字节是大小写 `d/h/b/o` 之一且长度至少为二，才读取其前一个字节。如果那里是 `s/S`，先检查还有空间再退一位。该位置必须是单引号，更前面的字节只能是十进制数字或下划线。无位宽的 `'b` 和 `'sh` 仍可拼接，缺引号、二次引号、已有数值和非 ASCII 位宽都不被识别为待拼接前缀。

这种检查与原来的首个单引号分割等价。合法后缀长度只有一或二，且位宽中不可能出现其他引号。普通标识符可在末字节处返回。跨行及宏替换处的拼接规则沿用现有入口。`tests/lean/test_radix.lean` 的 `digit_scan` 和 `prefix_exact` 针对直接提取的生产字节函数证明扫描边界和识别条件，未假设所有输入都合法。

## 证明入口与复现

`prefixGrammar` 指定输入长度下界、末字节所属的八个 ASCII 基数字符、可选符号位的位置、单引号位置和前方的数字或下划线。`digit_scan` 使用 `scan_first` 对每次有效读、首次无效字节和结束位置归纳，覆盖空前缀。`prefix_exact` 分别检查有符号和无符号后缀、上界、短串、缺引号及成功分支。两条定理只证明候选的字节识别函数。当前生产版字符串库与候选之间的等价性尚未由 Aeneas 建立。

在 `results/solver-verification/repair/heap/verified` 使用该候选的 `Logicsat.lean`、`test_translation.olean` 和原隔离工具链，运行 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_radix.olean ../tests/lean/test_radix.lean`。`radix.log` 给出依赖。`heap/frontend-allocation.patch` 保留两个性能试验的源码差异。不可将候选模块替换到生产证明目录。
