# 内联数据的字节边界

`test_byte_boundaries` 用 BytesIO 连续提供两条记录，覆盖多字节字符、回车换行、零长文件、嵌套映射以及修复版所引用的原件。逐字段比较原始字节，再验证下一条元数据没有被正文读取吞掉。

`test_invalid_sizes_and_short_reads` 逐项输入负数、布尔值、字符串及超出实际正文的字节数，并单独截断关联原件。每一项必须触发 ValueError。用 python3 -B tests/benchmark/test_streamed_inputs.py 运行，不需要访问私有数据集。
