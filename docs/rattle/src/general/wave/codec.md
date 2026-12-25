# rattle/src/general/wave/codec.rt

`take` 先检查长度再切分输入，`byte` 和 `wide` 分别读取单字节和大端 64 位整数。`var` 对七位一组的变长整数检查最后一组是否溢出，`put` 逆向编码。`string` 查找零终止符并验证名称编码。

`unpack` 按块类型选择原始字节、LZ4、FastLZ、zlib 或 gzip。单块展开上限 256 MiB。`lz` 区分两类 LZ 编码和 FastLZ 等级，`length` 读取扩展长度，`copy` 校验回溯距离并允许重叠复制。zlib 与 gzip 解析各自的首部后，调用同一 Rattle 工具链源码中的 `inflate::inflate`，核对实际输出长度、消耗位置、Adler 或 CRC 校验与尾部。解压库静态编入程序，运行时不调用外部解压工具。
