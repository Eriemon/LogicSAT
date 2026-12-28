# Rust 驱动与 JSON 输入

[inputs.rs](../../../tests/benchmark/inputs.rs) 为批量及手动两个入口提供相同的 directory 函数。首次进入时，驱动启动项目的 [Python 读取器](test_dataset_json.md)，把当前程序和原始参数分开传给它，不经过 shell 拼接。默认读取 original，显式设置 LOGICSAT_GROUP=repairs 时读取修复版。

子进程通过 LOGICSAT_INPUT_DIR 获得由父进程持有的临时目录。directory 对它执行 canonicalize，避免重复启动。父程序透传子进程的返回值，信号退出按错误处理。文件写入和 JSON 解码发生在测量任务之前。该环境变量仅用于已经展开数据的本项目测试进程。实际求解器接收文件及允许的选项，不读取验收标签。

## 源码组的管道

`directory` 对原件和修复组统一使用内部参数 `--inline-bytes`，其余组名直接报错。普通原件和手动测试仍生成所有文件，只有原件模式的 `--sources` 跳过仅供有标签任务使用的文件。Python 以 -B 和 -S 启动，其初始化和 Rust 读取完整 UTF-8 JSON 并行。已有 LOGICSAT_INPUT_DIR 时仍直接规范化路径。

`stream_inputs` 校验 1842 条原件。修复组先建 149 个互异 original_id 的索引，再从原件借用源码。引用缺失、重复匹配或非字符串在写出前报错。原件模式按原次序发送完整记录集。两组都不复用上次运行的材料。

`detach` 按 formats 键的序列化顺序移出正文，用 UTF-8 字节数替换原字段，再处理嵌套 mapping。每条以一个 JSON 数组和换行开头，数组包含修改后的记录及对应原件源码字节数，原件组后者为 null。随后依次紧接各文件正文、映射正文及可选的原件源码，不添加分隔符。发送端和接收端必须保持相同的键顺序。

写出端复用正文列表与 64 KiB 缓冲。末尾显式 flush 检查错误并释放管道，使 Python 可以在 Rust 释放 JSON 对象期间收到 EOF。父进程在解析或写入失败时仍等待适配器退出。准备、运行和临时目录回收都计入整批时间。
