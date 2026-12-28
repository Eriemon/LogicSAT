# Rust 驱动与 JSON 输入

[inputs.rs](../../../tests/benchmark/inputs.rs) 为批量及手动两个入口提供相同的 directory 函数。首次进入时，驱动启动项目的 [Python 读取器](test_dataset_json.md)，把当前程序和原始参数分开传给它，不经过 shell 拼接。默认读取 original，显式设置 LOGICSAT_GROUP=repairs 时读取修复版。

子进程通过 LOGICSAT_INPUT_DIR 获得由父进程持有的临时目录。directory 对它执行 canonicalize，避免重复启动。父程序透传子进程的返回值，信号退出按错误处理。文件写入和 JSON 解码发生在测量任务之前。该环境变量仅用于已经展开数据的本项目测试进程。实际求解器接收文件及允许的选项，不读取验收标签。

## 修复版读取

`repair_inputs` 每次读取当前项目的 dataset/logicsat-dataset.json，使用已有的 serde_json 从完整字节串解析。先核对 149 个修复记录的 original_id 均为字符串且互异，再核对原件总数为 1842。按原顺序保留被引用的原件，检查保留数量与引用集合大小一致。完整修复记录和与之相关的原件仍包含源码、依赖与命令字段。序列化结果只经内存管道传输。Python 仍逐项按原件编号查找对应源码，建立摘要、执行数量与重复检查，生成原有的私有临时文件。

`directory` 对已提供 LOGICSAT_INPUT_DIR 的进程直接解析路径。未提供路径且 LOGICSAT_GROUP 为 repairs 时，先启动 Python 并建立标准输入管道，使其初始化与 Rust 文件读取、解析重叠。写完后关闭管道，等 Python 退出。读取、解析或传输失败也会关闭管道并等待子进程，不会降级为其他数据集。普通原件仍直接交给 Python。两个驱动共用此入口，原命令行和返回码的透传规则不变。数据准备耗时计入整批墙钟，不能归到 Rattle 求解阶段。
