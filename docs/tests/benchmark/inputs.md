# Rust 驱动与 JSON 输入

[inputs.rs](../../../tests/benchmark/inputs.rs) 为批量及手动两个入口提供相同的 directory 函数。首次进入时，驱动启动项目的 [Python 读取器](test_dataset_json.md)，把当前程序和原始参数分开传给它，不经过 shell 拼接。默认读取 original，显式设置 LOGICSAT_GROUP=repairs 时读取修复版。

子进程通过 LOGICSAT_INPUT_DIR 获得由父进程持有的临时目录。directory 对它执行 canonicalize，避免重复启动。父程序透传子进程的返回值，信号退出按错误处理。文件写入和 JSON 解码发生在测量任务之前。该环境变量仅用于已经展开数据的本项目测试进程。实际求解器接收文件及允许的选项，不读取验收标签。

## 修复版读取

`repair_inputs` 以 UTF-8 读完整份 dataset/logicsat-dataset.json，由 serde_json 校验并解析。先从 149 条修复记录借用 original_id 建表，要求都是字符串且互不重复。再遍历 1842 条原件，只保存对应原件源码的借用。重复命中、引用缺失、原件没有源码都会在发送任何记录前失败。未复制所有原件对象，也不会按预期结果筛选。

按 JSON 中的修复顺序将一条完整修复记录与其引用的原件源码编码为二元 JSON 数组。每行一对，源码里的换行均已转义。复用一个字节缓冲区，不等所有记录编码完毕再一次性写出。传递的修复记录仍包含完整依赖。Python 在收到第一行后即可校验记录、计算摘要和写临时文件，原件仅用到 source 字段。

`directory` 在已有 LOGICSAT_INPUT_DIR 时直接规范化路径。没有此环境变量时启动标准库适配器，使用 -B 和 -S 禁止写字节码并省去 site 初始化，不改变被测程序环境。修复组用内部参数 --repair-pairs，把管道所有权交给 repair_inputs，返回后关闭管道。即使读取或发送失败也会等待子进程并向上报告错误。普通原件仍通过 --run 直接由 Python 读取。两组均每次从当前 JSON 重建，准备、运行和清理都计入整批墙钟。
