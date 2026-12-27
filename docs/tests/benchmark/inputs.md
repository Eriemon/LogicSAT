# Rust 驱动与 JSON 输入

[inputs.rs](../../../tests/benchmark/inputs.rs) 为批量及手动两个入口提供相同的 directory 函数。首次进入时，驱动启动项目的 [Python 读取器](test_dataset_json.md)，把当前程序和原始参数分开传给它，不经过 shell 拼接。默认读取 original，显式设置 LOGICSAT_GROUP=repairs 时读取修复版。

子进程通过 LOGICSAT_INPUT_DIR 获得由父进程持有的临时目录。directory 对它执行 canonicalize，避免重复启动。父程序透传子进程的返回值，信号退出按错误处理。文件写入和 JSON 解码发生在测量任务之前。该环境变量仅用于已经展开数据的本项目测试进程。实际求解器接收文件及允许的选项，不读取验收标签。
