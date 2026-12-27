# 自包含测试数据

[导入和读取程序](../../../tests/benchmark/test_dataset_json.py) 负责将原件和独立修复版整理为 dataset/logicsat-dataset.json。消费者只读这个文件。文件内没有 SHA-256 索引、外部源码文件名或必须再查询的内容仓库。

## 内联记录

original 包含 1842 条原件，repairs 包含 149 条修复记录。两组按清单顺序排列。原件 id 使用 LS-0001 至 LS-1842。修复版在对应编号后拼接 -R，original_id 只负责配对。修复记录自身已包含全部输入。testbench 保留原有定向仿真所需的标签。name 取英文功能名，同名设计按原顺序附加 Variant 序号。真实 Verilog 模块名及端口不随之改写。

单份输入直接保存在 source，双端比较在 gold 和 gate 中分别保存两端完整代码。每条记录的 formats 给出局部字段的格式。argv 里 @gold、@gate、@source 以及 @gold_support_1 等均指向当前记录内的字段。共同依赖在引用它的每条记录里都有正文。头文件按原来的 -I 名称和位置关联。reference_cnf、reference_drup 和 reference_lrat 是参考输入正文，SAT 主问题已有的 CNF 不在同一记录内重复。mapping 自带其所需的输入。旧修复目录里未被当前任务引用的过期副本不作为新任务，按模块拆出的中间副本由检查程序按需生成。

## 读取与测试

`unpack` 以记录内的正文恢复输入字节。临时文件名由程序根据实际字节和允许的格式计算，既不使用设计名当路径，也不从备份查找内容。该函数递归恢复附加映射，返回驱动需要的参数与字节集合。原件与修复版使用不同目录。

`inputs` 先把默认参数统一为显式的 original，再调用按组缓存的 `_temporary`。这样省略参数和显式传参共用一个目录。首次使用时从 JSON 生成私有临时目录，仅在其中写出当前工具需要的文件及参数表。生成过程核对编号唯一及数量。修复测试用 original_id 查找原件做差分核验。`_temporary` 保持临时目录到进程结束，正常退出自动回收。调用 `--run original PROGRAM ...` 或 `--run repairs PROGRAM ...` 会设置子进程 LOGICSAT_INPUT_DIR，父进程等待子进程完成再释放目录，并透传退出状态。运行测试只需要 JSON 和项目程序。

## 一次性导入及可重复核验

无参数执行是维护用的重新导入操作。它需要 results/private/logic-inputs 中的原件备份及 results/rattle/repairs/dataset 中的编辑副本。`load_rows` 按行读取历史清单。`family_name` 根据检查功能、顶层、端口宽度及生成任务信息区分组合设计。`title` 保留常用电路缩写，`case_name` 统一单源、事件、存储器和组合检查名称。

`pack` 内的 embed 只读取合法内容地址并逐项核对摘要，arguments 根据命令中的分隔符区分两端并保留依赖顺序。按原始字节解码 UTF-8，换行不做转换。`verify` 检查所有 ID 和 name 的唯一性、修复关联、主命令、配套输入、参考证明与额外映射。通过重建参数及全部 2079 个原件的字节确认可还原性。`main` 比对可编辑 RTL、完成再解析与跨版本非命名字段检查后才原子替换 JSON。
