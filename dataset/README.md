# LogicSAT 单文件数据集

本目录的运行输入只有 `logicsat-dataset.json`。复制这一份文件即可使用全部私有测试输入。原始代码、依赖、头文件、CNF 与证明正文直接存放在各自记录内。无需另找源码目录、摘要表或清单。JSON 为本地私有材料，不进入版本库。

## 记录与编号

- `original` 含 1842 条原件。其中 697 条有标签，另 1145 条是没有独立参考的候选源码。
- `repairs` 含 149 条独立修复版，对应的原件仍在 original 中。修复版不能计作新的独立原题。
- 原件编号按迁移时的清单顺序为 LS-0001 至 LS-1842。修复版在对应原件编号后加 -R，并以 original_id 关联。name 是英文功能名称，同一功能的不同实现用 Variant 序号区分。原有模块名保留在 top 及代码正文中，避免改动 RTL 接口。
- 单文件设计直接读取 source。两端对照直接读取 gold 和 gate。语言或文件格式见 formats。依赖和头文件在同一对象内，例如 gold_support_1、header_1。argv 中的 @gold 等指向当前对象同名字段，不是磁盘路径。support 的顺序与原设计一致。
- reference_cnf、reference_drup 和 reference_lrat 保存独立证明输入。SAT 主问题的 CNF 在 source 内。mapping 含需另做回读验收的内嵌任务。expect 为 null 表示无标签。testbench 仅用于关联既有修复版仿真用例。

## 测试

在仓库根运行。Python 3.10 及以上通过标准库把 JSON 输入还原到进程私有的临时目录，测试退出后自动回收。Rust 驱动仍独立执行原有状态、证书、回读与反相检查。先按项目流程构建测试程序，LOGICSAT_BIN 指定要对照的可执行文件。

```sh
export LOGICSAT_BIN=rattle/logicsat
runner=results/rattle/json-build/release/logicsat-benchmark
"$runner" --jobs 8
"$runner" --comb --jobs 8
"$runner" --sources --jobs 8
LOGICSAT_GROUP=repairs "$runner" --sources --jobs 8
```

带标签任务包括 509 项等价检查（506 组组合及 3 个时序反例）、35 项归纳、4 项边界证明、147 项 BLIF、1 项 IP 边界和 1 项 SAT。无标签原件的未通过项会使驱动返回非零。验证修复版请单独使用 repairs。旧版导入资料保留在私有备份中，不是测试依赖。格式及转换流程见 [单文件数据说明](../docs/tests/benchmark/test_dataset_json.md)。
