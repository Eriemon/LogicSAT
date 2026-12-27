# 四列六行单图

[绘图程序](../../../tests/benchmark/plot_comparison.py) 在安装有原始 URW Nimbus Roman 和 Pillow 的项目环境中运行。命令为 `python3 -B tests/benchmark/plot_comparison.py`。从 results/rattle/comparison 或其 measurements 读取 inline.jsonl 和 Rust、Rattle 各三组运行结果，按 ID 对齐 dataset/logicsat-dataset.json。保留一张 LogicSAT-4x6.png。

`main` 要求公开 8 项和原件 506 对全部到齐，每项检查二进制身份、任务、宏与输入选项、预热后样本数量和中位数。另按原件、修复组核对全部 ID 和顺序。dataset-results.csv 给出 1991 项分组验收，four-tools.csv 列出 514 次尝试和缺失原因，four-tools.json 提供分母及汇总。

`representatives` 从四款工具都有有效结果的案例中，按操作分组，在各组内取 Rust 用时除以 Rattle 用时最大的一个。使用未舍入的中位数，同分按 ID 排序。16 类含乘加、移位、仲裁、译码、乘法、除法、加法、减法、选择求和、常数乘法、ALU、比较器、多路选择、控制、位路由和布尔逻辑。仅英文功能名进入图中。完整明细中保留规范 ID 和 selected 标志。

`summarize` 对四方共同通过的全部案例计算几何平均加速比、算术平均、中位数和最长案例。表头胜出数表示同时快于 EQY 和 Yosys SAT。分母是共同通过项，不限于展示的 16 项。`draw_page` 的第一行汇总公开证明和故障总用时以及数据集证明和反例的平均用时，第二至第五行显示代表设计，最后一行汇总全部共同通过项。aggregate 为每款工具单独计算。全量分组通过数仍写入 four-tools.json 的 coverage 字段。图中直接从三行表头开始，最后一排坐标轴下方不再绘制脚注。

font 缓存常规和粗体字形。number 只负责显示舍入。label 检查文字边界，line 处理刻度和轴线，bars 用统一的对数刻度绘制。为容纳耗时低于 1 毫秒的设计，将轴起点扩至 0.1 毫秒。三行表头、纯白底、浅灰参考工具柱和实黑 LogicSAT 柱保持原版式。以三倍采样绘制后生成 5400 × 5240 图像。
