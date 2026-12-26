# 十进制前十二次回文出现的最早时刻

[English](README.md) · **简体中文** · [专题索引](../../topics.zh-CN.md)

[研究导航](../../README.zh-CN.md) · [全部附录](../README.zh-CN.md#成果索引) · [复算前先还原证明包](../README.zh-CN.md#还原可运行的副本)

从任意十进制正整数出发，反复进行反转相加。每出现一个回文项就计一次，随后继续迭代。表中每一列都在所有正整数起点上独立求最小值。

| 第几次出现回文 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 从第 1 步起 | 1 | 2 | 3 | 4 | 6 | 8 | 10 | 11 | 12 | 16 | 18 | 53 |
| 计入第 0 步 | 0 | 1 | 2 | 3 | 5 | 7 | 9 | 10 | 11 | 15 | 17 | 52 |

第一行中，除第六列外，各列的最小值都可由起点 10000 达到。第六列可用 1000150。它们第一次相加的结果 10001 和 1510151 分别给出了第二行的相应例子。即使将初始位数固定为 **任意指定的不小于 31 的位数**，两行的最小值也都不变。证明见 [指定位数的构造](../appendix-lift/README.zh-CN.md)。

任意连续 52 个输出中至多出现 11 次回文。再多一步，次数就可能达到 12。精确的 Lean 陈述为 [PeakRecords.lean](PeakRecords.lean) 中的 `FourPhase.Prefix.Peaks.earliest`、 `prescribed`、 `every_segment` 和 `record_53`。所有达到纪录的输入见 [分类表](../appendix-middle/README.zh-CN.md)，第十二次回文的完整证明见 [最后一列](../appendix-exact/README.zh-CN.md)。

## 为什么下界对所有输入都成立

使用双进位 [前缀模型](../appendix-density/README.zh-CN.md)。每个叶节点现在都有十二个整数价格 `P_j`。将 `53 − P_j` 解释为实现 `j` 次额外出现的回文所需的步骤的下界。设定 `P_0 = 53`。当从 `q` 到 `z` 的转移具有前缀匹配位 `M` 时，每个坐标 `1 ≤ j ≤ 12` 必须满足

```math
P_{j-M}(z)\le P_j(q)+1.
```

一个假阳性标记安全地减少了所需回文出现次数。因此，可以对步骤数量进行归纳，即使实际上没有出现回文，也将 `j` 替换为 `j−M`。对于部分目的地前缀，取每个坐标在其所有完整扩展中的最大价格。将不等式累加，直到达到所需的计数。从 53 中减去根价格，恰好得到上述第一行。包含性情形也允许通过虚拟转换计入初始项。具体的见证在 [PeakTimes.lean](PeakTimes.lean) 中被评估。

`prices.txt` 树中包含 2,550,402 个深度至多为 18 的叶子，且具有 5,100,804 个进位转换。C++ 程序负责构建和合并该树。Python 检查前缀分区、整个块的整数转换以及输出的 Lean 数据。 [PeakBytes.lean](PeakBytes.lean) 验证 Lean 中使用的打包比较操作。内核分别对 18 种不同的首项和进行检查。

## 从本目录复算

~~~sh
python3 -I -B verify_prices.py --saved
python3 -I -B verify_prices.py --parallel
python3 -I -B verify_peaks.py --saved
python3 -I -B build_table.py stage --jobs 4
python3 -I -B verify_peaks.py --work stage --use-table
~~~

第二条命令添加原生再生功能。第三条命令检查已保存的项。最后两条命令使用新的阶段目录重建表格和定理。较大证明可能需要数小时。 [价格报告](prices.json) 和 [证明报告](formal_audit.json) 覆盖不同的检查内容。
