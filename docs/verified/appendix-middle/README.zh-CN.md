# 哪些起点达到前十二项十进制纪录

[English](README.md) · **简体中文** · [专题索引](../../topics.zh-CN.md)

[研究导航](../../README.zh-CN.md) · [全部附录](../README.zh-CN.md#成果索引) · [复算前先还原证明包](../README.zh-CN.md#还原可运行的副本)

从正整数 `n` 出发，反复加上它的十进制反转数，出现回文时继续迭代。只检查正步数的一列取 $P=n+\mathrm{rev}_{10}(n)$，计入第 0 步的一列取 $P=n$。 **每一行** 都要求 $P$ 是回文数，并以不补零的标准十进制表示检验。下表给出指定次数的回文恰在最早时刻出现的充要条件。最早时刻的证明见 [PeakRecords.lean](../appendix-peaks/PeakRecords.lean)。

写 `(d,k)` 如果所有非零数位都是 `d` 且任意两个非零数位之间的位置距离至少为 `k`。位置距离指的是索引之差。例如 `10001` 的距离为 4，其中三个零位于两个 1 之间。一个非零数位满足所有间距要求。

| 出现回文 | 正时间 | 包含时间 | P 的附加条件 |
|---|---:|---:|---|
| 1 | 1 | 0 | 无 |
| 2 | 2 | 1 | 每一位数字至多为 4 |
| 3 | 3 | 2 | 每一位数字至多为 2 |
| 4 | 4 | 3 | 每一位最多为 1 |
| 5 | 6 | 5 | `(5,2)` 或 `(1,2)` |
| 6 | 8 | 7 | `151` 的副本，其中至少有一个零位于连续副本之间 |
| 7 | 10 | 9 | `(4,4)` 或 `(2,3)` 或 `(1,3)` |
| 8 | 11 | 10 | `(2,4)` 或 `(1,3)` |
| 9 | 12 | 11 | `(1,4)` |
| 10 | 16 | 15 | `(1,4)` 且不存在距离为 5 的两个 1 |
| 11 | 18 | 17 | `(1,4)` 且不存在距离为 5 的两个 1 |
| 12 | 53 | 52 | `10001` 的副本，其中连续副本之间有 19 个或至少 21 个零 |

用复制表示的一行仅允许一个副本，且禁止其他任何数字。回文条件适用于 **整体的** 字符串。例如，连续的空隙也必须构成一个回文。每行对其自身的记录进行分类。无需在各自的时间节点前达到先前记录的要求。

## 证明图

* [MidRun.lean](MidRun.lean) 处理连续出现回文。从一个回文数开始， `r` 进一步出现的连续出现回文数恰好当每个数位乘以 `2^r` 小于 10 时发生。
* [MidRecords.lean](MidRecords.lean) 处理第五个到第八个回文。 [MidSummary.lean](MidSummary.lean) 与 [九到十一的证明](../appendix-early/README.zh-CN.md) 相结合处理这些内容。 `FourPhase.Middle.first_eleven` 和 `all_positive` 覆盖两种约定下前十一行的全部内容。
* [ExactRecords.lean](../appendix-exact/ExactRecords.lean) 通过 [一个独立的空间分类](../appendix-strip/README.zh-CN.md) 证明最终行。

## 五到八行的有限机器

前三个相反数位的和产生具有两个可能输出边的 6,498 状态。 [bounds.cpp](bounds.cpp) 通过最大化当前匹配位加上前一个视界在目标处的值，计算视界 1 到 10 的上界。 [MidCheck.lean](MidCheck.lean) 检验递推关系。 [MidTime.lean](MidTime.lean) 仅在剩余上界无法提供缺失回文时才剪枝路径。每条记录都需要一个回文的 `P` 以及 [MidBasics.lean](MidBasics.lean) 中的一个调度 `v5,v6,v7,v8`。

现在从一端读取 `P` 的数位，用零进行填充。在每一步，边界以 64 进制存储 `c+2h+4y`。比特 `c,h` 是低入端进位和高出端进位。数位 `y` 是当增长移动该流一位时之前的高输出。在每一列， [MidMachine.lean](MidMachine.lean) 尝试两种高入端进位，检查所需事件，并将成对的和传播通过所有步骤。路径从外边界开始，最终到达零边界。低进位正向传播是唯一的，高进位则从零尾向后传播。 [MidRead.lean](MidRead.lean) 和 [MidWrite.lean](MidWrite.lean) 证明了两个蕴含关系。

[charts.cpp](charts.cpp) 给出八个有限图。按照 [charts.json](charts.json) 的顺序，可达状态的数量为 `4,4,8,32,32,32,32,32`，能够完成的数目为 `3,3,5,5,6,6,5,6`。证书验证所有转移、死态无法变为活态、映射到较小的块语言以及允许路径的提升。由此得到的块条件被转换为 [MidSpacing.lean](MidSpacing.lean) 中的数位间距。

## 从本目录复算

~~~sh
python3 -I -B verify_bounds.py --saved
python3 -I -B verify_charts.py --saved
python3 -I -B verify_bounds.py
python3 -I -B verify_charts.py
python3 -I -B verify_middle.py --saved
python3 -I -B verify_middle.py
~~~

两个数据校验在不运行 `--saved` 的情况下也能重新生成原始结果。最后两条命令验证了本章中命名的 38 个结果。单独复算 [第十二项记录](../appendix-exact/README.zh-CN.md) 以验证最后一行。
