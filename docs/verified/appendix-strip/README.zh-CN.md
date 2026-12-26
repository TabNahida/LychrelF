# 对 10001 模式的空间证明

[English](README.md) · **简体中文** · [专题索引](../../topics.zh-CN.md)

[研究导航](../../README.zh-CN.md) · [全部附录](../README.zh-CN.md#成果索引) · [复算前先还原证明包](../README.zh-CN.md#还原可运行的副本)

[时间证书](../appendix-exact/README.zh-CN.md) 将达到第十二项十进制纪录的等号条件约化为一个回文数 `P` 和随后 52 步的相加时序。将此条件记为 `Winner P`。该时序精确指定哪些步数会增加位数，并要求在指定时刻出现回文。空间检验无须排除其他时刻也出现回文的可能。

[StripFinal.lean](StripFinal.lean) 证明了 `FourPhase.Strip.spatial`，即对所有正整数 `P`， `Winner P` 与 `Placed P` 的无条件等价性。后者意味着 `P` 是一个回文数，由一个或多个 `10001` 的副本构成，且在相邻副本之间以 **19 或至少 21 个零** 分隔。 [StripWords.lean](StripWords.lean) 通过递归方式定义了其布局，包括最后一个块之后的无限零填充。独立定理 `Strip.equality` 仍将有效的时序证书作为前提假设。 [ExactRecords.lean](../appendix-exact/ExactRecords.lean) 在 `FourPhase.Prefix.Exacts.classification` 中消除了该假设。

## 必要性

初始的四个回文迫使 `P` 的所有数位均为 0 或 1。从低位开始读取填充后的数据流。由于 `P` 是一个回文数，输入对的各位之和是这些比特的两倍。 [列机](../appendix-middle/README.zh-CN.md) 在每一步的 52 个步骤中存储两个进位和一个延迟的高位数位。在真正的外边界处，它以模式 A 开始。再增加两个边界 B 和 Z 即足以涵盖所有被接受的路径。它们的确切编码见 [StripProgram.lean](StripProgram.lean)。规则在消耗字符串后会检查一个额外的比特。

| 从 | 消耗的数位 | 下一个比特 | 为了 |
|---|---|---:|---|
| A 或 B | `10001` 然后 19 个零 | 1 | B |
| A 或 B | `10001` 然后 21 个零 | 1 | A |
| A 或 B | `10001` 然后 21 个零 | 0 | Z |
| Z | 一个零 | 1 | A |
| Z | 一个零 | 0 | Z |

[intervals.cpp](intervals.cpp) 为这三个边界生成前缀划分。允许在未知高位端存在任意输入进位。将每个量值用区间进行界定，若模 10 的约简跨越边界，则使用整个数位范围，并在必要回文时对输出进行交集运算。空区间证明不可能性。强制切割要求每个边界组件均被固定。未决的前缀会分裂为两种可能的延续。 [StripProbe.lean](StripProbe.lean) 对所有完整路径（包括宽度无界的路径）证明了正确性。独立的 Python 检查使用显式的数位集合。

| 模式 | 最大深度 | 叶子 | 不可能 | 强制的 |
|---|---:|---:|---:|---:|
| A | 50 | 503 | 491 | 12 |
| B | 50 | 503 | 491 | 12 |
| Z | 26 | 93 | 83 | 10 |

这三个划分覆盖了它们所规定的初始位的所有延续路径。因此，每一条可能的路径都必须遵守这些规则。

## 充分性

分离 A 和 B 后，存在八个有向转移。 [StripPaths.lean](StripPaths.lean) 验证每条路径的具体路径。它们可以沿一个放置位置连接，继续在最后一个块之后添加零。相反，对一个最终变为零的流进行反复的正长度切割，会产生有限数量的块。该论证的两个方向均使用精确的机器，与区间近似无关。

## 从本目录复算

~~~sh
python3 -I -B verify_intervals.py --saved
python3 -I -B verify_intervals.py
python3 -I -B verify_strip.py --saved
python3 -I -B verify_strip.py
~~~

参见 [strips.json](strips.json) 中的区间测试。较早的 [穷尽进位集计算](../appendix-equality/README.zh-CN.md) 是同一分类的独立推导。
