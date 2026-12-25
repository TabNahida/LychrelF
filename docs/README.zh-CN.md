# LychrelF 研究导航

[English](README.md) · **简体中文**

[寻找利克瑞尔数](../README.zh-CN.md) · **Tab Ye** · 初步研究成果

有限步搜索可以找到回文。要证明一个数是利克瑞尔数，需要排除未来**每一步**出现回文的可能。第一次阅读可以从[三进制证明](ternary-lychrel.zh-CN.md)开始。它从一个具体的数字串出发，用整数运算证明每 20 步便进入同一族中更长的数字串。[对应的 Lean 证明](../formal/CodedLychrel.lean)还判定了哪些轨道会相遇。

## 按问题查找

| 想了解的问题 | 从这里开始 | 进一步核验 |
|---|---|---|
| 哪些进制已有实例？ | [222 个进制与前人工作](bases.zh-CN.md) | [209 个 Lean 定理](catalogue-lean.md)和[另 13 项构造](bases.zh-CN.md#四步返回构造) |
| 起点本身是回文时怎么算？ | [两种定义与四进制的 255](positive-steps.zh-CN.md) | [Lean 等价关系](../formal/PositiveSteps.lean)与 [290 的未决问题](verified/appendix-290/README.md) |
| 怎样从一个例子得到无穷族？ | [4501 进制的 16 位实例](one-overflow-census.md#1-a-standalone-16-digit-example) | [9213 进制的 18 位实例](one-run-period-three.md#1-an-18-digit-example-and-an-elementary-proof)和 [200 个单段增长进制](ordinary-one-run-families.md) |
| 两个起点以后会相遇吗？ | [三进制](ternary-lychrel.zh-CN.md#3-任意编码与不同的正向轨道)与[六进制](base6-orbits.md)的轨道编码 | [相同位数下的计数](formal-suite.md#certified-counts-at-the-same-length)和 [197 进制](base197-one-run.md) |
| 哪些整数会进入指定轨道？ | [三进制反向搜索](ordinary-ancestry.md)和 [2 的幂进制](power-entrance.md) | [任意进制中七位目标的全部前驱](results.zh-CN.md#七位目标的全部前驱) |
| 一步相加何时得到回文？ | [镜像数位和与二进制特例](verified/appendix-hit/README.md) | [Lean 证明](verified/appendix-hit/PairRule.lean)和[二进制判据](verified/appendix-hit/PairBinary.lean) |
| 十进制回文能出现多频繁？ | [前十二次最早时间](verified/appendix-middle/README.md)和[第十二次的等号条件](verified/appendix-exact/README.md) | [频率上界](verified/appendix-seventh/README.md)、[位数增长与 196](verified/appendix-orbit/README.md)、[向更长数位推广](verified/appendix-lift/README.md) |
| 没找到解的搜索究竟排除了什么？ | [单段相同数字](verified/appendix-frontier/README.md)和[两段周期串](paired-periods.md) | [十进制增长约束](verified/appendix-strict/README.md)与[进位时序](temporal-center.md) |
| 读取顺序怎样影响矩阵秩？ | [十进制纪录的算术张量几何](verified/appendix-paired/README.md) | [前驱张量](entrance-tensor.md)、[六位切分](six-cuts.md)和[带标记的游走](verified/appendix-atg/README.md) |

## 如何核验一项结论

1. 在[成果与证明](results.zh-CN.md)中找到命题和适用条件。
2. 按[验证指南](verified/README.zh-CN.md)区分双内核复查、精确计算和有限测试。该页也说明了怎样还原证明包、核对文件哈希。
3. 复现实验可从 [C++20 与 Python 指南](native-search.zh-CN.md)开始。[命令参考](commands.zh-CN.md)解释各类结果状态。
4. 引用时请指明[已归档的证明版本](submission-status.md)。[已有工作对比](release-evidence.md)介绍了本项目与六进制已知构造的关系。

## 研究记录

上述中文页面覆盖主要成果、证明入门、进制索引和复现流程，专题推导及历史记录保留英文原文。[研究笔记](research-notes.md)按主题整理推导与独立核查，[研究历程](research-history.md)和[实验日志](experiments.md)保留早期的搜索范围、失败案例和中间结果。

有些笔记只研究数位串一部分上的进位映射。要从中得到真正的利克瑞尔数，还需给出无前导零的起点，证明它在实际轨道的每个阶段都避开回文。[4073906 进制的构造](base4073906-shell-family.md)展示了这一步。
