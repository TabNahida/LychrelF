# LychrelF 研究导航

[English](README.md) · **简体中文** · [专题索引](topics.zh-CN.md)

[寻找利克瑞尔数](../README.zh-CN.md) · **Tab Ye** · 初步研究成果

有限步搜索可以找到回文。要证明一个数是利克瑞尔数，需要排除未来**每一步**出现回文的可能。第一次阅读可以从[三进制证明](ternary-lychrel.zh-CN.md)开始。它从一个具体的数字串出发，用整数运算证明每 20 步便进入同一族中更长的数字串。[对应的 Lean 证明](../formal/CodedLychrel.lean)还判定了哪些轨道会相遇。

[衍生研究导读](related-research.zh-CN.md)从搜索过程中引出的七个问题讲起，包括如何计算互不相交的轨道数量，以及为什么换一种数位读取顺序就能改变回文判定矩阵的秩。

## 按问题查找

| 想了解的问题 | 从这里开始 | 进一步核验 |
|---|---|---|
| 哪些进制已有实例？ | [846 个进制，其中 147 个为奇数进制](bases.zh-CN.md) | [原目录 209 个](catalogue-lean.zh-CN.md)、[单段增长新增 62 个](return-minima.zh-CN.md)、[四步返回 13 个](bases.zh-CN.md#四步返回构造)、[成对增长新增 126 个](bases.zh-CN.md#五进制与其他成对增长构造)、[六步或八步新增的 8 个](short-cycles.zh-CN.md)、[四步普查新增的 121 个](four-survey.zh-CN.md)、[续表新增的 122 个](four-extension.zh-CN.md)、[百万表新增的 172 个](four-million.zh-CN.md)、[外段周期重复的 3 个](center-powers.zh-CN.md)、[八步轨道成对出现的 2 个奇数进制](eight-examples.zh-CN.md)、[5954 进制](deep-centers.zh-CN.md)、[17666 进制](center-branches.zh-CN.md)和[另六个八步回归进制](broad-centers.zh-CN.md) |
| 单个非常数块增长时，最短几步回归？ | [六步，最小为 197 进制](six-returns.zh-CN.md) | [具体三位块](triple-197.zh-CN.md)与[适用于所有进制的内部检验](triple-spectrum.zh-CN.md) |
| 首尾能反复同时重现吗？ | [适用于所有进制的判据](end-recurrence.zh-CN.md) | [七进制 3,161 位阈值](seven-matches.zh-CN.md)及 [42 步内的排除](seven-returns.zh-CN.md) |
| 如何证明五进制实例永不回文？ | [从具体数码出发的短证明](quinary.zh-CN.md) | [不相交轨道](quinary-orbits.zh-CN.md)与[回文起点](quinary-palindromes.zh-CN.md) |
| 最短多少步可以返回？ | [多段增长](word-returns.zh-CN.md)与[最短周期](word-exterior.zh-CN.md) | [双段增长](paired-short.zh-CN.md)、[四步返回密度](neutral-sieve.zh-CN.md)与[七进制障碍](seven-window.zh-CN.md) |
| 只看两端能推断什么？ | [前 47 步的阈值为 21145 对](decimal-depth.zh-CN.md)，[前 33 步为 435 对](decimal-ends.zh-CN.md) | [全九数](maximal-repdigits.zh-CN.md)、[中央进位](centre-split.zh-CN.md)与[典型等待时间](typical-delay.zh-CN.md) |
| 只读一遍需要多少内存？ | [有限步判定的内存下界](guarded-comparison.zh-CN.md) | [无限步判定的集合相交编码](lychrel-intersection.zh-CN.md) |
| 起点本身是回文时怎么算？ | [两种定义与四进制的 255](positive-steps.zh-CN.md) | [Lean 等价关系](../formal/PositiveSteps.lean)与 [290 的未决问题](verified/appendix-290/README.zh-CN.md) |
| 怎样从一个例子得到无穷族？ | [4501 进制的 16 位实例](one-overflow-census.zh-CN.md#1-一个独立的-16-位数字示例) | [9213 进制的 18 位实例](one-run-period-three.zh-CN.md#1-一个-18-位数字的例子及一个初等证明)和 [200 个单段增长进制](ordinary-one-run-families.zh-CN.md) |
| 两个起点以后会相遇吗？ | [三进制](ternary-lychrel.zh-CN.md#3-任意编码与不同的正向轨道)与[六进制](base6-orbits.zh-CN.md)的轨道编码 | [相同位数下的计数](formal-suite.zh-CN.md#同长度下的认证计数)和 [197 进制](base197-one-run.zh-CN.md) |
| 利克瑞尔数能否用有限状态机识别？ | [把集合相交编码成永不回文](lychrel-intersection.zh-CN.md) | [内核复验报告](../results/intersection_lean.json)和[返回编码的矩阵秩](return-codes.zh-CN.md) |
| 哪些整数会进入指定轨道？ | [三进制反向搜索](ordinary-ancestry.zh-CN.md)和 [2 的幂进制](power-entrance.zh-CN.md) | [任意进制中七位目标的全部前驱](results.zh-CN.md#七位目标的全部前驱) |
| 一步相加何时得到回文？ | [镜像数位和与二进制特例](verified/appendix-hit/README.zh-CN.md) | [Lean 证明](verified/appendix-hit/PairRule.lean)和[二进制判据](verified/appendix-hit/PairBinary.lean) |
| 十进制回文能出现多频繁？ | [前十二次最早时间](verified/appendix-middle/README.zh-CN.md)和[第十二次的等号条件](verified/appendix-exact/README.zh-CN.md) | [第十三次下界](decimal-window.zh-CN.md)、[回文频率](decimal-frequency.zh-CN.md)、[位数增长与 196](verified/appendix-orbit/README.zh-CN.md)、[向更长数位推广](verified/appendix-lift/README.zh-CN.md) |
| 首次回文会有多晚？ | [四到七对数位和](decimal-seven-pairs.zh-CN.md)、[固定位数](decimal-separated.zh-CN.md)与 [196 的补零门槛](decimal-padded.zh-CN.md) | [随机起点的概率界](decimal-samples.zh-CN.md) |
| 十进制中有多少起点能汇合？ | [三步](decimal-pell.zh-CN.md)、[九步](decimal-nine.zh-CN.md)与[任意长度的中段](decimal-nine-open.zh-CN.md)，以及[第 6,200 万步的衔接](decimal-bridge.zh-CN.md) | [汇入 196 轨道的根](decimal-middle-roots.zh-CN.md)、[斐波那契界](decimal-proportion.zh-CN.md)和[一致门槛](decimal-threshold.zh-CN.md) |
| 长时间不回文能否推出永远不回文？ | [196 的前两亿步](decimal-checkpoint.zh-CN.md)与[无限延伸判据](decimal-extension.zh-CN.md) | [53 步拼接的反例](decimal-seam53.zh-CN.md)与 [ATG、SAC 的证明范围](decimal-synthetic.zh-CN.md) |
| 没找到解的搜索究竟排除了什么？ | [单段相同数字](verified/appendix-frontier/README.zh-CN.md)和[两段周期串](paired-periods.zh-CN.md) | [十进制增长约束](verified/appendix-strict/README.zh-CN.md)与[进位时序](temporal-center.zh-CN.md) |
| 读取顺序怎样影响矩阵秩？ | [十进制纪录的算术张量几何](verified/appendix-paired/README.zh-CN.md) | [前驱张量](entrance-tensor.zh-CN.md)、[六位切分](six-cuts.zh-CN.md)和[带标记的游走](verified/appendix-atg/README.zh-CN.md) |

## 如何核验一项结论

1. 在[成果与证明](results.zh-CN.md)中找到命题和适用条件。
2. 按[验证指南](verified/README.zh-CN.md)区分双内核复查、精确计算和有限测试。该页也说明了怎样还原证明包、核对文件哈希。
3. 复现实验可从 [C++20 与 Python 指南](native-search.zh-CN.md)开始。[命令参考](commands.zh-CN.md)解释各类结果状态。
4. 引用时请指明[已归档的证明版本](submission-status.md)。[已有工作对比](release-evidence.zh-CN.md)介绍了本项目与六进制已知构造的关系。

## 研究记录

[中英文专题索引](topics.zh-CN.md)按主题列出推导、独立复核和证明附录，每一行均可切换中英文版本。

[研究笔记选编](research-notes.zh-CN.md)简述各项推导的结论与适用范围。[研究历程](research-history.zh-CN.md)保留了各阶段的研究背景、失败案例和中间结果。需要核对具体运行参数时，可查阅[英文实验日志](experiments.md)。

有些笔记只研究数位串一部分上的进位映射。要从中得到真正的利克瑞尔数，还需给出无前导零的起点，证明它在实际轨道的每个阶段都避开回文。[4073906 进制的构造](base4073906-shell-family.zh-CN.md)展示了这一步。
