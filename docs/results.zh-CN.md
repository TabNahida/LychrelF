# 研究成果与证明

[English](results.md) · **简体中文**

[项目首页](../README.zh-CN.md) · [研究导航](README.zh-CN.md) · [验证指南](verified/README.zh-CN.md)

[进制表](bases.zh-CN.md)标出了 Tab Ye 在 LychrelF 中找到的实例和已有工作的关系。这里按数学问题整理命题、适用条件、证明和复现方法。轨道计数、位数增长与矩阵秩的具体例子见[衍生研究导读](related-research.zh-CN.md)。

## 新增研究

| 问题 | 结论 | 证据 |
|---|---|---|
| 一个目标的全部前驱能否都没有前驱？ | 可以。当 $b=2^m$ 且 $m\ge2$ 时，**从 23 位起每个位数**都有这种目标。目标及全部祖先都是严格版利克瑞尔数。 | [精确计数](power-roots.zh-CN.md) · [Lean](../formal/RootCount.lean) · [九个进制的增长界](root-images.zh-CN.md) |
| 哪些进制有新起点？ | [单段增长搜索](return-minima.zh-CN.md)新增 62 个进制，其中 33 个为奇数进制。[完整目录](bases.zh-CN.md)现有 846 个进制，其中 147 个为奇数进制。 | 三个批次的复验分别覆盖 [7 个进制](../results/return_lean.json)、[54 个进制](../results/single_lean.json)和 [146866329 进制](../results/nine_lean.json)。 |
| 846 个进制如何组成？ | 原目录 209 个、单段新增 62 个、四步构造 13 个，另有 [126 个进制](bases.zh-CN.md#五进制与其他成对增长构造)、[六步或八步新增的 8 个](short-cycles.zh-CN.md)、[四步普查新增的 121 个](four-survey.zh-CN.md)、[续表新增的 122 个](four-extension.zh-CN.md)、[百万表新增的 172 个](four-million.zh-CN.md)、[外段周期重复的 3 个](center-powers.zh-CN.md)、[八步轨道成对出现的 2 个奇数进制](eight-examples.zh-CN.md)、[5954 进制](deep-centers.zh-CN.md)、[17666 进制](center-branches.zh-CN.md)和[另六个八步回归进制](broad-centers.zh-CN.md)。 | [127 个数位打包证明](packed-digits.zh-CN.md)与前面各组重合六个进制。[138 个进制的成对增长证明](../results/paired_lean.json)与前三组重合 13 个，再加[五进制](quinary.zh-CN.md)。[1,583,958 位的证明](#4073906-进制的长证明)补全了四步构造组。 |
| 哪些进制能在六步后回归？ | 允许任意多个数块增长时，[到 100001 进制为止恰有 16 个进制](six-returns.zh-CN.md)可行。在这个范围内，只有 197 进制能让单个非常数增长块六步回归。 | [17 条 Lean 见证](../formal/SixExamples.lean)、[有限分类](../results/six_returns.json)、[所有进制的内部检验](triple-spectrum.zh-CN.md)与[非常数实例](triple-197.zh-CN.md)。 |
| 七进制有哪些进展？ | 前 42 步里，[首尾各 3,161 位](seven-matches.zh-CN.md)能同时重现的步数恰为 2 或 3 的倍数。每种都能[重复任意指定的有限轮](end-recurrence.zh-CN.md)。 | [42 步内无增长串返回](seven-returns.zh-CN.md) · [Lean 正例](../formal/ReturnFrames.lean) · [41 步实例](../formal/SevenRecord.lean) |
| 可以直接数互不相交的轨道吗？ | 五进制 3,000 位至少 100,017,707,001,094 条，九进制 1,000 位至少 394,408,042,824 条。 | [五进制](quinary-orbits.zh-CN.md)分别列出形式化下界与更强的图计数。[九进制](nine-word.zh-CN.md)给出生成函数。 |
| 回文起点能永远不再出现回文吗？ | [五进制](quinary-palindromes.zh-CN.md)从 1,729 位起的每一种长度都可以。 | [四个 Lean 实例](../formal/QuinaryPalindromes.lean)与[计数增长不等式的核验](../results/quinary_palindrome_graph.json)。 |
| 是否能判定两条轨道将来相遇？ | 在 426、802、2313、134216195 进制的[返回编码族](return-codes.zh-CN.md)中，当且仅当消息相同且中央长度模增长量同余时相遇。 | [任意消息的证明与计数](../results/return_proofs.json)经双内核复验。 |
| 有限状态机能否识别利克瑞尔数？ | 3、5、6、9、11、13 及所有 2 的正整数次幂进制都不行。两种定义及其差集均[不是正则语言](lychrel-intersection.zh-CN.md)。 | [原证明](../results/intersection_lean.json)与[五进制证明](../results/quinary_sets_lean.json)核验了任意长度的编码，证明中用集合相交控制是否出现回文。 |
| 十进制的界能再收紧吗？ | 第十三次正时间回文至少要等到第 106 步。长期频率上极限至多为 $23/254$。 | [短区间证书](decimal-window.zh-CN.md)与[频率证明](decimal-frequency.zh-CN.md)有独立的 C++ 核验，后者的计数推导另由 Lean 核验。 |
| 196 的无回文区间有多长？ | 已排除前 **200,000,000 步**的回文，终点有 82,782,773 位。第 120,461,000 步的 104 对数位和另可保证随后 599 步无回文。 | [全程复算](decimal-checkpoint.zh-CN.md)、[104 对和](decimal-chain.zh-CN.md)、[反向剪枝](decimal-refine.zh-CN.md)和[有限判定与无限条件](decimal-horizon.zh-CN.md)。 |
| 任意改动中段还能保证多少步？ | 每个深度 $d\ge73$ 都有[一组十进制数位和](decimal-wave.zh-CN.md)能保证 $\lfloor57d/8\rfloor-48$ 步。400 位时有八组能保证到第 1,371 步，其中一组达到 1,378 步。 | [构造与实例](../results/decimal_wave.json) · [Lean 验证范围](../results/decimal_wave_lean.json) |
| 53 步返回可以无限延伸吗？ | 要求逐步匹配指定的 55,143 对外侧和时，从原相位出发最多走 **130 步**。只要求重复增位序列时，能否无限延伸仍未知。 | [逐相位上限](decimal-seam53.zh-CN.md)和[有界起点判据](decimal-extension.zh-CN.md)经 Lean 复验。[945 步排除](decimal-exclusion.zh-CN.md)另依赖有限计算。 |
| 十进制哪些步数能实现任意深的重合？ | 前 47 步的精确阈值是 [21145 对](decimal-depth.zh-CN.md)，仅有 8、11 或 12 的倍数能达到。 | [34 步重合 21144 对的 Lean 证明](../formal/DecimalRecord.lean)与[有限搜索](../results/decimal_depth.json)。 |
| 十进制重现前能经过回文吗？ | 前 47 步中，[28 对可排除回文](decimal-palindrome.zh-CN.md)。27 对时，可行位数为 [63 及所有至少 65 的整数](decimal-spacing.zh-CN.md)。 | [覆盖全部可行位数的存在性定理](../formal/DecimalTable.lean)和[标记搜索](../results/decimal_palindrome.json)。 |
| 若允许多段增长呢？ | 五进制最短返回周期为 22。十进制可排除不超过 33 的全部周期。 | [增长串返回](word-exterior.zh-CN.md)与 [435 对数位的阈值](decimal-ends.zh-CN.md)用到有限图计算。 |
| 十进制全九数呢？ | 从至少四位的全九数出发，若再出现回文，步数至少为初始位数的两倍加 10,000。 | [证明](maximal-repdigits.zh-CN.md)结合形式化下界与[两种有限复算](../results/nines.json)。 |

### 十进制等待时间和轨道汇合

根指没有正整数前驱的正整数。若一个起点到达 196 的后续某一项，调整时间下标后，两条轨道此后的回文判定完全一致。汇合前是否出现回文仍需单独检查。

| 问题 | 结论 | 证据 |
|---|---|---|
| 随机整数要等多久？ | 均匀选取 $D$ 位起点，在 $4\log_{10}D$ 步内遇到回文的概率趋于零。一百万位时，前 12 步的概率至多为 $2^{-15}$。 | [有限界和概率证明](decimal-samples.zh-CN.md) · [整数证书](../results/decimal_samples.json) · [Lean 验证范围](../formal/Sample.lean) |
| 最外七对和最多能让首次回文推迟到哪一步？ | 846,825,858 组中，107 组最早在第 46 步，十组最早在第 47 步，没有更晚的。从 61 位起，后十组在每个位数都能达到第 47 步。 | [完整分类](decimal-seven-pairs.zh-CN.md) · [指定位数](decimal-separated.zh-CN.md) |
| 中段两边各补多少个零？ | 在两段 `196` 之间放任意中段，要保证前 139 步都不出现回文，中段两边**各补 24 个零**就足够，且不能更少。 | [精确门槛](decimal-padded.zh-CN.md) · [见证](../results/decimal_padded_lower.json) |
| 有多少整数能复现两段 196 的轨道？ | 佩尔递推给出 $7436(10^{n+4}+1)$ 全部三步前像的个数。每个 $L\ge41$ 至少有 $10^{\lfloor121L/200\rfloor-8}$ 个 $L$ 位起点与对应双副本的所有回文时刻一致。 | [三步](decimal-pell.zh-CN.md) · [九步](decimal-nine.zh-CN.md) |
| 允许留出任意长度的中段，有多少起点可用？ | 对每个 $r\ge0$，至少有 $10^{20499994+r}$ 个 $33333340+r$ 位起点从第零步到第 100,733,743 步都不出现回文。 | [三步下界](decimal-pell-lift.zh-CN.md) · [九步改进](decimal-nine-open.zh-CN.md) |
| 多少个根能保证两亿步内不出现回文？ | 在 25,662,450 位上，至少 $2.6\times10^{15794460}$ 个根从第零步到第 200,000,000 步都不出现回文。同样位数和时间范围内的全部无回文起点中，有前驱的比例至多为 $10^{-3382904}$。 | [第 6,200 万步的衔接](decimal-bridge.zh-CN.md) · [后一亿步](decimal-checkpoint.zh-CN.md) · [根数估计](decimal-moment.zh-CN.md) |
| 中间几位能保证没有前驱？ | 最短需要三位，恰有 512 个三位中段对任意等长的两侧都有效。196 的第 100,000,001 步有约 $3.850446\times10^{13361470}$ 个直接前驱是非回文根。 | [中段阻断](decimal-obstruction.zh-CN.md) · [检查点的根计数](decimal-middle-roots.zh-CN.md) |
| 何时几乎所有前驱都是根？ | 若一个数至多有 $2^k$ 个前驱，其中至多 $F_{k+2}$ 个还有前驱。对按下一项筛选的 $2n+2$ 或 $2n+3$ 位起点族，要一致保证几乎全是根，规模下限的充要条件是增长快于每个固定 $k$ 的 $2^n n^k$。 | [斐波那契界](decimal-proportion.zh-CN.md) · [三次矩估计](decimal-moment.zh-CN.md) · [精确门槛](decimal-threshold.zh-CN.md) |

[复现命令](commands.zh-CN.md)区分了检查已保存结果、重新搜索和重新构建证明。下文的原始研究包保留其发布时的统计与证明。

## 形式化证明与计算证书

[验证指南](verified/README.zh-CN.md)汇集 Lean 源码、C++20 搜索、独立 Python 核查、证明导出文件及日志。基础研究版本为 [da9da84](https://github.com/TabNahida/LychrelF/commit/da9da84de4bebf6241cdb3a88b85be5a00175b89)，附录还收录了后续结果。

- **十进制回文出现时间**。遇到回文后继续迭代。从第 1 步计数时，第十二次回文最早出现在第 53 步。计入起点时，最早是第 52 步。[前十二次的分类表](verified/appendix-middle/README.zh-CN.md)列出达到各项最早时间的全部输入。[第十二次的完整判据](verified/appendix-exact/README.zh-CN.md)刻画了所有等号情形。
- **频率上界**。对十进制的任意正整数，前 $t$ 次加法至多产生 $\lfloor(t+59)/7\rfloor$ 个回文。参见[最优加法常数](verified/appendix-seventh/README.zh-CN.md)与[对 196 的限制](verified/appendix-orbit/README.zh-CN.md)。**196 是否会出现回文仍是开放问题。**
- **一步回文与周期排除**。[一步判据](verified/appendix-hit/README.zh-CN.md)适用于任意进制及两种检查约定。[周期排除结果](verified/appendix-frontier/README.zh-CN.md)只适用于规定的单段增长模型。在四进制中，对 290 的[扩展检查](verified/appendix-290/README.zh-CN.md)覆盖 4,194,304 步，严格定义下的最小值仍未确定。

使用 Python 3.11 或更高版本在仓库根目录执行 `python3 -I -B docs/verified/restore.py`，即可还原和核对研究包。重新运行证明内核的步骤见[验证指南](verified/README.zh-CN.md)。

## 各进制中的利克瑞尔数

下列结果针对普通正整数的实际反转相加轨道。满足严格定义的例子也都满足从第 1 步开始检查的定义。

- **二进制与四进制**。按[从第 1 步检查的定义](positive-steps.zh-CN.md)，两者的最小正整数分别是 22 和 255，数值均以十进制书写。四进制的 $`255=[3,3,3,3]_4`$ 本身是回文。按严格定义，四进制最小值为 **290 或 318**。[扩展计算](verified/appendix-290/README.zh-CN.md)在 4,194,304 步内未见回文。对于 $b=2^m$， $m\ge1$，每位均为最大数字的 $b^\ell-1$（其中 $\ell\ge1$）在所有正步数都避开回文，当且仅当 $m\ge2$ 且 $\ell\ge4$。详见 [Lean 分类](../formal/Repdigits.lean)。
- **三进制**。63 位起点 `381698223879930462812214215217`（十进制值）在 55 步后到达 $W(5)$。[初等证明](ternary-lychrel.zh-CN.md)验证 $T_3^{20}W(k)=W(k+6)$，并为每个阶段给出一对固定的不相等数位。[反向搜索](ordinary-ancestry.zh-CN.md)证明它是能避开回文并到达这个指定目标的最小起点。全局最小值仍未知。
- **三进制与六进制**。在三个符号组成的字母表上，有限编码描述无穷多条两两不相交的正向轨道。[六进制的两族构造](base6-orbits.zh-CN.md)都在十二步后返回。[Lean 证明](../formal/CodedLychrel.lean)覆盖具体整数、三进制短起点和两族六进制轨道的分离。在位数分别为 $86+2n$ 和 $112+2n$ 时，[已验证的下界](formal-suite.zh-CN.md)分别给出至少 $1.136405^n/15$ 和 $1.618033^n$ 条不相交轨道。另见[与前人工作的对照](release-evidence.zh-CN.md)。
- **所有 2 的幂进制**。当 $b=2^m$ 且 $m\ge1$ 时，[五位起点](power-entrance.zh-CN.md) $s=b^4+b^3-2$ 永远避开回文。第 $2+t$ 步的位数恰为 $7+\lfloor t/(m+1)\rfloor$。能够到达其第二次迭代值的正整数共有 $(3b^3-2b^2-3b+5)/3$ 个，含目标自身，最小者为 $s$。[Lean 计数证明](../formal/PowerCount.lean)给出了无重复枚举和成员判据。当且仅当进制是 2 的幂时，[七位目标没有回文前驱](even-entrance.zh-CN.md)。在十进制中，目标 1,098,900 连同自身共有 921 个正整数前驱，均在 13 步内出现回文。
- **有限目录**。[目录数据](../results/ordinary_catalog.json)核验了 231 个见证，在 **209 个进制中各选择一个，其中 72 个是奇数进制**。200 个来自单段增长，另有六个来自成对增长（3、6、8、9、11、16），三个采用已有实例（2、17、26）。还复核了 4 和 11 进制的已有实例。[形式化目录](catalogue-lean.zh-CN.md)中每个选定起点的证明均经过 Lean 和 Nanoda 复查。
- **四步返回**。[另外 13 个进制](bases.zh-CN.md#四步返回构造)各有明确的 $A_k$，对每个 $k\ge1$ 都满足 $T_b^4(A_k)=A_{k+1}$。证明逐一核对四个阶段的外围数位。其中[最长的起点](base4073906-shell-family.zh-CN.md)在 4073906 进制下有 1,583,958 位。

### 4073906 进制的长证明

[数码文件](../results/base4073906_seed_digits.txt.gz)的两端各有 791,970 位，中央还有 18 位。若在一次归约中逐位反转，计算成本很高。[BlockReverse](../formal/BlockReverse.lean)先核验各小块的正序值和逆序值。把两块拼起来时，按相反顺序拼接它们的逆序值，并按各自位宽保留零。四个相位只用到两套不同的端点，可以复用证明。

[复验报告](../results/block_seed.json)记录了生成模块的校验值和两个内核对 5,146 条声明的核验结果。运行 `python3 -B -I scripts/block_seed.py` 可[重建证明](../scripts/block_seed.py)，计算量较大。最终定理 `BlockSeed.avoid` 允许任意非负数量的额外数位对，包括未插入时的给定实例。

## 七位目标的全部前驱

令 $`A_b=[1,0,b-1,b-2,b-1,0,0]_b`$。允许经过回文后继续相加，也把 $A_b$ 自身计入前驱。对每个 $b\ge2$，[`FiveRoots.complete`](../formal/FiveRoots.lean) 都用数位和与整数方程分类了能到达目标的全部正整数。

- [三位或四位前驱](mersenne-ancestors.zh-CN.md)存在当且仅当 $b=2^k-1$ 且 $k\ge2$。没有更短的前驱。
- [五位前驱的各类](five-chains.zh-CN.md)组成互不相交的链。将数位记为 $`[u,v,w,p,q]_b`$，在链上从五位到五位的每一步中，坐标 $(2b^2-1)(u+q)+b(v+p)+w$ 都会翻倍。[六位表](six-ancestors.zh-CN.md)给出其余更长的真前驱。[精确计数](ancestor-counts.zh-CN.md)包括 2 的幂两侧的闭式公式。[独立核查](../results/inverse_interval.json)比较了截至 1,048,576 进制的 23,066,610 个类。
- 这些路径若有[正步数下的第一次回文](entrance-times.zh-CN.md)，至迟在第 $\lceil\log_2 b\rceil+3$ 步出现。进制变化时，等待时间没有统一上界。在十进制中，正步数下的首次回文恰在抵达目标十步后出现。例如 27972 在两种约定下的首次回文时间分别为 0 和 13。
- 按严格定义，所有前驱都避开回文的充要条件是进制为 2 的幂。若从第 1 步检查，充要条件变为 $b$ 是偶数，且 $A_b$ 本身在每一步都避开回文。

~~~sh
python3 -B scripts/verify_ternary.py
python3 -B scripts/ordinary_catalog.py --base 3
python3 -B scripts/ordinary_catalog.py
~~~

第二条命令按最高位在前的顺序打印精确数位，第三条检查所有返回与进入路径，包括同一进制的不同构造。数位哈希对应的输入用逗号分隔十进制数位，不含空格或末尾换行。

## 搜索范围与界

- **两段等速增长的周期串**。允许任意有限长度的两端和中心时，[周期普查](paired-periods.zh-CN.md)给出三进制最短周期 20、六进制最短周期 12，并排除了十进制中不超过 23 的所有这类周期。[时序图](temporal-center.zh-CN.md)排除了七进制中任意周期的严格交替溢出，还排除了其他进制中的一些溢出与进位组合。若溢出和中性区进位均交替，[全周期同余式](alternating-groups.zh-CN.md)排除 256 个进制同余类中的 199 个。剩下的奇数类只有模 256 余 9 的一类。
- **位数增长**。令 $N=2^r$， $r\ge1$。当 $`8N^3-4N^2<b\le8N^3-3N^2`$ 时，[最外两对数位](two-pair-growth.zh-CN.md)给出所有正整数轨道的位数增长率下界 $1/(2r+3)$，包括遇到回文后继续的轨道。[Lean 源码](../formal/EndpointGrowth.lean)证明了有限时间的不等式。对二进制位数为 $D$ 的进制，若 $D\ge5$，[二进分层的推广](dyadic-growth.zh-CN.md)改进了其中 $2^{D-2}-2D+4$ 个进制的单对数位下界。[局部循环均值](growth-means.zh-CN.md)还给出十个小进制的独立界。
- **轨道与算术张量几何**。[插入闭游走](paired-orbits.zh-CN.md)用于数不相交的轨道，[原像计数](paired-preimages.zh-CN.md)则允许轨道合并。[2 的幂进制的原像](power-of-two-preimages.zh-CN.md)导出精确的[切分秩](atg-carry-cuts.zh-CN.md)与[近似代价](atg-entropy.zh-CN.md)，也覆盖[有序数位对](atg-digit-entropy.zh-CN.md)。对[五位前驱张量](entrance-tensor.zh-CN.md)，任意偶数进制中自然切分的秩为 $b(b-1)$。若 $b=2^m$，镜像配对切分的秩为 $m$。相对 Frobenius 误差为 $1/2$ 时，两者所需的最小实矩阵秩分别至少为 $b^2/2$ 和恰为 1。[六位张量](six-cuts.zh-CN.md)的十种均衡切分均有精确公式。即使允许一半相对误差，自然切分与最佳配对切分的代价仍分别为 $\Theta(b^3)$ 和 $\Theta(b)$。轨道编码另见[精确秩](orbit-tensor.zh-CN.md)和[谱熵](orbit-entropy.zh-CN.md)。这些结论针对指定的成员关系表，不能推出一般搜索时间下界。

[构建与核验指南](native-search.zh-CN.md)说明如何复现计算。[归档记录](submission-status.md)列出两个公开快照。

## 单段增长构造

原[单段增长目录](ordinary-one-run-families.zh-CN.md)在 **200 个不同进制**中给出利克瑞尔数的无穷族，其中 **68 个为奇数进制**。以 **4501 进制**为例，在下列两行之间插入 $k$ 个数位 1500。

    35 3934 1457 3456 2966 1476 2942 1535
    1535 2942 1475 2965 3457 1457 3933 35

所得 $W(k)$ 对所有 $k\ge0$ 都满足 $T^8 W(k)=W(k+1)$，每个阶段都有固定的不等数位对。参见 [16 位实例的证明](one-overflow-census.zh-CN.md#1-一个独立的-16-位数字示例)和 [9213 进制的 18 位证明](one-run-period-three.zh-CN.md#1-一个-18-位数字的例子及一个初等证明)。

```sh
python3 -B scripts/one_run_catalog.py
python3 -B scripts/one_run_catalog.py 4501 --short
python3 -B scripts/lifted_orbit.py 608818487 0101
```

这种构造在中间保留一段相同的数字，每个阶段都带有固定的有限两端。周期按单次相加计。下表给出最早八个可实现返回步数的最小进制。这里允许最短周期的倍数。

| 周期 | 最小进制 | 证明 |
|---:|---:|---|
| 3 | 3,921 | [最优周期及长度](one-overflow-ends.zh-CN.md) |
| 4 | 2,076 | [不超过 100,001 的全部 30 个进制](period-four.zh-CN.md) |
| 5 | 1,634,662 | [短周期的最小进制](short-period-minima.zh-CN.md) |
| 6 | 4 | [不超过 200 进制的全部返回](short-period-minima.zh-CN.md) |
| 7 | 5,348,360,272 | [所有增长量与任意有限宽度](period-seven.zh-CN.md) |
| 8 | 426 | [最小奇数进制为 2313](return-minima.zh-CN.md) |
| 9 | 3,921 | [增长一位时最小进制为 15718074](return-minima.zh-CN.md) |
| 10 | 13 | [增长三位的构造](base13-one-run.zh-CN.md) |

[十三进制](base13-one-run.zh-CN.md)有四个达到最短周期 10 的双参数族。[197 进制](base197-one-run.zh-CN.md)中，选取 $m$ 个 `01` 或 `10` 组成的 $2^m$ 个编码，在每个固定的 $m$ 下给出两两不相交的轨道。上述两个进制中经核验的较短起点分别有 101 和 369 位。[重数定理](one-run-multiplicity.zh-CN.md)和[两个更强的界](odd-one-run-counts.zh-CN.md)则允许轨道合并，统计不同的利克瑞尔数。

若每次返回恰增加一位，则[所有周期中的最小进制](one-overflow-census.zh-CN.md)为 3921。利用[提升的同余条件](one-overflow-congruence.zh-CN.md)和两种精确搜索，得到[十亿以内允许三步返回的全部 148 个进制](lifted-one-overflow.zh-CN.md)。[完整语言](lifted-languages.zh-CN.md)还包括周期三、五、七下的另外 50 个二元轨道编码。对每个固定周期，允许增长一位的进制集合的[自然密度为零](one-overflow-density.zh-CN.md)。它是否有无穷多个元素仍未知。

[第二个进位同余式](one-run-transport.zh-CN.md)适用于任意增长量，包括不对称进位事件。固定 $`p>2g`$ 且 $\gcd(g,2^{p-g}-1)=1$ 时，[活跃素数论证](active-prime-density.zh-CN.md)给出密度零。[交替情形的障碍](one-run-alternating-obstruction.zh-CN.md)与[任意宽度搜索](one-run-frontiers.zh-CN.md)曾将六进制和十进制的周期下界都提高到 48。[扩展排除结果](verified/appendix-frontier/README.zh-CN.md)进一步将下界提高到**六进制 56、十进制 52**。更大的周期或其他内部结构仍有可能。这些结果没有解决 196 问题，也不主张文献首创。
