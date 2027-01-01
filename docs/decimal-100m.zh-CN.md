# 196 的一亿步计算与 53 步判据的精确边界

[English](decimal-100m.md) · **简体中文** · [专题索引](topics.zh-CN.md)

**★ Tab Ye · LychrelF。** 196 的计算与 53 步构造采用不同的起点。这里的结论都有有限的时间范围。196 是否最终遇到回文仍未解决。

从一亿步的完整整数出发，[两次分段核验](decimal-chain.zh-CN.md)分别到达第 120,461,599 步和第 150,000,000 步。[随后一亿步的完整复算](decimal-checkpoint.zh-CN.md)把 196 的无回文区间延长至第 200,000,000 步。这些延长计算都从一亿步的检查点起才允许任意替换中段。

## 1. 196 核查到了哪里？

[CUDA 对称数位和计算](../scripts/cuda_pairs.cu)在前一亿步未见回文。终点有 **41,388,546 位**。这段轨道中，首尾从外向内连续相同的最大长度为 43 对，出现在第 21,917,038 步。[计算报告](../results/decimal_far.json)保留了五千万步、一亿步的终点、增位记录和首个差异位置的摘要。

**逐位复验已覆盖完整的一亿步。** [另一套 CUDA 程序](../scripts/cuda_orbit.cu)保存每个十进制数位。[39 段计算](../results/decimal_replay.json)从 196 开始，每段都从上一段末尾的完整整数继续。前 13 段算到 2,600 万步，第 14 段接到 5,000 万步，最后 25 段各算 200 万步。[核验程序](../scripts/decimal_replay.py)将相邻段共用的端点只计一次，重建每一步的首个差异位置和增位记录。合并结果与对称数位和算法逐字节一致，包括最后的全部 41,388,546 位。[此前的 CPU 复验](decimal-orbit.zh-CN.md)覆盖前一千万步。

以计算终点为前提，最外 512 对数位和保证随后 717 步没有回文。保留 65,536 对可再排除 **92,776 步**。按[进位论证](decimal-guard.zh-CN.md)，每步只保留两种内侧进位下都确定的数位。C++ 和 [Python](../scripts/decimal_far.py) 得到相同结果。终点下一项的直接前驱中，自身没有前驱的个数是 **13,361,471 位**的整数。[前驱计数](decimal-ancestry.zh-CN.md)已比对 C++ 与 Python 的完整整数。

**进一步延伸到第 100,733,730 步。** [双阶段核验](decimal-guard.zh-CN.md)用 50 个等长片段重新检查了一亿步的分界记录。保留两端各 134,171 位，允许任意中部，再逐步核查所有仍可能的进位，就能保证接下来的 **733,730 步**也没有回文。这个延伸同时适用于 196 和一整族中部任意的起点。

## 2. 用三对数位和识别步数

从外向内给数位对编号，从零开始。记每对数字的和为 $q_j$。考虑下面这 16 项的前缀。

`2, 1, 15, 4, 0, 11, 7, 10, 8, 17, 5, 6, 4, 3, 10, 8`

固定开头 $d$ 项，其中 $d\le16$。每步读取前三对的和。对于 $H\ge53$，是否对所有符合前缀的正整数，在 $0\le t\le H$ 内两次读数相同当且仅当步数模 53 同余？[Lean 证明](../formal/DecimalPhase53.lean)此性质成立当且仅当 $d\ge15$ 且 $H\le55$。

证明中的 788 个分支节点逐一检查两种高位进位，为每个后继保留足够的前缀。53 组三元组互不相同。只固定 14 对时，`118205354933214922328454602701` 在第 53 步失效。固定 16 对时，`11820535493321544522328454602701` 在第 3 步与第 56 步的读数仍然不同。

[Python 核验程序](../scripts/decimal_phase53.py)按位权重建 53 组三元组和 788 个证明节点，用整数加法核对两个反例。[Lean 与 Nanoda](../results/decimal_phase53_lean.json)核验了含依赖在内的 4,793 条声明，两者都拒绝了被改坏的证明。

## 3. 长串重现和正中插入

[100,078 位的例子](../results/decimal_50036.txt)经过 53 步将 `000256` 换为 `614128331657626856023930316`，首尾各保留 50,036 位。这把[步距判据](decimal-53.zh-CN.md)的适用范围扩展到从 21,145 至 50,036 的每个深度。每隔 53 步检查一次，首尾各一万位连续重现了 4,255 轮。第 4,256 轮较短的一端只保留 9,993 位。

[六千轮比较](../results/decimal_53_long_rounds.json)都以起点为准。第 5,314 轮首次连最外一对的和也发生了变化。参考起点直至第 318,000 步都没有回文。若只保留这 50,036 对的和，中间换成任意有限数字串，进位计算仍保证直至第 **269,054 步**没有回文。第二对和为奇数，因此也覆盖起点。

另一个 [99,236 位的例子](../results/decimal_49618.txt)在第 53 步只在等长的两半之间插入 `347325672487426662275`。第 106 步两端同时保留的长度降为 49,609 对。

取参考轨道的前 53 项，分别截取首尾各 $d$ 位，其中 $1\le d\le50036$。中间留零位、一位或两位。两位中段只要和相同，第一次相加的结果就相同。[C++ 搜索](../scripts/decimal_splices.cpp)在预定外侧发生变化时扩大重算范围。[CUDA 复核](../scripts/cuda_splices.cu)直接计算完整整数。两者的[命中清单](../results/decimal_splices.txt)逐字节相同。

| 中段位数 | 候选类 | 和重现 | 逐位重现 |
|---:|---:|---:|---:|
| 0 | 2,651,908 | 130 | 121 |
| 1 | 26,519,080 | 821 | 760 |
| 2 | 50,386,252 | 1,568 | 1,464 |

展开所有拆分、去除重复后，共有 [8,654 个不同起点](../results/decimal_splices.json)能逐位重现指定首尾。没有一组能连续两轮做到。普查范围限于上述构造。

## 4. 复验

第一条命令检查已存摘要。一亿步全程复算需要 CUDA 和较长时间。[50,036 对的例子](../results/decimal_53_long_lean.json)和[中间插入的例子](../results/decimal_insertion_lean.json)各导出 2,963 条声明，均通过 Lean 与 Nanoda 独立重放。[后续例子](decimal-53-record.zh-CN.md)达到 55,143 对。

```sh
python3 -I -B scripts/decimal_far.py
xmake -b cuda_pairs
xmake -b cuda_orbit
xmake -b decimal_ancestry
xmake -b decimal_guard
xmake -b audit_decimal_guard
xmake -b decimal_orbit
build/native/cuda_pairs 196 100000000 > orbit100.txt
python3 -I -B scripts/decimal_replay.py --engine cuda_orbit --reference orbit100.txt
python3 -I -B scripts/decimal_far.py --transcript orbit100.txt --ancestry
xmake -b decimal_splices
xmake -b cuda_splices
python3 -I -B scripts/decimal_splices.py --rebuild --cuda
python3 -I -B scripts/decimal_53_rounds.py --long --cuda
python3 -I -B scripts/decimal_phase53.py --lean
python3 -I -B scripts/decimal_53_long.py --lean
python3 -I -B scripts/decimal_insertion.py --lean
```
