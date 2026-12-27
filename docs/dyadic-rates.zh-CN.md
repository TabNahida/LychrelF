# 从两对数位得到的增位下界与四类例外

[English](dyadic-rates.md) · **简体中文** · [专题索引](topics.zh-CN.md)

**★ Tab Ye · LychrelF。** 反转相加 $T_b$ 遇到回文也继续迭代。记 $\ell_t$ 为相加 $t$ 步后的位数。取整数 $L\ge7$，令 $P=2^L$， $P/2\le b\lt P$， $d=P-b$。[只看最外一对数位](universal-exterior-growth.zh-CN.md)时，长期平均每增一位至多等 $L$ 步。下表在许多进制中给出了更小的等待时间上界 $A$，适用于所有正整数。

| 距离 $d$ | $A$ | $L=7$ 时的进制 |
|---|---:|---|
| $1\le d\le P/4$，去掉下面两行 | $L-1$ | 96–108、110–124 |
| $2$ 或 $P/8+3$ | $L-1/2$ | 109、126 |
| $1$ 或 $3$ | $L$ | 125、127 |
| $P/4\lt d\le P/2$ | $L$ | 64–95 |

以 126 进制为例，每个正整数的增位率下极限都至少是**每 13 步增 2 位**。即使 $d$ 是二的幂，落在[先前估计](dyadic-growth.zh-CN.md)的空缺中，从 $d=4$ 到 $P/4$ 也都适用第一行。

## 1. 有限时间与回归

对任意 $t\ge0$，若起点位数 $\ell_0\ge4$，则

```math
t\le A(\ell_t-\ell_0)+L+2.
```

对任意正整数起点 $n$，包括位数更短的输入，有

```math
t\le A\ell_t+L+2+\max(0,b^3-n),\qquad
\liminf_{t\to\infty}\frac{\ell_t}{t}\ge\frac1A.
```

因此，若可无限重复的回归每 $p$ 步增 $g$ 位，就必须满足 $p\le Ag$。让重复次数趋于无穷即可消去常数项。在 109 进制中，这排除了七步只增一位或十四步只增两位的回归。单凭这条结论无法判断轨道是否避开回文。

## 2. 哪些界是精确的

取[局部图](growth-means.zh-CN.md)的两对数位版本。顶点记录最外面两对对称数位的和，每步从内部传来的进位都可以自由选择。每条位数足够的整数轨道都沿着这张图行走。若 $p$ 是闭路的边数， $g$ 是其中增位的次数，则

```math
\begin{aligned}
(\forall\ \text{cycles},\ p\le (L-1)g)
&\iff 4\le d\le P/4,\quad d\ne P/8+3,\\
(\forall\ \text{cycles},\ 2p\le (2L-1)g)
&\iff 2\le d\le P/4,\quad d\ne3.
\end{aligned}
```

所以区间内恰有 $P/4-4$ 个进制能保证至少省一整步，另有两个进制恰好省半步。在表中最后三行里，[显式闭路](dyadic-cycles.zh-CN.md)达到了图上的界。第一行还有可能得到更强的估计。例如 64 至 127 进制的[精确图计数](../results/dyadic_rates.json)表明，**20** 个进制恰好省一步，**8** 个能省更多。自由选择进位的闭路未必能延伸成整数轨道。

## 3. 起始常数为何足够

记 $x=(s,q)$ 为增位后两对数位的和。一个[间隔](dyadic-cycles.zh-CN.md)由 $t$ 次未增位的相加和紧随其后的一次增位组成，终点记为 $y$。每次增位后都满足重置条件 $q\lt b+s$。证明给重置后的状态赋予非负整数 $F$，满足

```math
2(t+1)+F(x)\le2A+F(y).
```

最后一段未走完的间隔满足 $2t+F(x)\le2L+2$。最初的状态可能不满足重置条件，但首段仍有 $2(t+1)\le2A+2+F(y)$。求和后消去所有中间项即可。若起点不足四位，每步都会使整数严格增加，直到它至少达到 $b^3$。

## 4. 复验

[Lean](../formal/DyadicRate.lean) 证明了有限时间不等式。[分类定理](../formal/DyadicCycles.lean)涵盖局部图上两个方向的推导。[两个检查器](../results/dyadic_rates_lean.json)复验了证明，也拒绝了故意损坏的证明。独立的 Python 程序重新生成了直至 16383 进制的边界闭路。可选的 C++ 搜索计算 64 至 255 每个进制的两端极值，Python 核验图的全部拓扑序号、不等式和闭路。

```sh
python3 scripts/dyadic_rates.py
xmake -b growth_means
python3 scripts/dyadic_rates.py --search --lean
```
