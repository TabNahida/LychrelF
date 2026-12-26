# 五进制中有多少个起点会在第一步汇合？

[English](quinary-fibers.md) · **简体中文** · [专题索引](topics.zh-CN.md)

**★ Tab Ye · LychrelF。** 记 [1,595 位起点](../results/quinary_short.txt)为 $u$，五进制反转相加为 $T$。
满足 $T(x)=T(u)$ 的 1,595 位正整数 $x$ 的个数恰为

```math
N=2^{525}\,3^{205}\,5^{153}>6.2\times10^{362}.
```

它们全都从第零步起避开回文。[Lean 的精确计数定理](../formal/QuinaryFibers.lean)也证明了反向结论，即这个目标在给定位数下没有遗漏的前驱。
这些起点有共同的未来。若关心的是有多少条轨道可以永远不相遇，请看[不相交轨道计数](quinary-orbits.zh-CN.md)。

## 1. 为什么输出能确定每一对镜像数码的和

取任意进制 $b\ge2$，固定输入位数。记首位为 $a$、末位为 $c$、中间的数位串为 $w$，长度为 $n$，并设 $q=a+c$。
用 $S(w)$ 表示 $w$ 与其反转串的数值之和，串内的零保留原位。相加结果为

```math
S(awc)=q+b\left(qb^n+S(w)\right),\qquad 0\le S(w)<2b^n .
```

两种可能的最外层数码和模 $b$ 必须相等。若 $q$ 至少增加 $b$，则 $qb^n$ 至少增加 $2b^n$，整个中段也无法抵消。因此 $q$ 唯一，新的目标 $S(w)$ 也唯一。继续向内递推，直至只剩中心一位或空串。任意给定的输出也有可能没有合法前驱。

从外向内数，第 $j$ 对可选的高位数码构成一个区间。令 $f_0=1$ 排除前导零，对 $j>0$ 令 $f_j=0$。可选数量为

```math
m_j=\max\left(0,\ \min(b,q_j+1)-\max(f_j,q_j+1-b)\right).
```

低位数码随之确定。各对可以独立拆分，总数恰为 $\prod_j m_j$。
只要有一对的和为奇数，就能排除所有起点回文。相加一次以后，所有输入都进入[已证明的轨道](quinary.zh-CN.md)。
[ImagePairs.lean](../formal/ImagePairs.lean)对任意进制形式化了这一论证，包括编号与输入之间的双射。

## 2. 复算这个整数

最外侧一对的和为 2，只能拆成 $(1,1)$ 或 $(2,0)$。中心数码为 3。
797 对数码中有 328 对的和为奇数。按每对的拆法数分组，得到

| $m_j$ | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| 数码对数量 | 110 | 133 | 205 | 196 | 153 |

下面的核算只需要起点数码。

```python
from math import prod
from pathlib import Path

u = Path("results/quinary_short.txt").read_text().strip()
assert len(u) == 1595 and u[797] == "3"
q = [int(u[i])+int(u[-1-i]) for i in range(797)]
ways = [min(5, s+1)-max(int(i == 0), s-4) for i, s in enumerate(q)]
assert sum(s % 2 for s in q) == 328
assert [ways.count(i) for i in range(1, 6)] == [110, 133, 205, 196, 153]
assert prod(ways) == 2**525 * 3**205 * 5**153 > 62 * 10**361
```

## 3. 每种更大位数的下界

记 $u_t=T^t(u)$。对每个 $D$，考虑所有 $u_t$ 为 $D$ 位的时刻 $t$，把每个 $u_{t+1}$ 的全部 $D$ 位前驱计入 $F_D$。
正整数轨道严格递增，所以这些集合两两不交。[有限计数表](../results/quinary_fibers.json)核验了第 0 至 79 步的情形，每组都有奇数和。从第 58 步起，每经过 22 步，就增加五对和为四的镜像数码，每对给计数乘上五。其他数码和不变。第 58 步正是首次达到 1,622 位的时刻。因此

```math
F_{D+10}=3125F_D\quad(D\ge1622),\qquad
L_5(D)\ge F_D\ge N\,5^{\max(0,\lfloor(D-1621)/2\rfloor)}
\quad(D\ge1595).
```

这里 $L_5(D)$ 是**全部** $D$ 位严格利克瑞尔数的个数。
最后一个不等式由 1,595 至 1,631 位的直接计算和递推得到。[多步前驱下界](paired-preimages.zh-CN.md)的渐近增长更快，这里的显式界从 1,595 位起就有效。Lean 的精确计数针对单个目标 $T(u)$，较长位数的下界另用有限表和递推证明。

## 4. 数码顺序与矩阵秩

只考虑 1,595 位上的判定 $T(x)=T(u)$。对带前导零等无效输入，取值为零。把数码位置**任意**分成行指标和列指标两组，在任意域上都得到下面的秩。

```math
\mathrm{rank} A=\prod_{j\ \mathrm{split}}m_j .
```

若一对数码都在同一侧，它贡献一个秩为一的非零向量。若分处两侧，它贡献秩为 $m_j$ 的部分置换矩阵。中心位置只有一个可选数码。重排行列后，整个矩阵就是这些因子的克罗内克积。

所以按通常顺序从中间切分时，秩为 $N$，且 $2^{1205}<N<2^{1206}$。确定性单遍判定读到这里时，至少需要 1,206 比特。
将每对镜像数码相邻读取，**每个**切分处的秩都不超过五。在所有排列中，这已经最优，因为有的数码对有五种拆法，而任何排列总有一个切分把这一对分开。
这些秩针对给定目标。完整的利克瑞尔数判定另见[集合相交](lychrel-intersection.zh-CN.md)。

## 5. 核验

[核验程序](../scripts/quinary_fibers.py)从输出逆推每一对数码和，再与输入逐对核对。第二条命令输出按数值从小到大的第一个前驱。编号从零到 $N-1$。第三条命令重建[双内核报告](../results/quinary_fibers_lean.json)。

```sh
python3 -B -I scripts/quinary_fibers.py
python3 -B -I scripts/quinary_fibers.py --index 0
python3 -B -I scripts/quinary_fibers.py --lean
```
