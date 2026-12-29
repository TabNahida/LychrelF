# 把十进制进位记录读成圆周上的点

[English](decimal-coding.md) · **简体中文** · [专题索引](topics.zh-CN.md)

[53 步增位串](decimal-projection.zh-CN.md)有 21 次增位和 32 次不增位。在中性切口内，若第一列的数位和始终不等于九，每次增位就会翻转低位进位。剩下 32 个自由比特有一种精确的算术编码。切口处的低位进位和往内一列的高位进位，可以分别读出圆周上的同一个点。

下文每段都从以下相位开始。本文统一记 $D=2^{32}$。

```text
10101001010100101000100010101001001110000111000110000
```

## 1. 两列进位给出同一个恒等式

设 $q$ 是切口内第一列的数位和， $c$ 是低位进位。本文称这列和始终避开九的路径为**活跃路径**，有限区间还要检查最后一行。由[数位方程](decimal-entropy.zh-CN.md)， $q<9$ 时 $c$ 为 1， $q>9$ 时为 0。不增位时以 $\delta$ 表示从内侧传入这列的高位进位。增位时以 $\delta=0$ 占位。

| 步骤 | 下一行的和 | 传往内侧的切口 |
|---|---|---|
| 不增位 | $2q-20+21c+\delta$ | $(-\delta,\lfloor q/10\rfloor)$ |
| 增位 | $q-10+20c$ | $(q\bmod 10,\lfloor q/10\rfloor)$ |

[两个映射](../formal/CodeCell.lean)也可以依次写成 $2q+1+\delta$ 模 21 和 $q+10$ 模 20。固定位值后，映射在允许的和上是单射。不同的和沿相同的比特串前进时始终不同。

在每个不增位步骤之后分组。每组由零次或多次增位和末尾一次不增位组成。用 $b$ 表示组内第一个进位。增位两次会恢复原和，增位奇数次相当于翻转一次。因此一组把 $q$ 变成 $2q-H(b)+\delta$，其中

```math
H(b)=
\begin{cases}
20-21b & \text{even number of gains},\\
19-19b & \text{odd number of gains}.
\end{cases}
```

按时间先后把各组编号为 $i=0,\ldots,31$。把高位进位打包成无符号数 $\Delta_r$，把低位记录的各项代价打包成有符号整数 $\beta_r$。若 $Q_r$ 是时刻 $53r$ 的第一列和，迭代便得到[整数恒等式](../formal/CodePack.lean)

```math
\Delta_r=\sum_i 2^{31-i}\delta_{r,i},\qquad
\beta_r=\sum_i 2^{31-i}H_i(b_{r,i}),\qquad
DQ_r-Q_{r+1}=\beta_r-\Delta_r.
```

现在暂时只要求低位记录在增位时翻转。所有 $\beta_r$ 构成模 $D$ 的完全剩余系。两种斜率都是奇数，取奇偶性就能读出最后一个自由比特，减去相应代价，除以二，一直重复。更一般地，对 $0\le h\le32n$， $n$ 段最后的 $h$ 个自由比特与拼接代价 $\sum_{r=0}^{n-1} D^{n-1-r}\beta_r$ 模 $2^h$ 的剩余类互相唯一确定。

## 2. ATG 和 SAC II 分别算出了什么

在两个位置 $L,R$ 比较相同的 $53n$ 位低位记录。在第三个位置 $O$ 记下第 1 节末尾的剩余类。用自由比特重新编号，再用已证的双射置换 $O$ 处的基。此时相等张量分解为两处或三处的二元对角张量的乘积，所得编码构成子群。在整个欧氏平坦空间上取普通谱系统，由 [ATG 高斯公式](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6991-L7048)，以 $W$ 表示归一化平均宽度，可得

```math
(32n-h)W(L,R)+hW(L,R,O).
```

特别地，取 $h=0$，两端相距一个单位，得到每段 32 比特。现在使用 $R_0=\mathbb Z[z,z^{-1}]$，其中 $z$ 表示前进一段。整数恒等式左边的算子是 $P=D-z$。商模 $M=R_0/(P)$ 是有限表示的挠模，作为普通环同构于 $\mathbb Z[1/2]$。用 [SAC II 的秩一参考格和按秩取极限的平移](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5283-L5314)定义正合实现 $E$。多项式非零且本原，由[马勒长度定理](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5041-L5105)和圆周均值公式，

```math
\ell(E(M))=\int_0^1\log|D-e^{2\pi i t}|\,dt
=\log D=32\log 2 .
```

这是只要求遵守翻转规则时的完整增长率。[局部数位检查](decimal-entropy.zh-CN.md)只加一列就会使增长率降低。下面两节讨论算术点能保留多少受限记录的信息。

## 3. 映满整个紧群

用 $z$ 的幂给 $M$ 的特征群编排坐标。对任意满足翻转规则的双向无限段序列，定义

```math
X_D=\{x\in(\mathbb R/\mathbb Z)^{\mathbb Z}:Dx_r=x_{r+1}\},\qquad
Y_r=\sum_{j\ge0}\frac{\beta_{r+j}}{D^{j+1}},\qquad
x_r=Y_r\bmod 1 .
```

实数提升落在 $[-1,20]$，且满足 $DY_r-Y_{r+1}=\beta_r$。由一致收敛，映射连续且与平移可交换。**每个点最少有一个原像，最多有 22 个。**

在有限区间的右端任选一个落在上述范围的提升。向左递推时，所需的 $\beta_r$ 剩余类由提升和前一坐标确定，完全剩余系给出唯一一段。由于 $-(D-1)\le\beta_r\le20(D-1)$，取 $(Y_{r+1}+\beta_r)/D$ 后仍在区间内。扩大窗口，利用紧致性取收敛子列，得到的有界提升必等于上述级数。上界也由此可见，每个右端最多有 22 个提升，所以任意有限窗口最多出现 22 种记录。若有 23 条不同序列，总能选一个足够大的窗口把它们区分开。

对单向序列只需保留圆周上的 $x_0$。不断乘 $D$ 就能恢复其后的坐标。把窗口左端固定为零，同一证明仍适用。

## 4. 真实数位补充了什么条件

回到活跃路径。把第 1 节的恒等式逐段相消，可得

```math
Y_r=Q_r+\sum_{j\ge0}\frac{\Delta_{r+j}}{D^{j+1}}.
```

有限二进制小数的两种写法不会造成歧义。从 18 种允许的和出发，若不增位时高位进位恒为零，最晚在第 76 次相加时就无法继续。恒为一也一样。[计算](../scripts/decimal_collision.py)只用第一列。[Lean](../formal/CodeConstant.lean) 核验了连续两整段恒定不可能，因此任何最终恒定的尾部都已排除。

所以两条单向记录在圆周上表示同一点，当且仅当它们在所有不增位步骤的高位进位相同。等价地，存在有界整数序列 $v$ 使得

```math
\beta_r-\widetilde\beta_r=Dv_r-v_{r+1}\qquad(r\ge0).
```

因为圆周坐标相同，两个有界提升的差就是整数。反过来，实数递推式的有界解唯一，两个不同的解的差会不断扩大。所以有整数解就得到模一相等。[整数等价定理](../formal/CodeBound.lean)及[正整数轨道上的推论](../formal/CodeReal.lean)的复核不依赖实数级数，也不假设能往过去延伸。对于双向记录，从每一段开始分别使用单向判据即可。

两条不同的低位记录仍可能通过这个相等判据。[精确的分界线](decimal-collision.zh-CN.md)是向内连续检查七列。这个差异值得单独研究，因为两条双向例外生成的有限群不贡献合成长度。
