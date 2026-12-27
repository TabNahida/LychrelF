# 由 d 层进位得到最优间距 3ᵈ

[English](primitive-spacing.md) · **简体中文** · [专题索引](topics.zh-CN.md)

**★ Tab Ye · LychrelF。** 考虑两个进制的[加权进位记录](cadence-radix.zh-CN.md)。每次增位之后至少有一步普通加法，且至少有一次增位之后有两步或更多。若普通步数的循环列表是**本原的**，即各个轮换互不相同，并且前 $d$ 层记录相同，那么两个不同进制之间的距离 $M>0$ 满足

```math
M\ge 3^d.
```

指数与增位次数无关。宽度小于 $3^d$ 的搜索区间中至多有一个答案。这改进了[适用于所有间隔列表的估计](cadence-spacing.zh-CN.md)。即使要求**每个进位比特**都相同，且首尾匹配来自[实际整数](spacing-construction.zh-CN.md)，每个正深度都能达到这个界。

## 1. 初始斜率区分不同轮换

记增位 $i$ 之后的普通步数为 $s_i$，下标按增位次数 $g$ 取模。定义

```math
a_i=2^{s_i},\qquad D=2^{\sum_i s_i}-1,\qquad
a_i A_i-A_{i+1}=D,\qquad H=\frac{D}{\gcd(D,A_0)}.
```

解满足 $0<A_i<D$。[第一层的估计](cadence-radix.zh-CN.md)给出非严格上界。若取等，其后每个 $A_i$ 都等于 $D$，每个 $a_i$ 都等于二。由 $D<a_i A_i<2D$ 可知二的幂 $a_i$ 只有一种选择。于是 $A_i$ 决定 $s_i$、下一项 $A_{i+1}$ 以及整个轮换。

每个 $H A_i/D$ 都是严格介于零和 $H$ 之间的整数。本原列表使它们两两不同，所以 $H>g$，特别地有 $D\nmid g A_0$。[轮换证明](../formal/CadenceRotations.lean)和[因子选取](../formal/CadenceFactors.lean)只需用到最后这个整除障碍。

## 2. 素数幂的增长

任取奇素数 $q$，记 $e=v_q(D)$、 $h=v_q(g)$、 $u=v_q(A_0)$。只要 $e>h+u$，即使列表不本原，也有以下[整除关系](../formal/CadenceGain.lean)。

```math
q^{e-u+(d-1)(e-h)}\mid M .
```

对于本原列表，第 1 节保证 $D$ 的某个素因子满足条件。它至少为三，而指数至少为 $d$。更具体地，令 $Q=D/\gcd(D,g A_0)$，把这些素数对应的估计相乘，并结合 $H\mid M$，可得 $H Q^{d-1}\mid M$。

例如 $(4,1,1)$ 给出 $D=63$、 $g=3$、 $A_0=7$。63 的大于一的因子都不与 $g A_0$ 互素。取 $q=3$ 仍得到 $3^{d+1}\mid M$。步数不超过 16 时，1553 个本原有序列表中只有这一项及其两个轮换无法从原先的互素判据得到因子。

## 3. 多读一层为何多出一个幂因子

在深度 $j$，把偏移量斜率写成分母为 $D^j$、[整数分子](cadence-spacing.zh-CN.md)为 $P_{j,i}$ 的形式。令 $N_n=P_{n+1,0}$、 $F(X)=\sum_{n\ge0}N_n X^n$，于是 $N_0=A_0$。沿时间循环前进一组相当于将系数序列乘以 $a_i(1+DX)$，其中 $n$ 次项允许相差 $D^{n+1}$ 的倍数。这一精度在下一次乘法中保持。[转完一圈](../formal/CadenceFold.lean)后，下式中 $X^n$ 的系数

```math
\big((D+1)(1+DX)^g-1\big)F(X)
```

是 $D^{n+1}$ 的倍数。对 $n\ge1$，再除以 $D$ 得到

```math
N_n+(D+1)\sum_{k=1}^{\min(n,g)}\binom{g}{k}D^{k-1}N_{n-k}
\equiv 0 \pmod{D^n}.
```

归纳可得 $v_q(N_n)=u+nh$。其中 $k=1$ 的项恰有这一赋值。对 $k\ge2$，用 $v_q(\binom{g}{k})\ge h-v_q(k)$，赋值至少再增加 $(k-1)(e-h)-v_q(k)>0$，此处用到 $q$ 为奇数。模数本身的赋值 $ne>u+nh$，所以最低次幂不会抵消。最后，将两个整数偏移量相减得到 $D^d\mid M N_{d-1}$。

[Lean](../formal/CadenceMultiple.lean) 把重复移位分成奇数长度的组来证明一次项估计。[双内核复验](../results/primitive_spacing_lean.json)覆盖素数幂下界和[统一不等式](../formal/CadencePrimitive.lean)。不同素数的合并与后续页面的取等构造另用数学推导。
