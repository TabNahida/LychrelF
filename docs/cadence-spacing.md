# How far apart are bases sharing the same carries?

**English** · [简体中文](cadence-spacing.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Take a [nonalternating schedule](cadence-radix.md) with $g$ growths, at least one ordinary row after each growth and at least two after one of them. If two different bases share the first $d$ layers of weighted carries, their distance $M$ satisfies

```math
M^g\ge 3^d.
```

Thus a prior interval of width $w$ leaves at most one base when $3^d>w^g$. For a **single growth** after $m\ge2$ ordinary steps the stronger statement is

```math
(2^m-1)^d\mid M.
```

For example, when $m=3$ even a partial match fixes the base through one billion after 11 layers. These are sufficient conditions. Digit inequalities or multiple constraints together can decide sooner.

For a [primitive list of gaps](primitive-spacing.md), the stronger uniform bound $M\ge3^d$ holds. [Integer inputs](spacing-construction.md) attain it at every depth.

## 1. Three choices per layer

Use the offset differences $x_j$ from the [inversion proof](cadence-radix.md). Over the odd part of $M$, the operator $T$ defined by $T_i(x)=a_i^{-1}x_{i+1}-x_i$ has $Tx_j=x_{j-1}$ and $x_0=0$. The first row is nonzero. In particular neither 1 nor 2 annihilates it. Form the sums

```math
\sum_{j=1}^d h_j x_j,\qquad h_j\in\lbrace 0,1,2\rbrace.
```

If two choices gave the same residue modulo $M$, take their highest differing index $j$. Applying $T^{j-1}$ modulo the odd part leaves just the nonzero contribution from $x_1$. This contradiction gives $3^d$ different vectors among at most $M^g$ possibilities. [Lean](../formal/CadenceCode.lean) encodes the coefficients as digits and [counts](../formal/CadencePrefix.lean) the output vectors.

For a finer alphabet set $D=2^m-1$ and solve $a_iA_i-A_{i+1}=D$ around the time cycle. This gives $D x_{1,i}=M A_i$. The first row has additive order $H$ modulo $M$ and the same order modulo its odd part, where

```math
H=\frac{D}{\gcd(D,A_0,\ldots,A_{g-1})}.
```

Indeed $M$ divides every $h x_{1,i}$ exactly when $D$ divides every $h A_i$. Since $H$ divides the odd number $D$ and exceeds one, it is at least three. Using the digits from zero through $H-1$ gives $M^g\ge H^d$ ([Lean](../formal/CadenceOrder.lean)).

## 2. Divisibility in every layer

Write the offset at depth $j$ as $(P_{j,i} b+E_{j,i})/D^j$. Initially $P_0=0$ and $P_1=A$. The [linear equation](../formal/CadenceLift.lean) is

```math
P_{j+1,i+1}=a_i(P_{j+1,i}+D P_{j,i})-D^{j+1} L_{j,i}.
```

For $j\ge1$ we have $P_{j,i+1}\equiv a_i P_{j,i}\pmod D$. Solve for the new vector around the cycle. The weighted sum of the terms $D^j L_{j,i}-a_i P_{j,i}$ gives $P_{j+1}$, since the product of the $a_i$ is $D+1$. Modulo $D$ each of the $g$ contributions is $-P_{j,i}$ at its destination. Consequently

```math
P_{j+1,i}\equiv -gP_{j,i}\pmod D.
```

Choose $U\mid D$ coprime to $g A_0$. Every $P_{d,0}$ is then coprime to $U$. Subtract the two actual offsets. The intercept cancels and the result is integral, so $D^d$ divides $M P_{d,0}$. It follows that **$U^d$ divides $M$**. In the single-growth case $A_0=1$ and we can take $U=D$. For the base-13 example $D=127$, $A_0=13$ and $g=3$, also giving $U=D$. The [proof](../formal/CadenceDivisor.lean) handles composite $U$ as well.

## 3. Recovering actual bases

The [verifier](../scripts/cadence.py) parameterizes the possible bases as $b=r+Mh$ for integral $h$. Current offsets are integral affine functions of $h$. One turn yields the next group's initial offset as $(v+wh)/D$. Solve the single congruence $v+wh\equiv0\pmod D$ and substitute the new parameter. The other offsets are integral by the forward recursion. This enumerates exactly the progression required by **integrality**. Digit ranges and existence of a matching middle are additional checks.

In [261 distinct records](../results/cadence.json) across **248 bases and 15 schedules**, this procedure isolates the base between 2 and ten billion in 5 to 21 layers. The input adds enough copies to each certified family for the requested depth. Duplicate records with the same base, schedule, cut depth and weighted rows through the repeat are counted once. A second calculation uses the exact repeated cut without the range limit. Both recover every base. The [kernel report](../results/cadence_lean.json) covers the algebraic theorems. The sample counts are from Python.

```sh
python3 -B -I scripts/cadence.py
python3 -B -I scripts/cadence.py --lean
```
