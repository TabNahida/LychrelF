# When the carry gap is attained by actual integers

**English** · [简体中文](spacing-construction.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** In bases 101 and 182 take the following inputs. Each digit is a decimal label. After three reverse-and-add steps each input recovers its own four digits at both ends. The two additions without growth and the final growth have identical carry bits through all four layers across the two bases.

```text
101     1 32 23 36   6    19 36 24 32
     →  1 32 23 36  19 50 19 36 24 32
182     1 59 41 66  11    33 66 42 59
     →  1 59 41 66  33 90 33 66 42 59
```

The gap is $81=3^4$. The construction attains the [uniform lower bound](primitive-spacing.md) for every $d\ge1$ by using the gap list $(2)$. A more general result gives much larger optimal gaps for other schedules.

## 1. Matching the full denominator

Let $s_0,\ldots,s_{g-1}$ be positive ordinary step counts, at least one of them greater than one. Start just after growth zero. Do $s_i$ ordinary additions then the next growth, for $p=g+\sum_i s_i$ additions in total. Use $a_i=2^{s_i}$, $D=\prod_i a_i-1$ and $a_i A_i-A_{i+1}=D$ with cyclic indices. Assume

```math
\gcd(D,g A_0)=1.
```

For every $d\ge1$ the smallest positive gap between bases sharing $d$ layers of weighted carries is **exactly $D^d$**. The [divisibility test](cadence-spacing.md) gives the lower bound. For the upper bound we construct one residue modulo $D^d$ and identical carries valid in every sufficiently large base in it. Each input has exactly $2d+1$ digits and its own first and last $d$ digits return literally. This is a finite end match. It does not establish endless avoidance of palindromes.

For example, ordinary gaps $(2,1)$ give $D=7$. At $d=3$ the inputs below differ in their digit labels. Their carry fronts agree. The base gap $898-555=343$ is optimal.

```text
555     1 236 93 34 72 93 236
898     1 383 149 56 119 149 383
```

## 2. Choosing slopes away from both boundaries

We want the [offset](cadence-radix.md) at cut depth $j$ to be $z_{j,i}=b y_{j,i}+O(2^j)$. Start with $y_0=0$, $y_{1,i}=A_i/D$ and $L_{0,i}=1$. The [initial slopes](primitive-spacing.md) are in $[1/D,1-1/D]$. For $1\le j<d$ choose cyclic values $v_i=y_{j+1,i}$ satisfying

```math
v_{i+1}=a_i(y_{j,i}+v_i)-L_{j,i},\qquad
0\le v_i<1,\qquad L_{j,i}\in\mathbb Z .
```

Modulo one, closing up gives $D v_0$ equal to a prescribed value. There are $D$ choices spaced $1/D$ apart. At any other index these choices are permuted up to a translation, because all multipliers are powers of two and $D$ is odd. At most one choice per index lies strictly within $1/(2D)$ of an integer. Since $D>g$, testing any $g+1$ choices suffices. Retain a solution with all entries in $[1/(2D),1-1/(2D)]$.

## 3. From slopes to carries

Because $0\le L_{j,i}<2a_i$, write $L_{j,i}=2R_{j,i}+f_{j,i+1}$ with $f$ a bit. In group $i$, the $s_i$ binary digits of $R_{j,i}$, leading zeros included, are the high outgoing carries of the ordinary rows. The bit $f_{j,i}$ is the high outgoing carry at growth $i$. At depth zero all ordinary high carries are zero and all growth high carries are one. The low incoming carry starts at zero and at each next depth copies the preceding depth's high outgoing carry in the same row. With $R_{-1,i}=f_{-1,i}=0$ this gives

```math
\begin{aligned}
K_{j,i}&=a_i(f_{j-1,i}+f_{j,i})+R_{j-1,i}+R_{j+1,i},\\
z_{j+1,i+1}&=a_i(z_{j,i}+z_{j+1,i})+K_{j,i}-b L_{j,i}.
\end{aligned}
```

Only the terminal ordinary carries $R_{d,i}$ still need choosing. The [middle digit argument](spacing-middle.md) supplies them from the slopes alone, before selecting a base.

## 4. Exactly one residue

The offset at depth $j$ is affine in $b$ with slope $y_{j,i}=P_{j,i}/D^j$. Reducing the [one-turn numerator identity](../formal/CadenceDivisor.lean) gives $P_{j+1,0}\equiv(-g)^j A_0\pmod D$, a unit by assumption. Suppose the first $j$ cuts are integral for $b=B+tD^j$. At the next cut the offset with index zero is

```math
\frac{C+t P_{j+1,0}}{D}
```

with integral $C$, by solving the group equations around one turn. Exactly one $t$ modulo $D$ works. Every other index is then integral by the forward equations. Induct from the empty cut. The [remaining step](spacing-middle.md) proves that these formal integer solutions are genuine carry records in all sufficiently large bases in the residue class.
