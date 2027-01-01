# A three-fifths exponent for one-step mergers into every decimal orbit

**English** · [简体中文](decimal-surge.zh-CN.md) · [Topic index](topics.md)

Choose any positive decimal integer and apply reverse-and-add, continuing through palindromes. Once the orbit reaches a sufficiently large width $D$, within the next $5D$ additions some term has **at least $2^{cD^{3/5}}$ distinct nonpalindromic roots** as immediate predecessors, for an absolute constant $c>0$. Here a root is a positive integer with no positive predecessor. All the roots in this count have the same width as the orbit term just before the merger.

The previous exponents were [one half](decimal-roots.md) and [11/21](decimal-crowds.md). The two changes here are to sample the last term at each width and to count the full region that must be clear before a new run of zeros or nines can form. The [Lean theorem](../formal/DecimalSurge.lean) is unconditional. Whether any decimal trajectory avoids palindromes forever remains open.

Tracking how long each run can still survive raises the exponent further to [five eighths](decimal-renewal.md).

## 1. Two explicit estimates

Write $T$ for one addition, $x_t=T^t(x)$ and $w$ for the decimal width. For positive integers $s$ and integers $k\ge0$, assume $w(x)\ge50s^5+2$ and $k+3\le s^3$. At some $t\le250s^5+2$ there are at least $2^k$ distinct nonpalindromic roots $y$ satisfying

```math
w(y)=w(x_t),\qquad T(y)=x_{t+1}.
```

Taking the largest such $s$ at width $D$ proves the asymptotic statement. The integers increase strictly and the width increases by at most one, so every trajectory visits every greater width. If $x$ is Lychrel with the first check at time one, all these roots are Lychrel even when the check starts at zero. They share a tail, so this gives no comparable count of disjoint orbits.

For a finer bound, take $w(x)\ge2N+2$, $11\le K\le N$, $u=K-10$. The same conclusion holds with $k=K-3$ and $t\le10N+2$ if

```math
(3u-1)^2(168K)^3<4(9N-15u)^3,\qquad 9N>15u.
```

The [integer comparisons](../results/decimal_surge.json) give $k$, the exponent of two. The square-root test still gives a larger family for $N=10^9$. The new test wins at $N=10^{10}$. These are theorem evaluations, independent of constructing any integers of the displayed widths.

| $N$ | Square root | Previous power | New cubic test |
|---:|---:|---:|---:|
| $10^{6}$ | 1,411 | 358 | 585 |
| $10^{9}$ | 44,718 | 13,464 | 36,891 |
| $10^{10}$ | 141,418 | 44,985 | 146,865 |
| $10^{12}$ | 1,414,210 | 502,013 | 2,327,676 |
| $10^{20}$ | 14,142,135,620 | 7,783,846,429 | 146,866,732,365 |

## 2. How fast can a run disappear?

Number opposite digit pairs from the outside, starting at zero. Their sums lie in $[0,18]$. Call sums 1 through 17 active. Sum 0 forces both digits to be zero, and 18 forces both to be nine. A run is an interval with one fixed extreme sum. For the motion estimate a cut may even be inside a longer run.

At one end record the three neighboring sums just outside the interval, the nearest first. Add the leading pair sum, which determines the width gain $e$ together with one carry. This gives $18\cdot19^3$ states. We can use one table for both extremes by [complementing](../formal/CrowdFace.lean) the local sums, digits and carries together, leaving the actual leading sum and growth unchanged.

For a run of 18s add the three neighboring columns and two more 18s in both directions. Let $a$ be the advance of this cut relative to its own end of the full digit word. Charge one position on growth. Without growth, charge one only if the first 18 loses its status. The [potential table](../formal/CrowdLedger.lean) satisfies the following for all **493,848** choices of state and incoming carries.

```math
0\le V\le6,\qquad 3a+V_{\mathrm{old}}\le5e+V_{\mathrm{new}}.
```

[Summing along the orbit](../formal/CrowdMove.lean), each cut advances at most $\lfloor5h/3\rfloor+2$ positions after $h$ width gains, provided a two-column interval remains available for each step. Measured from the same left edge, the right cut loses $h$ fewer positions. Discard three positions at the left for the initial frame. Use the following margins.

```math
L_h=\lfloor5h/3\rfloor+5,\qquad R_h=\lfloor2h/3\rfloor+2.
```

## 3. The region before a birth

Use $10N$ successive rows and inspect the first $N$ pair sums. A window of length $l+1$ is **born** at a step if the input positions are all active and the output positions are a run of a single extreme. Its source is the row just before that addition. Index widths by $g$, the number of gains so far. Write $l=u+10$, $u\ge1$ and $r=\lceil3u/7\rceil$.

Let the newborn window occupy columns $[i-l,i]$. At each earlier width $g-h$, $1\le h\le r$, mark the columns

```math
i-l+R_h\le j\le i-L_h.
```

No run of length $l+1$ can cover a marked column on the last row of that width. Otherwise its surviving interval would meet the all-active source, a contradiction. The inequality $7h+24\le3l$ ensures enough room for the motion estimate. The [same argument](../formal/CrowdShadow.lean) forbids two different source times from marking the same width and column. If the earlier source already produced such a run, it would obstruct the later birth. The [counting proof](../formal/CrowdSlots.lean) allows $rN$ extra cells before the initial width.

For a fixed source row, adjacent windows can share marked columns. Count one column per newborn window, then give the first window of each run another $l-L_h-R_h$ columns. At all $r$ earlier widths combined each first window gets at least $ru/2$ extra columns. This [triangular area](../formal/CrowdFees.lean) is essential to the exponent.

## 4. Count the sampled rows

Sample the row before each width gain. For each cell let $d$ be the length of the constant extreme run ending there, or zero for an active sum. Over the sampled rows count $H_l$ cells where $d\le l$, $B_l$ where $d=l+1$, and $U_l$ where no run of length $l+1$ covers the cell, including runs that extend past column $N-1$. As in the [earlier argument](decimal-crowds.md),

```math
H_{l+1}=H_l+B_l,\qquad U_l+lB_l\le H_l.
```

Count all newborn windows as $C_l$ and their first windows as $J_l$, using **every** step. A surviving window pulls back to the previous row with one extra column on growth. At least one window per long run is lost at each gain. The same argument for the start of a run compares thresholds $l$ and $l+1$. If $I_l$ counts the starts in the initial row, the [two inventories](../formal/CrowdBirths.lean) and the marks above give

```math
\begin{aligned}
B_l&\le N+C_l,\\
B_l&\le B_{l+1}+I_l+J_l,\qquad lI_l\le N,\\
r(2C_l+uJ_l)&\le 2(U_l+rN).
\end{aligned}
```

Eliminating $C_l,J_l,U_l$ and using $3u\le7r$ yields the [scale inequality](../formal/CrowdScale.lean).

```math
20u B_l+3u^2(B_l-B_{l+1})\le14H_l+15uN.
```

Subtract the first difference with the indicated coefficient. Put $Z_u=\max(0,7H_l-(u-1)B_l-15uN)$. The [resulting recurrence](../formal/CrowdCubic.lean) and its integer power bound are

```math
3u Z_{u+1}\le(3u+2)Z_u,\qquad 4Z_u^3\le(3u-1)^2 Z_1^3.
```

The second inequality follows by induction using $(a+3)a^2\le(a+1)^3$ at $a=3u-1$. No floating-point approximation enters this step.

## 5. From active columns to roots

Suppose every row through time $10N$ has at most $K$ active columns in the rectangle. There are $G\ge2N$ sampled rows, since every five additions gain at least one digit. The first column of every extreme run on a sampled row becomes active in the next row. Thus $H_{11}\le12GK$ and $Z_1\le84GK$.

A window of length $K+1$ cannot be born inside the rectangle. After $g$ gains, such a window must have right endpoint at least $g+K$, since it pulls back to the initial row. Summing the cleared columns gives $2H_K\ge2GN-N(N-1)$. With $u=K-10$ this [bounds the other end](../formal/DecimalSurge.lean) by $2Z_u\ge G(9N-15u)$. Substitution in the cubic bound contradicts the finer test.

Some row has at least $K+1$ active positions. Drop the first two positions. The [root construction](decimal-roots.md) takes at most two more steps before it supplies $2^{K-3}$ distinct nonpalindromic roots. Setting $N=25s^5$ and $K=\max(11,s^3)$ gives the simpler statement.

## 6. Reproduction

[C++](../scripts/decimal_surge.cpp) starts the potential at zero and raises the destination whenever an inequality fails. [Python](../scripts/decimal_surge.py) independently recomputes the transitions by place value, checks that the table matches Lean and counts the regions directly on six small orbits. [Lean and Nanoda](../results/decimal_surge_lean.json) checked 4,070 declarations and both rejected a deliberately altered proof.

```sh
xmake -b decimal_surge
python3 -I -B scripts/decimal_surge.py --native
python3 -B -m unittest tests.test_decimal_surge
python3 -I -B scripts/decimal_surge.py --lean
```
