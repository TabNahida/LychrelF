# A five-eighths exponent for roots joining any decimal orbit

**English** · [简体中文](decimal-renewal.zh-CN.md) · [Topic index](topics.md)

Starting from any positive integer of sufficiently large decimal width $D$, within $5D$ additions **at least $2^{cD^{5/8}}$ different nonpalindromic roots enter the same term in one step**, for an absolute $c>0$. A root has no positive predecessor. The count concerns sources of a common tail. It gives no lower bound on the number of different infinite tails.

The improvement over [three fifths](decimal-surge.md) comes from counting how long a run can still last. A short run may already rule out the birth of a longer one nearby.

Varying the minimum window length gives [12/19](decimal-radii.md). Matching surviving runs to earlier marks gives [25/39](decimal-lifespan.md).

## 1. Exact integer test

Write $T$ for decimal reverse-and-add, $x_t=T^t(x)$ and $w$ for the number of digits. Continue through palindromes. Suppose $x>0$, $w(x)\ge 2N+2$, $14\le K\le N$ and

```math
(128K)^5(K-13)^3 < (3N)^5.
```

Then for some $t\le 10N+2$ there are at least $2^{K-3}$ different nonpalindromic roots $y$ of width $w(x_t)$ with $T(y)=x_{t+1}$. For the simpler [power bound](../formal/DecimalRenewal.lean), take $N=43s^8$, $K=s^5$, $s\ge2$. Every positive orbit eventually reaches every larger width. If $x$ avoids palindromes from time one, all these roots avoid them from time zero. The existence of such an $x$ in decimal remains open.

Here are the guaranteed exponents of two, [evaluated with integers](../results/decimal_renewal.json). At a given width take the strongest applicable test.

| $N$ | [Square root](decimal-roots.md) | Three fifths | Five eighths |
|---:|---:|---:|---:|
| $10^6$ | 1,411 | 585 | 540 |
| $10^9$ | 44,718 | 36,891 | 40,384 |
| $10^{10}$ | 141,418 | 146,865 | 170,293 |
| $10^{12}$ | 1,414,210 | 2,327,676 | 3,028,271 |
| $10^{20}$ | 14,142,135,620 | 146,866,732,365 | 302,826,971,412 |

## 2. What a surviving run rules out

Inspect the first $N$ opposite pairs from the outside during $10N$ additions. A sum in $[1,17]$ is active. A run consists entirely of zeros or entirely of eighteens in the sum sequence. Let $G$ count the width gains. Sample the input row just before each gain. Let $H$ count sampled cells with at most ten consecutive equal extreme sums ending there, including active cells. Assume every row, including the final one, has at most $K$ active cells in this range. Then $G\ge2N$ and $H\le11GK$ by the [growth and run estimates](../formal/CrowdGains.lean).

At scale $k$ count the windows of length $11+k$ that change from all active to a run. Write $C_k$ for their total over all steps, $J_k$ for those that start at the beginning of a run. Extending a newborn window one place to the left is possible precisely when it is not first. The preceding position must then have been active too, by the backwards rule for runs. Hence $J_k=C_k-C_{k+1}$. Set

```math
F(k)=\sum_{i<k}C_i,\qquad R_k=\lceil3k/7\rceil,\qquad R=R_k.
```

A birth ending at column $b$ marks cells in the preceding $R$ widths. At distance $h$ in width, mark columns from $b-10-k+\lfloor 2h/3\rfloor+2$ through $b-\lfloor 5h/3\rfloor-5$. Within each scale count each marked cell once, even for overlapping windows of the same birth row. The [marking argument](../formal/CrowdFees.lean) gives $2S\ge R(2C_k+kJ_k)$ for the number $S$ of marks, including at most $RN$ before the starting width.

A mark on a sampled row cannot have length above $10+k$. More strongly, suppose its length is $11+i$ with $i<k$. **Its run cannot survive in the sense below for another $R-R_i$ gains.** Track the cell at offset $10+i$ from the start as long as this offset still exists. The [motion estimate](../formal/CrowdReach.lean) bounds its rightward displacement after $a$ gains by $\lfloor5a/3\rfloor+5$. If the run survives until the birth source or through the required gains, at most $R_i$ gains remain before the source. The [surviving interval](../formal/CrowdSurvival.lean) then overlaps that all-active source, a contradiction.

For a precise count put $r=10+i$, $d=R-R_i$. At each time let $P$ sum over $0\le j<d$ the cells of length $r+1+j$ whose run, measured at offset $r$, can still last through $j$ gains. The [one-step balance](../formal/CrowdBalance.lean) traces survivors one row back. Growth shifts the index by one, the top level cannot be marked, and fresh starts enter at the bottom scales. Denote single-step birth counts by $c_i$ and the number of marked cells of length $11+i$ on the input row by $b_i$. With growth bit $e$ one gets

```math
P_{\mathrm{next}}+e b_i+c_{i+d}\le P_{\mathrm{now}}+c_i.
```

Initially $P\le N$ because the lengths are disjoint. Summing in time bounds the cost at level $i$ by $N+C_i-C_{i+d}$. The subtraction is the gain over the earlier count. [Partitioning the marks](../formal/CrowdAllocation.lean) gives

```math
S\le RN+H+\sum_{i<k}\left(N+C_i-C_{R+\lfloor4i/7\rfloor}\right).
```

## 3. Where five eighths comes from

Because $C_i$ decreases, four copies of the subtracted sum dominate seven copies of $F(k)-F(R)$. Indeed $7(k-R)\le4k$ and $\lfloor4\lfloor j/4\rfloor/7\rfloor\le\lfloor j/7\rfloor$. Combine the upper and lower bounds on $S$ with $Y(k)=F(k)+12GK$. For $k<K-10$ the [scaled recurrence](../formal/CrowdRatio.lean) is

```math
12kC_k+6k^2J_k+21Y(k)\le49Y(R_k).
```

Maximize $Y(j)^5/(j-3)^3$ for $4\le j\le K-10$. If $j\ge9$, write $u=j-3$, $k=j-1$. Both neighbors are bounded by the maximum, even at the right endpoint because $C_{K-10}=0$. For $u\ge6$ the [integer inequalities](../formal/CrowdFifth.lean)

```math
(100u^2\pm60u-11)^5\ge100^5u^7(u\pm1)^3
```

give $100uC_k\ge60Y(j)$ and $100u^2J_k\ge22Y(j)$. The maximum also gives $1000Y(R_k)\le602Y(j)$ since $7(R_k-3)\le3u$. Replace $Y(k)$ by $Y(j)-C_k$ in the recurrence. Its left side is at least $29.52Y(j)$ and its right side at most $29.498Y(j)$. Thus [every maximum lies between four and eight](../formal/CrowdMaximum.lean).

At those small scales $Y(j)\le(12+5j)GK$. The maximum bound and the [clearing estimate](../formal/DecimalRenewal.lean) now give

```math
(3GN)^5\le 4^5Y(K-10)^5\le(128GK)^5(K-13)^3.
```

This contradicts the test. Some row has more than $K$ active cells. The [root construction](decimal-roots.md) takes at most two more additions to produce the stated family.

## 4. Verification

[Python](../scripts/decimal_renewal.py) counts the marks on small orbits and expands the two polynomials independently. [Lean and Nanoda](../results/decimal_renewal_lean.json) checked 4,300 declarations, including the inherited motion certificate. Both rejected a deliberately altered proof.

```sh
python3 -I -B scripts/decimal_renewal.py
python3 -B -m unittest tests.test_decimal_renewal
python3 -I -B scripts/decimal_renewal.py --lean
```
