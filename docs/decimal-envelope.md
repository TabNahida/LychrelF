# How many decimal roots can join by a given time?

**English** · [简体中文](decimal-envelope.zh-CN.md) · [Topic index](topics.md)

Every positive decimal orbit, continued through palindromes, has a term reached in one step by at least $2^{cD^\alpha}$ distinct nonpalindromic roots within **$4D$ additions** of any sufficiently large width $D$. Here $c>0$ is absolute, a root has no positive predecessor, and

```math
\alpha=\frac{\log(10/3)}{\log(1000/153)}\approx0.6413261985.
```

This sharpens the [25/39 bound](decimal-lifespan.md). The practical gain comes mainly from keeping the integer scales and counting an exact number of width gains. If any positive-time decimal Lychrel number exists, all the roots constructed on its orbit avoid palindromes even at time zero. **Existence in base ten remains open.**

## 1. Compare deadlines at the same width

Write $T$ for reverse-and-add and $x_t=T^t(x)$. Take $x>0$ of width at least $2N+2$. Each entry below is the [guaranteed exponent](../results/decimal_envelope.json) $q$. For some $t$ at most the indicated bound, $2^q$ different nonpalindromic roots $y$ of the same width as $x_t$ have $T(y)=x_{t+1}$. The last column uses $B=\lfloor(5N-2)/2\rfloor$.

| $N$ | 25/39, $10N+2$ | $4N+3$ | $8N+3$ | $10N+2$ |
|---:|---:|---:|---:|---:|
| $10^6$ | 578 | 742 | 962 | 971 |
| $10^9$ | 48,295 | 58,742 | 78,520 | 84,030 |
| $10^{10}$ | 211,307 | 262,684 | 346,895 | 362,083 |
| $10^{12}$ | 4,045,399 | 5,075,295 | 6,724,387 | 6,963,548 |
| $10^{20}$ | 543,458,481,989 | 689,248,259,596 | 907,730,064,373 | 944,512,664,929 |

These are lower bounds. At small widths also try the [square-root estimate](decimal-roots.md).

## 2. A test using integers alone

Choose integers $15\le K<N$, $B\ge0$ and $d\ge0$. Set

```math
\begin{aligned}
m_0&=K-10,\quad m_{i+1}=\max(5,\lfloor(3m_i+23)/10\rfloor),\\
A&=11BK+(m_0+\lfloor3m_0/7\rfloor)N.
\end{aligned}
```

If the following **strict** inequality holds, one can take $q=K-3$ and $t\le4B+3$.

```math
51^d(2BN+N-N^2)>2\cdot100^d\big(A+m_d(4B+1)K\big).
```

Once $m_d=5$, another iteration only makes the comparison harder. At fixed depth the right side is nondecreasing in $K$, so binary search finds the largest admissible $K$. For $N=10^{12}$, $B=2N$ and $K=6724390$, the [direct Lean check](../formal/DecimalEnvelope.lean) uses $d=11$ and $m_d=14$.

## 3. Why the test works

Stop at the first row with exactly $B$ width gains. Width increases by at most one per step. The [growth bound](../formal/SpatialClock.lean) gives $s\le4g(s)+4$, where $g(s)$ counts gains by time $s$. Hence $g(4B+1)\ge B$, so the stopping time is at most $4B+1$.

Suppose every row up to and including this one has at most $K$ active sums in its first $N$ pairs. A sum from 1 to 17 is active. As in the [run argument](decimal-lifespan.md), let $C_i$ count windows of length $11+i$ changing from all active to all zero or all eighteen. Let $F(j)=\sum_{i<j}C_i$. There are at most $K$ births at each length per step. The [clearing inequality](../formal/CrowdGains.lean) and the [inventory of runs](../formal/DecimalRenewal.lean) give

```math
2BN+N\le N^2+2(F(m_0)+A),\qquad F(j)\le j(4B+1)K.
```

For $5\le j\le m_0$ the additive error in [the matching bound](../formal/CrowdMatch.lean) is at most $49A$. Moving the same $A$ inside both parentheses gives the [exact iteration](../formal/CrowdEnvelope.lean)

```math
51^d(F(m_0)+A)\le100^d(F(m_d)+A).
```

The test contradicts these inequalities. Hence one row has more than $K$ active pairs. [Constructing the roots](decimal-roots.md) takes at most two further steps.

## 4. From integer scales to the exponent

For $B=2N$ the following two inequalities suffice.

```math
3^d K\le5\cdot10^d,\qquad
70\cdot100^d K\le51^d N.
```

Indeed $10^d(m_d-5)\le3^d(m_0-5)$, so $m_d\le10$. Now $A\le24NK$ and $m_d(8N+1)K\le81NK$. The extra $+N$ on the left of the strict test handles equality. These implications and the grid of integer parameters are the part proved in Lean.

For the real exponent, set $N=\lfloor(D-2)/2\rfloor$. Choose the largest $d$ with $350(1000/153)^d\le N$ and take $K=\lfloor5(10/3)^d\rfloor$. For all sufficiently large $D$ the two conditions hold and $15\le K<N$. Maximality gives $N<350(1000/153)^{d+1}$, so $K-3\ge cD^\alpha$ for some $c>0$, and $8N+3\le4D$. This logarithmic comparison is a paper deduction from the integer theorem.

## 5. Uniform time intervals, with no minimum starting width

An index $t$ designates the family at $x_t$. The shared image is $x_{t+1}$. For **every** positive seed and every starting time $s$, the [window theorem](../formal/DecimalWindows.lean) gives such a $t$ in $[s,s+L)$ with exponent $q=K-3$ if the integer test holds and

```math
L=8N+4B+9.
```

Indeed at most $8N+5$ steps suffice for the first $2N+1$ gains from $x_s$. The resulting width is at least $2N+2$. Use Section 2 there. With $B=2N$, this also gives an exponent of at least $c' L^\alpha$ in every sufficiently long interval, by taking $N=\lfloor(L-9)/16\rfloor$. Families from disjoint intervals are disjoint because the positive orbit is strictly increasing and each root has a single image.

The earlier [square-root result](decimal-roots.md) also gives a uniform guarantee. Put $S=(q+3)^2+1$. From a width $w$ use target width $w+r$, with $r\ge S$ and $w+r\ge2S+2$. The selected width is at most $w+r+2$, so the time needed is at most $4r+12$. Taking $r=2S+1$ gives $L=8(q+3)^2+25$ for arbitrary seeds. The table compares lower bounds for $q$ at the same interval length.

| $L$ | Square root | Integer recurrence |
|---:|---:|---:|
| 1,000,000 | **350** | 160 |
| 75,000,000 | **3,058** | 2,577 |
| 150,000,000 | **4,327** | 4,075 |
| 500,000,000 | 7,902 | **8,771** |
| 1,000,000,000 | 11,177 | **13,562** |
| $10^{12}$ | 353,550 | **1,156,295** |

For the last column set $U=\lfloor(L-9)/4\rfloor$ and $B=U-2N$. Whenever the test can hold for a given $N$ it improves with $B$, since the slack is linear in $B$ with negative constant term. At fixed $K,d$ the slack is now a concave quadratic in $N$ with leading coefficient $-5\cdot51^d$. Check the two integers around its vertex, clipped to $[K+1,\lfloor U/2\rfloor]$. This optimizes the stated test. No claim of optimality for the orbit itself follows.

### A finite consequence for 196

After one million steps there are at least 249,004 digits even from the growth bound alone. Take $q=496$ and $r=S=249002$. Each interval of 996,021 indices supplies at least $2^{496}$ distinct nonpalindromic roots. Use 74 consecutive intervals beginning at step 1,000,000. The last possible index is 74,705,553.

The [finite computation](decimal-chain.md) excludes palindromes through 150,000,000 additions from 196. Each chosen root at $t$ follows the original orbit from $t+1$. Hence **all $74\cdot2^{496}$ roots avoid palindromes from step zero through step 75,294,447**. Lean proves this implication in `families74`, with the finite avoidance of the original orbit as a hypothesis. It does not replay those additions.

## 6. Reproduction

[Python](../scripts/decimal_envelope.py) checks six exact trajectories and fourteen scales, and solves the test independently for the least gain budget. The [unit tests](../tests/test_decimal_envelope.py) use rational comparisons and exhaustive small cases. The [proof report](../results/decimal_envelope_lean.json) records both kernels and the rejection of an altered proof.

```sh
python3 -I -B scripts/decimal_envelope.py
python3 -B -m unittest tests.test_decimal_envelope
python3 -I -B scripts/decimal_envelope.py --lean
```
