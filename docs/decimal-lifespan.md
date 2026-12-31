# How the lifetime of a decimal run gives an exponent of 25/39

**English** · [简体中文](decimal-lifespan.zh-CN.md) · [Topic index](topics.md)

**Every sufficiently wide decimal orbit receives at least $2^{cD^{25/39}}$ distinct nonpalindromic roots at a single step within the next $5D$ additions.** Here $D$ is the current number of digits, $c>0$ is absolute, and a root has no positive predecessor. The orbit starts from any positive integer and continues through palindromes.

The key observation concerns a run of identical extreme sums. A run that survives long enough to contribute to a later count also rules out certain earlier configurations. Matching the two counts gives a recursion at **one smaller scale**, about three tenths of the original.

[Keeping the integer scales](decimal-envelope.md) raises the exponent again and gives bounds on every sufficiently long time interval.

## 1. Which family is guaranteed?

Write $T$ for decimal reverse-and-add and $x_t=T^t(x)$. Take $x>0$ of width at least $2N+2$ and $15\le K<N$. The [integer test](../formal/DecimalLifespan.lean) is

```math
(148K)^{25}(K-14)^{14} < (3N)^{25}.
```

Then at some $t\le10N+2$ at least $2^{K-3}$ distinct nonpalindromic roots $y$ have the same width as $x_t$ and satisfy $T(y)=x_{t+1}$. In particular take $K=s^{25}$ and $N=50s^{39}$ for any integer $s\ge2$. If $x$ avoids palindromes at every positive time, these roots avoid them from time zero. They share a tail. The existence of a decimal Lychrel number remains open.

The table gives the [guaranteed exponent of two](../results/decimal_lifespan.json) at width $2N+2$. At smaller widths the [square-root test](decimal-roots.md) can still give more roots.

| $N$ | [5/8](decimal-renewal.md) | [12/19](decimal-radii.md) | **25/39** |
|---:|---:|---:|---:|
| $10^6$ | 540 | 577 | 578 |
| $10^9$ | 40,384 | 45,154 | 48,295 |
| $10^{10}$ | 170,293 | 193,314 | 211,307 |
| $10^{12}$ | 3,028,271 | 3,543,381 | 4,045,399 |
| $10^{20}$ | 302,826,971,412 | 399,990,091,040 | 543,458,481,989 |

## 2. Follow each contribution back to its birth

Inspect the first $N$ opposite digit pairs on rows $0,\ldots,10N$. A sum from 1 to 17 is active. A run is a maximal block of zeros or of eighteens in the sums. A window is born when all its positions are active on the input row and form a constant extreme block on the output row. Count overlapping windows. Let $C_i$ count births of length $11+i$ over all steps, and $J_i=C_i-C_{i+1}$ the births starting a run. Put $F(k)=\sum_{i<k}C_i$.

Assume every row has at most $K$ active columns. Sample the input row before each width gain, with $G$ samples. The [growth and run estimates](decimal-renewal.md) give $G\ge2N$. At most $H\le11GK$ sampled cells have fewer than eleven equal extreme sums ending there. Fix $5\le k\le K-10$ and use

```math
R=\lfloor3k/7\rfloor,\qquad d_r=\lceil3r/7\rceil,\qquad
w_h=\lfloor5h/3\rfloor+5,\qquad e_h=\lfloor2h/3\rfloor+2.
```

A birth at columns $[a,b]$ can mark $[a+e_h,b-w_h]$ on the sampled row $h$ widths before its **input** row, for $1\le h\le R$. Count each cell once. Include up to $RN$ cells before the initial width. The earlier [survival argument](../formal/CrowdSurvival.lean) bounds the run length ending at any marked sample by $10+\lfloor7R/3\rfloor$.

Trace a marked cell of length $11+r$ back one row. If the run already existed, the offset increases by one on a gain. If it is new, the trace stops at the first window of length $11+r+j$, where $j$ is the number of gains traced back. A run that can still last $R-d_r$ gains at offset $10+r$ cannot be marked. The [one-step count](../formal/CrowdTrace.lean) therefore charges at most $N$ initial cells per offset and one unit for each of the following triples.

* Choose a new run, truncated to the first $N$ columns. Write its start as $a$ and its length as $11+L$.
* Choose $0\le r<k$ and $0\le j<R-d_r$ with $r+j\le L$.
* From the output row, the offset $10+r$ can persist for $j$ gains. The test permits a witness on every intermediate row, subject to the [motion estimate](../formal/CrowdReach.lean).

Let $A$ count these triples and $S$ count the chosen marks below. Thus $S\le RN+H+kN+A$.

## 3. Match the future count to the past

For every birth of length $11+k$ and each distance $h$, first use its rightmost possible mark $b-w_h$. These give $R C_k$ marks. For a triple use the following distance and column whenever $L\ge c_j$.

```math
\begin{aligned}
c_j&=\max(0,k-3-\lfloor7j/3\rfloor),\qquad h=R-d_r-j,\\
p_h&=\begin{cases}4&h=1,\\e_h&h>1,\end{cases}
\qquad i=a+r+p_h .
\end{aligned}
```

The [two margin inequalities](../formal/CrowdPlacement.lean) are $r+p_h+w_h\le10+c_j$ and $r+p_h+w_h<10+k$. Thus the mark is inside the available interval and strictly to the left of the first group of marks from this run. Overlapping first windows belong to the same run. At fixed $h$, the column then determines $r$ and hence $j$.

Why can different input times never use the same cell? From the earlier input to the later one there are at most $R-h=j+d_r$ gains. The witness covers the first $j$ gains or reaches the later input already. Its surviving block covers the remaining $d_r$ gains. The [distance calculation](../formal/CrowdDisjoint.lean) shows that the block intersects the later all-active source, an impossibility. The extra two columns in $p_1$ account for the initial displacement allowance.

For each $j<k$ let $M_j$ count all choices of a new run and $r<k$ with $r+j\le L<c_j$, even without a persistence witness. The [matching](../formal/CrowdBook.lean) and [packing](../formal/CrowdMatch.lean) give

```math
R C_k+A\le S+\sum_{j<k}M_j,\qquad
R C_k\le H+(k+R)N+\sum_{j<k}M_j.
```

## 4. Where 51 and 100 come from

Any integer $m$ with $\max(j,c_j)\le m\le k$ gives a [bound for the unmatched choices](../formal/CrowdOffsets.lean). Each run reaching level $m$ removes one choice at each smaller offset.

```math
M_j+(m-j)J_m+C_m\le C_j.
```

Set $b=\lfloor(3k+23)/10\rfloor$. Then $M_j=0$ for $j\ge b$. For $0\le z<3(k-b)$ put $j=\lfloor z/7\rfloor$ and $m=k-1-\lfloor z/3\rfloor$. The choices are valid and $7(m-j)\ge10(m+1-b)$. Each $m$ occurs three times, each $j$ at most seven times. Fill unused copies with $M_j\le C_j$. [Summation](../formal/CrowdShares.lean) uses

```math
\sum_{m=b}^{k-1}(m+1-b)J_m=F(k)-F(b)-(k-b)C_k .
```

Since $30(k-b)\le49R$, this gives

```math
49\sum_{j<k}M_j+51F(k)\le100F(b)+49R C_k .
```

Substitute the matching bound. Both the $R C_k$ terms and the number of persistent triples disappear. With $Y(k)=F(k)+12GK$ we obtain

```math
51Y(k)\le100Y(b).
```

## 5. The exponent and its verification

For $k\ge9$, $5\le b<k$ and $10(b-4)\le3(k-4)$. Since $100^{25}3^{14}<51^{25}10^{14}$, [induction](../formal/CrowdPower.lean) from $5\le k\le8$ gives

```math
Y(k)^{25}\le(37GK)^{25}(k-4)^{14}.
```

At $k=K-10$ the [clearing estimate](../formal/DecimalRenewal.lean) gives $3GN\le4Y(K-10)$, contradicting the test in Section 1. Therefore some row has more than $K$ active pairs. [Constructing the roots](decimal-roots.md) takes at most two additional steps.

[Python](../scripts/decimal_lifespan.py) follows actual decimal integers and checks the matching on eight examples. It permits every displacement within the bound, which can overcount persistent triples. The all-width proof and the rejection test for an altered proof are recorded in the [two-kernel report](../results/decimal_lifespan_lean.json).

```sh
python3 -I -B scripts/decimal_lifespan.py
python3 -B -m unittest tests.test_decimal_lifespan
python3 -I -B scripts/decimal_lifespan.py --lean
```
