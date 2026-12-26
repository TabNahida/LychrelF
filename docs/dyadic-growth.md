# Digit growth in a positive proportion of bases

**English** · [简体中文](dyadic-growth.zh-CN.md) · [Topic index](topics.md)

## 1. A parameter choice from the base

Use ordinary reverse-and-add $T_b$ and write $\ell_b(n)$ for digit
length. Continue past any palindrome. Fix $D\ge5$ and
$`2^{D-1}\le b<2^D`$. Put $P=2^D$ and $d=P-b$. Write
```math
2^j\le d<2^{j+1},\qquad i=D-j-2.
```
Assume $i\ge1$ and $d\ge2^j+2$. Set
```math
m=\min\big\{2i,\lfloor\log_2(d-2^j)\rfloor\big\}.
```

**Theorem.** On every trajectory from a positive integer,
```math
\liminf_{t\to\infty} \frac{\ell_b(T_b^t n)}{t}
      \ \ge\ \frac{2}{2D-m}.
```
This improves the one-pair bound $1/D$ for every base in the stated
range. For example, bases 25 and 26 give $2/9$ in place of $1/5$.
The following finite forms also hold for any integer $m\ge1$ satisfying
$m\le2i$ and $2^m\le d-2^j$.

* With at least four initial digits and $`G_t=\ell_b(T_b^t n)-\ell_b(n)`$,

  $$2t\le(2D-m)G_t+2D+m.$$

* For every $`n>0`$,

  $$2t\le(2D-m)\ell_b(T_b^t n)+2D+m+2\max(0,b^3-n).$$

For a fixed-boundary return with period $p$ and length increment $g$,
repeat it arbitrarily often to obtain $2p\le(2D-m)g$. No return or
avoidance of palindromes is assumed for the theorem.

The [Lean proof](../formal/DyadicGrowth.lean) takes $i,j,m$ as input
and uses $D=i+j+2$. The [arithmetic statement](../formal/Ordinary.lean)
`Ordinary.growth` measures width by repeated division and uses an
accumulator for reversal. Division by $2D-m$ and passage to the limit
are ordinary consequences of the finite form.

## 2. Extent of the improvement

In the block of $2^{D-1}$ bases the admissible distances $d$ are
the disjoint intervals
```math
[2^j+2,\,2^{j+1}-1],\qquad 2\le j\le D-3.
```
There are exactly
```math
\sum_{j=2}^{D-3}(2^j-2)=2^{D-2}-2D+4
```
such bases. Their proportion in each complete block tends to $1/2$.
This is a block proportion. In the initial interval up to a varying
cutoff the proportion oscillates. Up through $P-1$ the cumulative
count is $P/2+O(D^2)$. In the current block all improvements are
above $3P/4$. There are only $O(D)$ missed bases between that point
and $P$. Hence the lower and upper natural densities are $1/3$ and
$1/2$. This counts bases covered by this formula alone.

| $D$ | Bases covered | Largest $m$ | One interval with this $m$ | Rate there |
| ---: | ---: | ---: | --- | ---: |
| 5 | 2 | 1 | 25 to 26 | $2/9$ |
| 6 | 8 | 2 | 49 to 52 | $1/5$ |
| 7 | 22 | 2 | 97 to 108 | $1/6$ |
| 8 | 52 | 3 | 225 to 232 | $2/13$ |
| 9 | 114 | 4 | 449 to 464 | $1/7$ |
| 12 | 1,004 | 6 | 3,841 to 3,904 | $1/9$ |

The [earlier band](two-pair-growth.md) is exactly the special choice
$i=r$, $j=2r+1$, $m=2r$. The rate and finite constants coincide.
`DyadicGrowth.prior_band` verifies this substitution. For a fixed
$D$ the largest possible $m$ is $\lfloor 2(D-3)/3\rfloor$, since
$m\le 2i$ and $`m<j`$. Conversely, take $i=\lceil m/2\rceil$ and
$j=D-i-2$, so $j\ge m+1$ and the interval is nonempty.

## 3. Why a short reset costs time later

Let $s,q$ be the two outer pair sums. Use the
[two-pair equations](two-pair-growth.md#2-the-two-outer-pairs).
A reset means the state immediately after an overflow. The first
sum $a$ at a reset satisfies $1\le a\le b$ and $`q<b+a`$.
Let $t$ ordinary steps lead to sum $S$ just before the following
overflow, whose reset has first sum $c$.

**Key implication.** If $`a<2^i`$, then $c\ge2^m$. Suppose instead
$`c<2^m`$. The exceptional overflow giving $c=b$ is impossible.
Since $S=b+c-1$, the interval hypotheses give
```math
P-2^{j+1}<S,\qquad S+1+2^j<P. \qquad\text{(1)}
```
Each ordinary step appends a bit in binary, hence
$`a2^t\le S<(a+1)2^t`$. If $t\le j+1$ this would give
$`S<2^{i+j+1}=P/2`$, impossible. We have $t\ge j+2$ and $`2^t\le S<P`$.
Thus $2^t$ divides $P$, and (1) forces $P=(a+1)2^t$. The first
appended bit must be one as $`S>P-2^{t-1}`$.

* At $`q<b-1`$ this bit is unavailable.
* At $q\ge b$ the new second sum is at most $2(a-1)+1$, less
  than the new first sum $2a+1$. All further bits are zero, giving
  $S=P-2^{t-1}$.
* At $q=b-1$ the bits contain at most one zero. Therefore $P-S-1$
  is zero or a power of two. By (1) it lies strictly between
  $2^j$ and $2^{j+1}$.

All three cases contradict the assumption. The endpoint exclusions
are important. For instance $d=2^j+1$ can give $P-S-1=2^j$ at $c=1$.

## 4. An integer potential

If $a\ge 2^k$, then $`2^{t+k}\le S<2P`$. If $S\ge P$ the next
reset $c$ is at least $2^{m+1}$, since $d\ge2^j+2^m$ with $`j>m`$.
Consequently
```math
t+1+k\le D+\mathbf1_{c\ge2^{m+1}}.
```
Use the doubled credit
```math
F(a)=m\,\mathbf1_{a\ge2^m}+2\,\mathbf1_{a\ge2^{m+1}}.
```
We claim
```math
2(t+1)+F(a)\le2D-m+F(c). \qquad\text{(2)}
```

For $a\ge2^{m+1}$ take $k=m+1$. For $`2^m\le a<2^{m+1}`$
take $k=m$. In the remaining range $F(a)=0$. When $a\ge2^i$
take $k=i$ and use $2i\ge m$. Otherwise take $k=0$ and apply
the key implication to give $F(c)\ge m+2\mathbf1_{c\ge2^{m+1}}$.
Doubling the credits allows odd $m$.

The final unfinished gap satisfies $2t+F(a)\le2D$ by the same
choices of $k$ and the bound $`S<2P`$. The initial word may lack
the reset condition $`q<b+a`$. With zero initial credit use $k=0$
and add $m$ once to the right side of (2). Summing proves the
first bound. Shorter positive words strictly increase until reaching
four digits, at a cost of at most $\max(0,b^3-n)$ steps, giving
the other bound.

See [verification and exact orbit counts](formal-suite.md) for the
combined proof export, checker commands and limits.
