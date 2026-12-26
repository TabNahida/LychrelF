# A growth bound for every trajectory in infinitely many bases

**English** · [简体中文](two-pair-growth.zh-CN.md) · [Topic index](topics.md)

## 1. A finite-time inequality

Let $\ell_b(n)$ denote the length of the usual base-$`b`$ numeral.
Continue ordinary reverse-and-add $T_b$ even at palindromes. For
$r\ge1$ define
```math
N=2^r,\qquad K=N^2,\qquad P=8N^3=2^{3r+3}.
```
**Theorem.** In every integer base
```math
\boxed{P-4K<b\le P-3K}
```
and for every $`n>0`$ with at least four digits, at every time $t\ge0$,
```math
t\le (2r+3)\big(\ell_b(T_b^t n)-\ell_b(n)\big)+4r+3. \qquad\text{(1)}
```
For an arbitrary positive starting integer we also have
```math
t\le (2r+3)\ell_b(T_b^t n)+4r+3+\max(0,b^3-n). \qquad\text{(2)}
```
Consequently
```math
\liminf_{t\to\infty}\frac{\ell_b(T_b^t n)}t\ge\frac1{2r+3}.
```
There are $K$ bases at each $r$. The earlier [one-pair lower
bound](universal-exterior-growth.md) is $1/(3r+3)$ throughout this
range. The ratio of the bounds tends to $3/2$. No convergence or
attainment assumption is needed.

| $r$ | Bases | Earlier bound | Two pairs |
| ---: | ---: | ---: | ---: |
| 1 | 49 through 52 | 1/6 | 1/5 |
| 2 | 449 through 464 | 1/9 | 1/7 |
| 3 | 3,841 through 3,904 | 1/12 | 1/9 |
| 4 | 31,745 through 32,000 | 1/15 | 1/11 |

For any positive-growth fixed-boundary return of period $p$ and
total digit growth $g$ in this band, repeating the return in (1)
gives $p\le(2r+3)g$. The result is about length growth. It does
not assert palindrome avoidance or existence of a returning family.

The [Lean proof](../formal/EndpointGrowth.lean) uses the original
[integer definitions](../formal/CodedLychrel.lean). Its two main
theorems `EndpointGrowth.length_growth` and `EndpointGrowth.all_positive`
give (1) and (2). The asymptotic consequences above follow by dividing
the inequalities by time. The finite graph computations in the
[companion study](growth-means.md) are independent of this theorem.

## 2. The two outer pairs

Let $s$ be the sum of the outermost digits and $q$ the sum of the
next inward pair. Write $H$ for the bit received from the inside
by the second high column, and $h=\lfloor(q+H)/b\rfloor$.

At an ordinary step, $`s+h<b`$, the outer low column has no carry.
Thus
```math
s'=2s+h,\qquad q'=(q\bmod b)+(q+H-bh). \qquad\text{(3)}
```
At an overflow the successor first sum $a$ equals $s+1-b$ when
$s\ge b$, or $b$ at the exceptional overflow $s=b-1,h=1$. The new
second high digit is $s+h-b\le a$, so the new second sum is strictly
less than $b+a$. Call this pair of sums a reset. We use only
```math
1\le a\le b,\quad q_{\mathrm{reset}}<b+a,\quad
s<2b,\quad (s+1=b+a\ \text{or}\ (s,a)=(b-1,b)). \qquad\text{(4)}
```

The following consequences of (3) explain the use of the second pair.

* If $`q<s`$, the bit $h$ must be zero and $`q'\le2q+1<s'`$. All
  subsequent ordinary steps have zero bits.
* If $q+s+1\ge2b$, then $q\ge b$ and $h=1$. Since
  $q'\ge 2q-2b$ we have $q'+s'+1\ge2b$. All subsequent ordinary
  steps have one bits.
* At $q=b-1$ a one leaves $q'=b-1$. A zero sends $q'$ to
  $2b-2$ and enters the preceding large-sum range. Thus, in a gap
  of ordinary steps starting with $q=b-1$, the string of $h$ bits
  contains at most one zero.

These arguments include the innermost adjacent pair when the total
length is four. In particular they do not presume the bit $H$ is
independent of the input digits.

## 3. A small reset must be followed by a large one

Start immediately after an overflow at sums $a,q$, and suppose $`a<N`$.
Let $m$ ordinary steps lead to first sum $S$, and let $c$ be the next
reset value. We claim $c\ge K$. If instead $`c<K`$, the exceptional
case of (4) is impossible, and $S=b+c-1$ satisfies
```math
P-4K<S,\qquad S+1+2K<P. \qquad\text{(5)}
```
As each ordinary step appends the bit $h$ in binary,
```math
a2^m\le S <(a+1)2^m.
```
Here $2^m\ge8K$. Indeed, otherwise $2^m\le4K$, giving
$`S<4KN\le P-4K`$. Also $2^m\le P$, hence $2^m$ divides $P$.
Equations (5) place $S$ in the last interval of length $2^m$
below $P$. Thus $P=(a+1)2^m$, and the first appended bit must
be one because $`S>P-4K\ge P-2^{m-1}`$.

If $q\ge b$, (4) gives $`q'\le2(a-1)+1<2a+1=s'`$.
All further bits are zero, so $S=P-2^{m-1}$, a contradiction.
If $`q<b-1`$, the first bit cannot be one. The remaining case is
$q=b-1$, with at most one zero bit. Consequently $P-S-1$
is zero or a power of two. But (5) places it strictly between
$2K$ and $4K$, which are consecutive powers of two. This proves
the claim. The strict left endpoint in the theorem matters to
this argument.

## 4. Charging the gaps between overflows

Give a reset $a$ the credit
```math
F(a)=\begin{cases}
 0 & a<K,\\
 r & K\le a<2K,\\
 r+1 & 2K\le a.
\end{cases}
```
If $a\ge2^k$, then $2^{m+k}\le S$. Since $`S<2P`$, and $S\ge P$
requires $c\ge2K$, this gives
```math
m+1+k\le 3r+3+\mathbf1_{c\ge2K}.
```
For $`a<N`$ choose $k=0$ and use $F(c)\ge r+\mathbf1_{c\ge2K}$
from Section 3. In the other three ranges $`[N,K),[K,2K),[2K,\infty)`$
choose $k=r,2r,2r+1$, respectively. In each case
```math
m+1+F(a)\le 2r+3+F(c). \qquad\text{(6)}
```
This telescopes over all complete gaps.

A last unfinished gap with $m$ ordinary steps has $m+F(a)\le3r+3$.
Indeed its final first sum is below $2P$, and $a\ge K$ gives
$m+2r\le3r+3$. For an arbitrary starting numeral the first gap
may start without the second-sum bound in (4). Use the estimate
with $k=0$ and $F(c)\ge\mathbf1_{c\ge2K}$. It costs at most $r$
more than (6) with zero initial credit. This proves (1), also when
there is no overflow. Ordinary addition strictly increases any
positive input. Starting below four digits costs at most $b^3-n$
steps to reach four digits, giving (2).

## 5. Checking the proof

~~~sh
python3 -B scripts/verify_growth_export.py --keep build/growth-export
~~~

The [verification driver](../scripts/verify_growth_export.py) uses
the installed Lean 4.35.0 toolchain and an isolated temporary directory.
It compiles `CodedLychrel` and `EndpointGrowth`, replays both modules,
exports the five listed results and checks the export with both the
Lean kernel and Nanoda. It also checks rejection of a damaged proof and
of a permission list missing `Quot.sound`. The [report](../results/growth_export.json)
gives the targets, axiom list, source hashes and export hash.
