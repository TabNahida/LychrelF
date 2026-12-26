# Counting the difference between the two conventions at any cutoff

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

This local supplement uses the exact single-base formula in
`docs/ancestor-counts.md` in both inner archives. It extends the
dyadic mean to arbitrary upper limits. The arguments on this page
are mathematical derivations outside the Lean exports.

## What is being counted?

Take $`A_b=[1,0,b-1,b-2,b-1,0,0]_b`$. Include every positive integer
that eventually reaches this target, allowing passage through
palindromes. Let $G_b$ be the number of palindromic inputs with **no**
palindrome in steps 1 through arrival inclusive. Their incoming paths
pass the positive-time test and fail the time-zero test. If $A_b$ later
reaches any palindrome, none of these inputs is Lychrel. For example
$G_{10}=1$ counts 27972, whose next palindrome occurs at time 13.

For $B\ge2$ put $`S(B)=\sum_{b=2}^B G_b`$. Write $L=\lfloor\log_2 B\rfloor$,
$L'=\lfloor\log_2(B+1)\rfloor$, $H=\lfloor(B+1)/4\rfloor$, and
$s_2(H)$ for the number of ones in the binary expansion of $H$.
Set $D(n)=\sum_{i=1}^n\lfloor n/i\rfloor$ for $n\ge0$ and
$F(n)=D(n)-D(\lfloor n/2\rfloor)-n$. Define
```math
R(B)=\#\{a\mid L:\ j=L/a\text{ odd},\ j\ge3,\;
 2^a(2^{L+1}+1-B)\le B+1\}.
```

Then the exact formula is
```math
\begin{aligned}
S(B)={}&\lfloor B/2\rfloor-L+
 5\lfloor(B+3)/8\rfloor+10\lfloor(B-1)/8\rfloor\\
 &+7H-s_2(H)-3(L'-1)-[B\ge3]-F(L-1)-R(B).
\end{aligned}
```

### Proof

* Among the even bases only powers of two contribute zero. All others
  contribute one. The classes 5 and 1 modulo 8 contribute respectively
  five and ten per base, excluding the integer one.
* For $b=4i-1$, put $b+1=2^k t$ with $t$ odd. The generic contribution
  $k+4=6+\nu_2(i)$ sums to $7H-s_2(H)$, since counting the multiples
  of successive powers of two gives
  $`\sum_{r\ge1}\lfloor H/2^r\rfloor=H-s_2(H)`$.
  At $t=1$ subtract three, and subtract one more at $b=3$.
* At $`t>1`$ the remaining correction is one precisely if $b+2t-1$
  is a power of two. With $a=k-1$ this says
  $(2^a+1)t=2^m+1$ for some $m$. Write $m=aj+r$, $`0\le r<a`$.
  Reduction modulo $2^a+1$ forces $r=0$ and $j$ odd, since
  $(-1)^j2^r+1$ has absolute value strictly smaller than $2^a+1$.
  The condition $`t>1`$ then means $j\ge3$. Conversely each such pair
  gives an odd integer $t$ and exactly one base
  $b=2^{a+1}(2^m+1)/(2^a+1)-1$, strictly between $2^m$ and $2^{m+1}$.
  There are $F(L-1)$ pairs with $`m<L`$, by counting pairs of product
  at most $L-1$ and removing even $j$ and $j=1$. When $m=L$,
  cross multiplication of $b\le B$ gives the condition in $R(B)$.

The identity $D(n)=2\sum_{i\le\sqrt n}\lfloor n/i\rfloor- \lfloor\sqrt n\rfloor^2$ counts lattice points under the hyperbola
from both axes. Pair complementary divisors to compute $R(B)$.
Thus [gap.py](gap.py) uses $O(\sqrt{\log B})$ integer operations
for the sum, with operand lengths up to $O(\log B)$ bits. This
operation count treats an integer shift or division as one operation.
The optional histogram uses $O(\log B)$ operations. For each $k$ it
counts odd $t$ in range, moves $t=1$ to the correct bin, and moves
each exceptional $`t>1`$ down one bin.

| $B$ | $S(B)$ |
| ---: | ---: |
| 2 | 0 |
| 10 | 23 |
| 31 | 102 |
| 1,000 | 4,069 |
| 1,000,000 | 4,124,891 |
| 1,048,576 | 4,325,269 |

## Distribution and secondary terms

With a uniformly chosen base in $`[2,B]`$, the limiting probability
generating function of $G_b$ is
```math
\frac z2+\frac{z^5+z^{10}}8+\frac{z^6}{8(1-z/2)}.
```
The first two terms are the even and 1 modulo 4 cases. For $k\ge2$,
the exact valuation $\nu_2(b+1)=k$ has density $2^{-k-1}$.
The corrected values affect $O(L\log(L+1))$ bases. All fixed moments
converge, since $G_b\le L+5$ for $L\ge5$ and the contribution of
rounding the valuation counts in moment $r$ is $O(L^{r+1}/B)$.
In particular the limiting mean is $33/8$ and the variance is $759/64$.

There is a bias of order $\log B\log\log B$ in the sum. With natural
logarithms and Euler's constant $\gamma$, put
$c=\gamma+(5+\log 2)/2$. Then
```math
S(B)=\frac{33B}{8}-\frac L2\log L-cL-s_2(H)+O(\sqrt L).
```
Indeed the hyperbola identity and
$\sum_{i=1}^r i^{-1}=\log r+\gamma+O(1/r)$ give
$D(n)=n\log n+(2\gamma-1)n+O(\sqrt n)$.
Consequently
$F(L-1)=(L/2)\log L+(\gamma+(\log 2-3)/2)L+O(\sqrt L)$,
and $R(B)\le2\sqrt L$. The powers of two and Mersenne corrections
give a further $4L+O(1)$ in the deficit. This proves the expansion.
In particular $S(B)/(B-1)\to33/8$ for arbitrary cutoffs.

The subsequential limits of
$(33B/8-S(B)-(L/2)\log L)/L$ fill $`[c,c+1]`$.
For $L\ge2$, take $B=4H$ with $`2^{L-2}\le H<2^{L-1}`$. Every
binary weight from 1 through $L-1$ occurs. The expansion bounds all
other subsequential limits by the same endpoints.

## Reproduction

~~~sh
python3 -I gap.py 1000000 --histogram
python3 -I verify_gap.py
~~~

Use Python 3.10 or later, a C++20 compiler and GMP with C++ headers.
Keep the proof ZIP in the parent directory or pass `--proof PATH`.
The verifier extracts the pinned `five_chains.cpp` source, checks its
digest, compiles it, and reads actual class counts without using the
prefix formula in that program. It compares all 1,048,575 prefixes
through $2^{20}$, samples complete histograms, and checks differences
in 89 additional bases. Another 792 comparisons test agreement between
the summatory formula and the independent histogram implementation,
including values near $2^{8192}$. See [the report](prefix_counts.json).
