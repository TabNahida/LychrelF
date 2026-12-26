# Can a string of nines reach another palindrome?

**English** · [简体中文](maximal-repdigits.zh-CN.md) · [Topic index](topics.md)

Start with $F_D=b^D-1$, a word of $D\ge1$ copies of the largest
digit $M=b-1$. We test **positive steps only**. Every starting word
here is already a palindrome at time zero. Let $n_t=T_b^t(F_D)$,
where $T_b(n)=n+R_b(n)$ and $R_b$ reverses the canonical digits.

| Question | Result |
|---|---|
| How large must a new palindrome be? | For $b\ge4$, at least $F_{2D}$. If $D$ is even, or if $b$ is odd and $D\ge2$, it needs at least $2D+1$ digits. |
| When can the orbit reach exactly $F_{2D}$? | In **every odd base**, exactly when $D=1$. For $D=3$ in arbitrary bases, exactly when the base is a power of two. |
| How long must it take? | $t\ge2D$ for $b\ge5$. Also $t\ge2D+\lfloor\log_2 b\rfloor-3$ for $b\ge4$ and $D\ge2$. |
| In base ten? | **$t\ge2D+10$** for $D\ge3$, sharp for 999. The stronger **$`t\ge2D+10\,000`$** for $D\ge4$ uses a separate finite calculation. |

All bounds apply to **any** positive palindrome time. They do not
settle whether 9999 ever reaches a palindrome. In power-of-two
bases the [exact classification](positive-steps.md) already gives
infinite avoidance for $b\ge4$ and $D\ge4$.

## 1. One sequence for every starting length

A single auxiliary sequence controls the initial part of every orbit
in a fixed base. Take the width of zero to be zero. Define

```math
u_0=0,\quad g_s=\text{width}_b(u_s),\qquad
u_{s+1}=u_s+b^{g_s}-R_b(u_s).
```

The increment is positive. As long as $g_s\le D$, write $P$ for
the digits of $u_s$ from left to right, empty for zero. A bar
complements each digit against $M$ in place. Then

```math
n_s=(u_s+1)F_D
   = [\,P\;\underbrace{M\cdots M}_{D-g_s}\;\overline P\,]_b,
\qquad R_b(n_s)=(b^{g_s}-R_b(u_s))F_D .
```

Indeed, $(u_s+1)F_D=u_s b^D+(F_D-u_s)$. Reversing the
word gives the second identity, so adding it yields the same
factorization at the next step. The next coefficient can exceed the
width limit. Conversely $n_s<F_{2D}$ implies $g_s\le D$ by induction
using $F_{2D}=(b^D+1)F_D$.

This also explains the [first disagreement at the centre](centre-split.md).
For $D\ge2$ the first time $g_s=D-1$, the only central copy of $M$
is followed by the complement of the initial digit of $P$. That
digit is strictly below $M$. Before then the central pair or triple
consists entirely of copies of $M$.

For $s>0$ we have $u_s\equiv1\pmod{b-1}$ since reversal preserves
digit sum. A palindrome before $F_{2D}$ would require
$u_s+R_b(u_s)=b^{g_s}-1$, hence $(b-1)\mid2$. This proves the size
bound for $b\ge4$. Equality at the boundary has a separate test,
valid in every base.

```math
n_{s+1}=F_{2D}
\quad\Longleftrightarrow\quad
g_s=D\ \text{ and }\ u_s=R_b(u_s).
```

To see this, the coefficient must advance to $b^D$ exactly.
An earlier width below $D$ cannot do that. Also
$u_s\equiv-1\pmod{b+1}$ for $s\ge2$. This follows from $u_2=b$
and $b^{g_s}u_s+R_b(u_s)\equiv0\pmod{b+1}$, since that
concatenation is an even-length palindrome. At an exact crossing
$b^D\equiv-1\pmod{b+1}$, forcing $D$ odd.

See [the word identity](../formal/MaximumWord.lean),
[the factorization](../formal/MaximumFactor.lean),
[the first split](../formal/MaximumSplit.lean) and
[the crossing criterion](../formal/MaximumCross.lean).

## 2. Why odd bases cannot double the word

Suppose $b$ is odd. Every $u_s$ with $s>0$ is odd. Assume that
$v=u_{s+1}$ is a palindrome with $s>0$. In an odd base it must
have odd width and an odd middle digit, since all opposite pairs
contribute even sums. Put $u=u_s$ and $g=g_s$.

Compute $v$ by adding $u$, the $g$-digit complement of its reversal,
and an initial carry of one. If the width stays fixed, the middle
column adds to $M$ or $b$ including the carry. This gives the
even digit $M$ or 0, a contradiction.

If the width grows, $g$ is even. Here is the key restriction, valid
even in even bases. **Every opposite pair of digits of $u$ must
be equal or consist of the two extremes.** To check it, let $x,y$
be one low and high pair, $c,d$ the carries entering and leaving
its low column and $k,h$ those entering and leaving its high column.
Let $w,z$ be the low output digits at the current and next depths.
The new leading one shifts the high output by one, so the palindrome
condition gives

```math
x+M+c=bd+w+y,\qquad y+M+k=bh+z+x .
```

Initially $w=c=h=1$. At each depth $w+1-c-h$ is either 0 or
$M$. For the inductive step insert either value into the equations
and split on $`d,h\in\{0,1\}`$. The digit bounds force $d+h=1$,
$`x-y\in\{-M,0,M\}`$ and $`z+1-d-k\in\{0,M\}`$. Thus every pair
sums to an even number when $b$ is odd. The even-length input $u$
would be even, again a contradiction. Only $u_1=1$ remains, and
indeed $F_1$ reaches $F_2$ in two steps.

The proof covers all odd bases including three. In base three the
size bound in section 1 does not apply. See the [columns](../formal/CoefficientDigits.lean),
[pair restriction](../formal/CoefficientPairs.lean),
[parity argument](../formal/CoefficientOdd.lean) and
[final statements](../formal/MaximumOdd.lean).

## 3. Turning a width into a waiting time

For $b\ge5$ let $q$ be the sum of the first and last digits,
counting a single digit twice. Give it a score

```math
P(q)=\begin{cases}
0 & q<2,\\
1 & 2\le q<4\ \text{ or }\ q=b,\\
2 & 4\le q<b+3,\ q\ne b,\\
3 & q\ge b+3 .
\end{cases}
```

On a step of width gain $\delta$, the new sum $q'$ satisfies
$2\delta+P(q')\le1+P(q)$. Without growth we have $q<b$ and
$q'\le2q+1$. With growth either $q\ge b$ and $q'=q+1-b$, or
$q=b-1$ and $q'=b$. Substituting proves the inequality.

At a positive palindrome time $t$, twice the width plus the score
is at least $4D+3$. At equality in the size bound the score is 3,
otherwise the width is at least $2D+1$ and the score at least 1.
At any step $s$ with $g_s\le D$ the value is below $F_{2D}$ and
the width is $D+g_s$. Summing the inequality from $s$ to $t$ gives

```math
t\ \ge\ 2D+s-2g_s .
```

Take $s=0$ for the first time bound. In base eight, 777 reaches
777777 at step 6, attaining it. To see the dependence on the base,
the first few coefficients are $0,1,b$ and then

```math
u_{r+3}=[\,2^r,\ 0,\ b-2^r\,]_b
\qquad (2^r<b).
```

This three-digit stage ends on doubling the first digit to or past
$b$. The last such word is palindromic exactly if $b$ is a power
of two. This proves the three-to-six criterion. For other bases
take $r=\lfloor\log_2 b\rfloor$ to obtain the logarithmic bound
for $D\ge3$. For powers of two the existing classification handles
$D\ge3$. Finally, for $D=2$ and $b\ge4$ there is an exact answer.
Writing $p=2^{\lfloor\log_2 b\rfloor-1}$, the **first** positive
palindrome occurs at $\lfloor\log_2 b\rfloor+3$ and has digits

```math
[\,2p-1,\ b-1,\ 2b-4p,\ b-1,\ 2p-1\,]_b .
```

See [the score](../formal/MaximumTime.lean), [the time inequality](../formal/MaximumDelay.lean),
[the two-digit case](../formal/MaximumShort.lean) and
[the three-digit calculation](../formal/MaximumTriple.lean).

## 4. The two decimal bounds

**Kernel-checked bound.** The coefficient $u_{98}$ is
`88978220815932788127045936811376048097722011`.
Its width is 44, so the inequality gives $t\ge2D+10$ for $D\ge44$.
For $3\le D\le43$ the [Lean proof](../formal/Nines.lean)
evaluates the finite checks in the kernel. For 999 the first
positive palindrome is 8939779398 at step 16.

**Larger bound using two programs.** At $`s=58\,128`$ we have
$`g_s=24\,064`$. This proves $`t\ge2D+10\,000`$ for every $`D\ge24\,064`$
using a single coefficient calculation. For $`4\le D<24\,064`$ take
the last index $s_D$ with $g_{s_D}=D$. Up to that index the size
bound excludes a positive hit. Form the word $P\overline P$ there
and check each of the remaining steps through $`2D+9\,999`$, inclusive.
For two lengths this interval is empty.

The [native scan](../scripts/nines.cpp) propagates carries across
blocks of 32 digits on AVX2 machines and has a scalar fallback.
The [Python replay](../scripts/nines.py) uses one integer with four
bits per decimal digit. It adds 6 in each position, detects binary
carries and removes the bias in positions without a carry. The
two runs compare every final digit, the cutoff coefficient and
the earliest step with the most consecutive equal outer pairs for
each nonempty interval.

The [report](../results/nines.json) covers 24,060 lengths and
120,895,034 explicit additions after the shared prefixes. The
longest outer match in these tails had 33 pairs at step 6,877
from 237 nines. The larger bound combines a theorem with finite
computation. Only the smaller decimal bound is fully checked in Lean.

## 5. Reproduction

The [ordinary arithmetic checks](../results/middle.json) cover
504 choices of base and length. The [proof replay](../results/middle_lean.json)
checks the exported declarations in Lean and Nanoda. The last command
runs the large decimal check and needs roughly 630 MB of temporary storage.

```sh
python3 -B -I scripts/middle.py
python3 -B -I scripts/middle.py --lean
xmake -j 4 nines
python3 -B -I scripts/nines.py --workers 4
```
