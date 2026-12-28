# How long do most integers avoid palindromes?

**English** · [简体中文](typical-delay.zh-CN.md) · [Topic index](topics.md)

Choose a positive $D$-digit integer uniformly in base $b$. Let $\tau$
be its first palindrome time under reverse-and-add, with $\tau=\infty$
if it never hits. Either convention for [the initial value](positive-steps.md)
works. For every fixed base and every $0<\varepsilon<c_b$,

```math
\lim_{D\to\infty}\Pr\bigl[\tau\le(c_b-\varepsilon)\log_b D\bigr]=0,
\qquad
c_2=\frac15,\qquad c_b=\frac{2r}{r+2}\quad(b\ge3),
\qquad r=1+\lfloor\log_2(b-1)\rfloor .
```

This argument gives **$c_{10}=4/3$**. A [decimal refinement](decimal-typical.md) reaches $11/6$ even without the $\varepsilon$ loss. The logarithm is of the number of
digits. The bound is asymptotic and the constants are sufficient.
A delay tending to infinity with the input width is compatible with
every trajectory eventually hitting a palindrome. The result gives
no verdict on 196.

The [formal statements](../formal/Markers.lean) cover a sufficient
digit pattern for each horizon and a bound on the number of strings
avoiding that pattern. We derive the probabilities and the limit below.

## 1. The pattern for bases three and up

Write $q_j$ for the sum of the two digits at depth $j$ from opposite
ends, starting at depth zero. Use just $m=\lfloor D/2\rfloor$ pairs.
A letter **H** means $q_j\ge b$, **S** means $q_j<b-1$, and **N**
means $q_j=b-1$. For a horizon $T\ge0$ set

```math
L=\left\lfloor\frac{6r+(r+2)T-8}{2r}\right\rfloor+1,
\qquad w=L+3 .
```

Look for **H S N**$^L$ **S** in the pair sums, with at least one
odd sum anywhere in that window. One occurrence rules out every
palindrome at times 0 through $T$. In decimal $L=\lfloor3T/4\rfloor+3$.
For instance $T=12$ requires twelve consecutive sums of 9 between
two sums below 9, with a sum of at least 10 just before them.

Here is the reason. An odd sum rules out a palindrome at time zero.
The high sum rules out a carry-free addition. The neutral sum
rules out a growing palindrome by the [one-step criterion](verified/appendix-hit/README.md).
At either end of the neutral interval the smaller sum stops any
incoming carry. Each neutral column therefore emits $b-1$ on both
sides. Growth can shift the high digits by one position. Writing
$g_j$ for the total number of growth steps through time $j$, the first
output has at least $L-g_1$ consecutive maximal pairs.

### Why the band survives

In a band of length $l$, keep every interior pair maximal and allow a
deficit of at most $2^e-1$ from $2(b-1)$ at either boundary, with
$0\le e<r$. Every sum is still at least $b$ and sends a carry in
both directions. The [column proof](../formal/MarkerBand.lean) shows
how the band changes.

* Without growth a boundary deficit $d$ becomes at most $2d+1$.
  Increase $e$ by one. When it reaches $r$, discard both boundary
  pairs and reset it to zero.
* With growth discard one pair at the outside. Each new boundary
  receives one maximal digit and its deficit does not increase.

Thus $rl-2e$ loses two units on an ordinary step and $r$ on growth.
More than $2r$ units leave at least three pairs and hence a maximal
interior pair. For $b\ge4$ this alone excludes both kinds of hit.
In base three a growing palindrome requires all sums to be 0 or 4,
so the input to that step would already be a palindrome.
[Induction](../formal/MarkerBudget.lean) rules this out.

For $1\le j<T$ it suffices that $2r+2j+(r-2)g_j<rL$.
For $r=2$ this follows from $L=T+2$. Otherwise the
[outer digit bound](../formal/MaximumTime.lean) gives $2g_j\le j+3$.
Substitution gives exactly the sufficient choice in Section 1.

## 2. Binary

Use the pattern `1(012)` with the parenthesized triple repeated
$T+1$ times, so $w=3T+4$. The initial 1 is for counting. Every
triple in the remaining interval is a permutation of 0, 1 and 2.
The odd sum certifies a mismatch. Even if the full word grows,
the surviving interior still has this property. For two possible
orders, with rotations understood, the sum updates are

```math
012\longmapsto
\begin{cases}210&\text{without growth}\\120&\text{with growth}\end{cases}
\qquad
021\longmapsto
\begin{cases}201&\text{without growth}\\210&\text{with growth}.\end{cases}
```

The [carry calculation](../formal/MarkerBinary.lean) looks at most
two positions away. Remove one pair at either end, or two there if
the end sum is 1. Charge an extra unit if both end sums are 1.
The [four local cases](../formal/MarkerStrip.lean) give
`removed + new charge ≤ 3 + old charge`. The initial charge is
zero, so at least three pairs survive through the last test.

## 3. Exact counts and an upper bound

First allow a zero leading digit. The $m$ pairs are independent and
each ordered pair is equally likely. The single-window probability is

```math
p=
\begin{cases}
2^{-1}32^{-(T+1)}, & b=2,\\[2pt]
b^{-L}\left[\left(\dfrac{b-1}{2b}\right)^3
-\mathbf{1}_{b\ \mathrm{odd}}\left(\dfrac{b-1}{2b}\right)^6\right], & b\ge3.
\end{cases}
```

In binary the weights of 0, 1, 2 are a quarter, a half and a quarter.
For the other bases each of H and S has $b(b-1)/2$ ordered pairs,
and N has $b$. If $b$ is even, N itself is odd. If $b$ is odd, H
and S each have $((b-1)/2)^2$ pairs of even sum. Subtract the
windows whose sums are all even.

No two occurrences overlap. In bases three and up the first H cannot
occur anywhere else in the window. In binary every later 1 is followed
by 2, whereas the initial 1 is followed by 0. Let $A_m$ denote the
probability of seeing **no pattern**, with unrestricted leading digit.
For $0\le m<w$ it is one. Otherwise

```math
A_m=A_{m-1}-p A_{m-w}\ \le\ (1-p)A_{m-1}.
```

To subtract the cases starting with a pattern, only the remaining
$m-w$ independent pairs must avoid it. Monotonicity gives the
inequality. Requiring a nonzero leading digit leaves the other
positions unchanged. At the first window use $p_0$ in place of $p$. The value is
$p_0=p$ in binary or $p_0=bp/(b-1)$ otherwise, because H forces
a nonzero leading digit. Hence the exact failure probability for
canonical words is $A_{m-1}-p_0 A_{m-w}$ when $m\ge w$, and one
otherwise. The lone middle digit at odd widths is irrelevant.
Consequently

```math
\Pr[\tau\le T]\ \le\ (1-p)^{\max(0,m-w+1)}.
```

This counts a sufficient witness. Many inputs outside it also
avoid palindromes. With $T=\lfloor(c_b-\varepsilon)\log_b D\rfloor$,
the product $p(m-w+1)$ grows at least as a positive constant times
$D^{\varepsilon/c_b}$ for large $D$. The upper bound is summable
in $D$. For an infinite sequence of independent uniform digits
with nonzero first digit, almost surely **all sufficiently long
prefixes** avoid palindromes up to their respective horizons.
Indeed the probability of any failure beyond a given width is at
most the tail of this convergent series.

## 4. Verification

[Lean and Nanoda](../results/markers_lean.json) checked 3,704 declarations.
The formal scope includes both [patterns](../formal/MarkerPattern.lean),
the [recurrence](../formal/MarkerCount.lean) and the [sliding inequality](../formal/MarkerBound.lean)
for any alphabet with integer multiplicities. The conversion to probabilities,
the leading-digit adjustment and the limit use the arguments above.
The [independent controls](../results/markers.json) compare 420 exact counts
with a prefix automaton and test 672 inputs containing a pattern.
The optional C++ scan enumerates 35,259,926 input and horizon combinations
in bases two, three and four and replays the witnessed trajectories.

```sh
python3 -B -I scripts/markers.py
xmake -j 4 marker_scan
python3 -B -I scripts/markers.py --native build/native/marker_scan
python3 -B -I scripts/markers.py --lean
```
