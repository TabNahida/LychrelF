# Two equally growing periodic words at unrestricted finite widths

**English** · [简体中文](paired-periods.zh-CN.md) · [Topic index](topics.md)

**Later results.** The [short-period census](paired-short.md) covers many
more bases at periods 4, 5 and 7. In base five the [22-step construction](quinary.md)
uses two growing blocks. The [minimum-period proof](word-exterior.md) allows
any number of blocks. The tables below retain the original search limits.

## 1. What is classified

Fix ordinary reverse-and-add $T_b$. Consider a canonical word
```math
W(k)=X\,U^k\,C\,V^k\,Y,\qquad |U|=|V|=r\ge1,
```
where all five words are fixed and any of $X,C,Y$ may be empty.
The blocks need not be primitive, constant or related by reversal.
Ask whether $T_b^p W(k)=W(k+h)$ for every sufficiently large $k$,
for some integer $h\ge1$. The period counts individual additions,
and the length growth is $g=2rh$. An arbitrary finite entrance into
such a return is allowed.

**Theorem, with finite computations.** The following are exactly the
attainable periods through the stated limits. Each positive period
has an example avoiding palindromes forever. Negative decisions hold
even if palindromes are allowed. Each row covers every $r,h$ and
arbitrary finite ends and center. A period may be a multiple of a
shorter one.

| Base | Through period | Periods found | Schedules | Exterior states | Neutral cuts |
| ---: | ---: | --- | ---: | ---: | ---: |
| 3 | 29 | 20 | 5,921 | 5,005,684 | 9 |
| 4 | 11 | 6 | 21 | 29,348 | 2 |
| 5 | 21 | none | 717 | 1,838,698 | 3 |
| 6 | 23 | 12 | 1,684 | 995,688 | 16 |
| 7 | 21 | none | 844 | 379,558 | 9 |
| 8 | 17 | 8, 12, 16 | 204 | 680,786 | 14 |
| 9 | 19 | 10 | 450 | 964,104 | 3 |
| 10 | 23 | none | 2,259 | 17,798,154 | 2 |
| 11 | 17 | 6, 12 | 235 | 470,300 | 16 |
| 12 | 13 | none | 51 | 61,349 | 0 |
| 13 | 19 | none | 499 | 31,689 | 0 |
| 14 | 15 | none | 107 | 228,048 | 5 |
| 15 | 21 | none | 1,169 | 51,039 | 0 |
| 16 | 13 | 10 | 57 | 13,436 | 2 |

In particular the minimum is **20 in ternary** and **12 in base
six**. All the successful long strips in this table have constant
complementary extreme digits. Allowing nonconstant blocks does not
add periods in the indicated ranges.

These statements leave unequal rates of growth, further growing
regions and general trajectories open. For example the
[one-run base-13 family](base13-one-run.md) grows by three digits
per period. This table concerns even growth. The decimal bound is
distinct from the [one-run exclusions](one-run-frontiers.md).
Neither decides whether 196 is Lychrel.

## 2. Why a finite graph suffices at the outside

By the [endpoint bounds](universal-exterior-growth.md) it suffices to
try even $g$ with $p\le (1+\lfloor\log_2 b\rfloor)g$ and $2g\le p$
for $b\ge5$, or $3g\le2p$ for bases three and four. In these bases
$p\ge3$. A one in a schedule means an overflow. Enumerate the
closed first-pair walks with $g$ ones, taking one cyclic representative
per schedule. Both initial digits determine the sum $q$ and, with
a carry $H$ from within the word, give the next low digit $q\bmod b$
and high digit $q+H$ if below $b$, or 1 otherwise. After an overflow
the leading digit is one. A closed walk of sums starting there recovers
the end digits and the last transition back to that leading one.

Consider sufficiently large $k$. At any fixed phase the long
paired strip is eventually periodic in radial depth with period
dividing $r$, starting and ending within fixed distances of the
ends and center. This follows inductively. For each opposite sum
$q$, the carry map $c\mapsto\lfloor(q+c)/b\rfloor$ on the two bit values
is constant or the identity. Its composition over a full block
therefore settles after at most one copy. This works from both
sides. The fixed outside and inside fragments may be enlarged by
a block and by the single shift on a growing step. They then have
fixed digit patterns independent of the remaining number of copies.
Unequal lengths of $X,Y$ merely change the alignment. Thus each
successive phase has fixed end behavior and a fixed overflow bit.
This is the [periodic carry argument](periodic-bulk-dynamics.md#21-why-periodic-carries-are-necessary-inside-long-finite-words)
applied only finitely many times.

At a common radial depth use one cut entry $(\alpha,\beta)$ per
phase. Write $`S(M)=[M]+[M^*]`$ with brackets for positional value
and star for digit reversal. If $M,N$ are successive remaining
words, the column invariant is
```math
S(M)+\alpha b^{|M|}+\beta=b^d[N],\qquad |N|-|M|=u-d. \qquad\text{(1)}
```
There are three modes. Here $n=b-1$.

| Mode | $(u,d)$ | $\alpha$ | $\beta$ |
| --- | --- | --- | --- |
| O | $(0,0)$ | $-1,0$ | $0,1$ |
| H | $(1,0)$ | $-1,\ldots,n$ | $0,1$ |
| L | $(0,1)$ | $-1,0$ | $-n,\ldots,1$ |

For the exterior start at $(0,0)$ in every phase. Use O for
ordinary steps and H for overflows. For input pair sum $q$ and
next high and low digits $y,x$, the deeper entry $(A,B)$ must
satisfy
```math
A=q+b\alpha-b^u y,\qquad b B=q+\beta-b^d x. \qquad\text{(2)}
```
This follows by removing a pair from each word and using
$`S(lMr)=q b^{|M|+1}+b S(M)+q`$. Require the indicated domains
for both entries. Propagate $q'=x+y$ to the next phase and
close this walk around time. Require $`y>0`$ at the outside only.
The initial root is distinct from an interior cut with the same
numeric entries.

The bounds have a literal carry interpretation. In O, $\beta$ is
the low incoming carry and $-\alpha$ the high outgoing carry.
In H, the new leading position defers the high digit by one
column. If $h$ is the outgoing high carry then $y=\alpha+h$,
$A=q-bh$. Thus the stored $\alpha$ is a digit minus a bit.
In L the delay is on the low side, $\beta$ is the low incoming
carry minus a buffered digit and $B$ the next carry minus $x$.
These are precisely the three usual column alignments. In each
mode the tables can also be constructed just by trying $x,y$ in
(2). This explains the two independent implementations.

At depth sufficiently far into the paired periodic strip, **the
cuts themselves repeat** every $r$ layers. This includes deferred
digits, since both their carries and their neighboring digits have
settled. There must be a closed walk of length $g/2=rh$ in the
exterior graph. The graph is finite for fixed $b,p$ and all
reachable cuts are exhausted. For every case in the table every
such walk consists of repeats of a unique single edge at one
vertex. This is checked by testing all possible starts of a closed
walk, including walks that visit a vertex several times. Every
one of the surviving loops has a carry vector $(c_i)$ with
```math
\alpha_i=b^{\delta_i}c_i-1,\qquad \beta_i=c_i. \qquad\text{(3)}
```
Here $\delta_i$ is the overflow bit. These entries admit the loop
$`q=n,\ y=n c_i,\ x=n(1-c_i)`$ in (2). Uniqueness of the loop label
fixes those actual digits. The two sides of the long strip are now
known. This reduces the remaining problem to two constant runs
separated by a fixed but unbounded center.

## 3. Realigning at the center

The parity $e_i$ of the total width at phase $i$ is fixed for all $k$.
Try both initial parities and update $`e_{i+1}=e_i\mathbin{\mathrm{xor}}\delta_i`$.
Choose one common exterior depth already in the stable strip. Choose
a radius $R$ large enough to absorb all fixed deviations near the
center at every phase. The remaining word there has width $2R+e_i$,
independent of $k$. Between the two cuts the number $t_i$ of neutral
pairs may vary by phase. Necessarily
```math
d_i=\delta_i e_i,\qquad u_i=\delta_i(1-e_i),\qquad
t_{i+1}=t_i+d_i.
```
The last relation also applies across the join to $k+h$. For any
fixed $R$ all padding counts are nonnegative once $k$ is large enough.

On removing the neutral pairs, equation (1) holds for these central
words with the new initial entries
```math
\alpha_i=b^{u_i}c_i-1,\qquad
\beta_i=1-b^{d_i}(1-c_i). \qquad\text{(4)}
```
To see this, write the current middle as $a^t M (n-a)^t$ with
$a=0$ or $n$. Its reflected sum is
```math
(b^t-1)b^{|M|+t}+b^t S(M)+(b^t-1).
```
Substitute this into (1) with (3) and next word
$`(nc_i)^{t+d_i} N (n-nc_i)^{t+d_i}`$. The highest powers cancel,
and division by $b^t$ gives (4). In particular the low-side shift
in L absorbs exactly one new padding pair. This step allows a common
radius even when the original exterior words or separators were
asymmetric.

Use (2) again, with no leading restriction. A terminal cut, called
a cap, has just an empty gap at $e_i=0$ or a single digit $z_i$ at
$e_i=1$. Set $z_i=0$ at an empty gap. The exact closing test is
```math
2z_i+\alpha_i b^{e_i}+\beta_i=b^{d_i} z_{i+1}
```
where $z_{i+1}=0$ at an empty gap. One can start at any H since
its input is empty. Propagating this equation determines all digits.
Every fixed center determines a finite path to a cap, so exhaustion of
the reachable graph with no cap is an all-radius rejection.

### An exact speedup

Each L entry requires the incoming sum $q$ to satisfy
$q+\beta=bC$ for a bit $C$, and $y=q+b\alpha+H$ for a bit $H$.
At $\beta=1$ or $-n$ only $q=n$ is possible. Otherwise the digit
condition forces $C=-\alpha$. This also gives the required sum
$2z_i$ at a possible cap, subject to checking
$2z_i=-b\alpha-\beta$ separately. The extra check matters at
the extreme offsets.

Group the phases starting at each L through the phase just before
the next L. Each group contains one H. Since its initial sum is
known, compute all its possible terminal sums for another pair or
a cap. A candidate deeper cut must allow every group to reach the
required input of its successor by at least one of these two means.
If even one fails, discard it. This filter may keep a mixture of the
two possibilities, but it never drops a path to a cap. The complete
test of a cap still requires caps simultaneously in every group.

## 4. Positive certificates and verification

In base three the only successful schedule is four copies of 00111.
The only successful neutral vector for that rotation is four copies
of 11010. The exterior first reaches it at width seven. For either
parity the shortest successful radius is 36, with two cap vertices
at that distance. The even start gives the [86-trit proof](ternary-lychrel.md).
Its 63-trit entrance illustrates why a minimum common radius is
not a lower bound on all seeds.

In base six the successful schedule is six copies of 01. The two
successful carry words are six copies of 10 or 01. Their minimum
exterior widths are five and six respectively. In each orientation
and parity, the shortest radius is 50. Exhausting the positive
center graph as well gives 260,484 vertices, 272,298 edges and 78
caps. Of these, 5,022 vertices and 5,628 edges are on paths to caps.
They allow nontrivial insertions, including the
[arbitrary codes](base6-orbits.md). The other six neutral cuts at
this schedule do not admit a cap.

For each successful orientation and parity the
[primary report](../results/paired_periods.json) gives a list of
phase tuples $(x,a,M,y)$ representing $`x\,a^k M (n-a)^k y`$.
There are 26 certificates with 292 phase transitions. These do not
claim 26 different trajectories. Each has nonzero leading digit
and no palindrome at $k=0$. At positive $k$ the inserted pairs
are unequal. To verify every parameter at once, treat $b^k$ as
a variable. With $s=a/n$, $`v=b^{|M|}`$ and $`w=b^{|y|}`$ the three
coefficients of the phase value in descending powers are
```math
(([x]+s)vw,\quad ([M]-sv+1-s)w,\quad [y]-(1-s)w).
```
The reverse uses $`y^*,n-a,M^*,x^*`$. Add the triples, and compare
to the next phase. At the join scale the variable by $b^{g/2}$.
This works for fixed-width zero blocks and for all trailing zeros.
The producer instead verifies three distinct integer arguments.

Over the 341 parameter pairs there are 14,218 schedules, 28,547,881
reachable exterior vertices counting a separate root per schedule,
and 28,579,117 edges. The [C++ search](../scripts/paired_periods.cpp)
uses [integer coefficient cuts](../scripts/paired_graph.hpp),
identifies time rotations preserving a schedule, counts each class
with its actual orbit size, and tests any candidate closed walk again
without time rotation. Every reachable member of an orbit has the same
minimum depth by equivariance of the root. The
[C++ audit](../scripts/audit_paired_periods.cpp) uses no such quotient.
After removing vertices of zero indegree, it tries walks of length
$g/2$ starting at a least-index vertex of the walk. The two programs
agree on each graph size, neutral vector and exterior distance.

The 81 surviving neutral cuts need both central parities. The
[auditor](../scripts/verify_paired_periods.py) compares the number
of vertices and caps in every examined layer, 5,451,284 states in
all, and the edge count for each exhaustion. Positive searches
may stop at the first successful layer. All negative searches run
to exhaustion. Resource limits terminate the run with an error.
The [audit report](../results/paired_periods_audit.json) binds the
primary file and the independent source.

~~~sh
python3 -B scripts/certify_paired_periods.py
python3 -B scripts/verify_paired_periods.py
python3 -B scripts/verify_paired_python.py --base 6 --through 12
~~~

The first two commands require a C++20 compiler. Python schedules
the jobs and reconstructs each positive example from the returned
paths. The optional third check uses a [pure Python reference](../lychrelf/paired.py)
on a smaller range. Omit its arguments for the slow full comparison.
The largest individual decimal exterior has 17,255,177
states at period 16 and growth 8. The cutoffs in the table are
computational scope choices. Larger parameters can require much
more memory. In particular the exploratory decimal period-24
alternating search hit a resource limit and is outside the table.
