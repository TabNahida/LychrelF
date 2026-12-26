# Counting disjoint Lychrel trajectories in base nine

**English** · [简体中文](nine-word.zh-CN.md) · [Topic index](topics.md)

## 1. A lower bound at every length

**★ Tab Ye · LychrelF.** For every $N\ge120$, consider the maximum
number of $N$-digit base-nine Lychrel numbers with pairwise disjoint
trajectories. We include the starting number in the palindrome test.
Even independent choices of the two iteration counts never give the
same integer on two such trajectories. We prove the lower bound

```math
2^{\lfloor (N-120)/24\rfloor}.
```

The graph calculation gives substantially larger exact counts inside
a specified family. The first two rows with multiple choices have
130 and 132 digits. The table counts trajectories, so predecessors
of the same trajectory do not inflate the result.

| $N=2d$ | $S_d$ |
|---:|---:|
| 120 | 1 |
| 122 | 1 |
| 128 | 1 |
| 130 | 2 |
| 132 | 2 |
| 156 | 3 |
| 200 | 15 |
| 300 | 245 |
| 400 | 5,704 |
| 1000 | 394,408,042,824 |
| 2000 | 4,689,600,565,010,126,635,249,047 |

Here is the second 130-digit example, in base nine.

    1003831808242040786503876525308788352330462178217875843675788601870185887587240667821881164823264788782634578414607841133008227310

In each of the ten phases the 65 digits at each end are independent
of how many times the central word `7018` has been inserted. The next round
has one more copy. The following 120-digit example uses `1870`.

    100383180824204555740532400114365584267106710130452131002870187030013016482210670077240656330100532503755551133008227310

**Credit and scope.** The [base-nine lattice construction of taco-jpg](https://github.com/taco-jpg/p196-algorithm/blob/60f4369e52919f52c5eaef95ff0f445cc0924417/lean/P196/LatticeBand/Base9.lean)
already gives a four-digit interior. Five additions from the 120-digit
example yield the 122-digit `5830` example with the earlier `B2`
outer sums. We count that trajectory only once. Twenty further steps
give the first 130-digit example. LychrelF separates the other one
from this entire trajectory and from all binary codes in Section 5.
The [99-digit paired construction](../results/ordinary_catalog.json#L73)
uses growing constant runs. Each trajectory here has bounded runs of
equal digits, since every phase has a nonconstant periodic interior
and fixed ends. Thus those two mechanisms cannot merge. No claim of
a global minimum or of discovery priority is intended.

## 2. Exactly what the graph counts

Write $T$ for reverse-and-add in base nine. Use the ten overflow
bits `0001100011` in this order. Fix $d>0$. We count the phase-zero
words below for which each intermediate phase has its own first and
last $d$ digits independent of $k$, including at $k=0$.
All words are in written order. $U$ may contain leading zeros.

```math
W(k)=X U^k Y,\qquad |X|=|Y|=d,\qquad |U|=4,\qquad
T^{10}W(k)=W(k+1)\quad(k\ge0).
```

The count $S_d$ is exact for this class. No bound on $d$ is used.
Section 4 proves that distinct choices at this width cannot merge.
Other Lychrel numbers, other schedules, and a transient before such
a family are outside the count.

**From the ends inward.** At a cut keep one pair $(a_i,c_i)$ per
addition, initially zero. Let $M_i$ be the unconsumed word, let
brackets denote its value, and let a star reverse all digits including
zeros. The [exterior equation](paired-periods.md#2-why-a-finite-graph-suffices-at-the-outside)
is

```math
[M_{i+1}]=[M_i]+[M_i^*]+a_i9^{|M_i|}+c_i.
```

Peel an input pair of sum $q$ and an output pair $(y,x)$, high
digit first. With overflow bit $e$, the new cut is determined by

```math
a'=q+9a-9^e y,\qquad 9c'=q+c-x,\qquad
-1\le a'<9^e,\qquad c'\in\{0,1\}.
```

Pass $x+y$ to the next phase and close around time. At the first
layer every high digit is positive. No rotations or complements are
identified. The complete graph has **92,077 vertices and 96,606
edges**. For necessity one can use $k$ large, when every cut lies
outside the center. The fixed digits determine the cuts, so the
same equations hold down to the empty center at $k=0$.

## 3. Six terminal cuts

At depth $d$ start with the empty word. The ten equations must give
legal words of the prescribed widths, ending in a four-digit word
$U$. Start again with $U$ and require $UU$. Only **six** reachable
cuts pass. Four lie on radial four-cycles. The other two matter for
the count. At phase 9 their centers have the forms below, where
a power repeats the enclosed digits.

```math
5\,(3256)^k\,33,\qquad 3\,(5632)^k\,55.
```

For every passing cut the [certificate](../results/nine_word.json)
supplies words $P_i,V_i,Q_i$ with
$M_i(k)=P_i V_i^k Q_i$ and $|V_i|=4$. The widths grow as required.
The value of each such word and of its reversal is affine in
$9^{4k}$, by a geometric sum. The last step takes $k$ to $k+1$,
also affine in the same variable. Thus the two exact evaluations
at zero and one prove every interior equation for all $k$.
Each edge then restores one pair of digits on either side by the
cut identities. This proves sufficiency.

Pruning vertices from which no terminal can be reached leaves
**1,507 vertices and 1,585 edges**. Every accepting path has the
same first five edges. The first unequal opposite digits are at
zero-based depths

```math
0,\ 2,\ 4,\ 1,\ 0,\ 0,\ 2,\ 4,\ 1,\ 0.
```

These mismatches persist at every repeat count. They prove infinite
avoidance, even at time zero.

## 4. Why counting paths counts trajectories

Suppose two paths of length $d$ merge. The common future has one
sequence of overflows. Its least bit period is five, so the meeting
times differ by a multiple of five. Every five steps add exactly two
digits. Equal starting widths and equal meeting widths therefore
force equal meeting times. Advance both to the same multiple of ten.

The next ten states give the same first and last $d$ digits in
each phase. They determine every cut from the root by the equations
in Section 2. The paths coincide. The converse uses the uniqueness
of the edge labels, checked on the full retained graph. This proves
both the count and the disjointness assertion.

Let $A$ be the adjacency matrix on the retained vertices, $e$ the
row marking the root and $v$ the column marking the six terminal
cuts. The [machine-readable result](../results/nine_word.json)
stores the coefficients of $P,Q$ in ascending order.

```math
S_d=eA^d v,\qquad
\sum_{d\ge0} S_d z^d=\frac{P(z)}{Q(z)},\qquad
\deg P=209,\quad\deg Q=206,\quad Q(0)=1.
```

**Verification of the rational function.** The first 512 terms
suggest a denominator. Multiply the series by that polynomial,
using exact integers through index 4,000. Beyond index 209, every
coefficient has the form $eA^j w$ for the same column $w$ and
successive nonnegative $j$. There are more than 1,507 consecutive
zeros. Cayley–Hamilton forces every later coefficient to vanish.

**Uniform lower bound.** Put $r_d=eA^d$. The comparison is
componentwise, with exact integer arithmetic.

```math
r_{587}\ge2r_{575},\qquad
106206210699508\,r_{3999}\le10^{14}r_{4000}
\le106206210699509\,r_{3999}.
```

Both inequalities propagate by multiplication by $A$. In particular
$S_{d+12}\ge2S_d$ for $d\ge575$. The finite check through 586 starts
the induction at $d=60$. Four additions from width $2d$ reach width
$2d+1$ and preserve disjointness. This gives the stated bound for all
widths. The second comparison also bounds the ratio of successive
counts from depth 4,000 onward, without assuming convergence.

## 5. A subfamily with an exact Lean count

Start with the outer row, choose any finite binary word, then finish
with the inner row. The central word is `5830` repeated $k$ times.
Concatenate the left columns in the order chosen. Concatenate the
right columns in **reverse row order**, keeping each row intact.

| | Left | Right |
|---|---|---|
| Outer | `100383180824204078650387653323767430` | `713476623434578414607841133008227310` |
| 0 | `64535632132881870072542143758778541` | `72458778463521362710671882422256344` |
| 1 | `7385731758238718877067317875843678430` | `7133787240667812868678817833067028583` |
| Inner | `6453652422457152168304840` | `5840483071151654324346344` |

Let $F(w,k)$ be the resulting numeral. The 35-pair and 37-pair rows
are walks returning to the same cut. The first left digits distinguish
their labels from each other and from the inner row before either
string ends. The phase-zero outer row distinguishes it from the other
nine phases. Consequently

```math
\begin{aligned}
T^{10} F(w,k)&=F(w,k+1),\\
|F(w,k)|&=122+70\,|w|_0+74\,|w|_1+4k,\\
\exists i,j\ge0:\ T^i F(w,k)=T^j F(v,l)&\iff w=v.
\end{aligned}
```

Here $|w|_a$ counts occurrences of $a$. Including intermediate
iterations, the exact number of classes from this code at width
$122+n$ is $C_n$, given for $n\ge0$ by

```math
C_n=1+C_{n-70}+C_{n-74},\qquad C_j=0\quad(j<0).
```

The unit term counts the empty word. Every affordable code reaches
every subsequent width. The second 130-digit example above is disjoint
from **every** one of these codes.

## 6. Independent checks

The [C++ engine](../scripts/word_exterior.cpp) searches the raw graph
and propagates arbitrary-precision path counts from the root.
[Python](../scripts/nine_word.py) independently rebuilds the graph,
checks both directions of counting, verifies the series and generates
the Lean certificates. [WordCode](../formal/WordCode.lean) proves
the general composition and counting lemmas. [NineWord](../formal/NineWord.lean)
specializes them to the two walks, the 120-digit entrance and the
two separate 130-digit numbers. The [kernel replay](../results/nine_word_lean.json)
covers 3,324 declarations with a deliberate negative control.
The full graph enumeration and its stronger lower bound in Section 1
use finite computation outside Lean.

```sh
xmake build word_exterior
python3 -B scripts/nine_word.py
python3 -B scripts/nine_word.py --lean
```
