# How long can a constant middle persist in base seven?

**English** · [简体中文](seven-window.zh-CN.md) · [Topic index](topics.md)

Take any positive integer. Reverse its base-seven digits and add, continuing
even after palindromes. **Infinitely often, every run of one repeated digit
is shorter than 13/15 of the word.** At those same times, a run exactly
centred in the word is shorter than 11/15 of it.

This rules out a particular way to construct a Lychrel number in base seven.
A single constant middle cannot keep growing between two bounded ends,
even if the ends and the repeated digit vary at every step. This leaves
open the existence of base-seven Lychrel numbers. Two different growing
runs, nonconstant repeated blocks and general trajectories require separate
arguments. The earlier [alternating-overflow obstruction](temporal-center.md)
covers some of those blocks under a different hypothesis.

## 1. Two pairs suffice

Number positions from 0 at each end. Write $x_j$ for the digit at depth
$j$ from the low end, $y_j$ from the high end, and $D$ for the width.
Call a term **aligned at depth $W$** when

```math
D\ge W+2,\qquad x_W=y_W=x_{W+1}=y_{W+1}.
```

Positions may overlap. Digits closer to the centre can be arbitrary.
The common digit may change between terms.

**Window theorem.** If all $N+1$ terms from time 0 through time $N$
are aligned at a fixed depth $W$, then

```math
N\le 11W+2.
```

A window may start anywhere in the trajectory. The constant 2 is needed
at $W=0$. The first three words in the following example are aligned,
and the fourth fails because its two outer pairs have different digits.

```math
11_7\ \longrightarrow\ 22_7\ \longrightarrow\ 44_7\ \longrightarrow\ 121_7.
```

There is a stronger version for symbolic families. One may replace an
output by a different integer of any width at least $W+2$ before the
next addition, provided both words agree on their outer $W+2$ digits
at each end. The proof reads exactly those digits. See
[`Seven.window_bound` and `Seven.orbit_bound`](../formal/SevenWindow.lean).

In particular, take phase words $U_t d_t^k V_t$ where both ends have
length at most $W$ and the exponent means repetition. Suppose every
phase has just one actual addition taking such a word to the next
phase, with both run lengths at least $W+2$. Require canonical words,
with positive leading digits. At a shared phase the two lengths need
not be the same. Their outer $W+2$ digits agree, so any $11W+3$ such
links in succession are impossible. This excludes **all periods, all
growth schedules and all finite end widths** in the
[one-run model](one-run-boundary-dynamics.md). The
[formal statement](../formal/SevenShapes.lean) also covers a nonperiodic
list of phases. A finite initial segment before the proposed pattern
makes no difference.

## 2. What the two pairs tell us

A prime denotes the next word. Let $c_j$ be the carry into low column
$j$ and $h_j$ the carry out of high column $j$ towards the leading end.
The growth bit $g=h_0$ records whether a new leading 1 appears.
Put $q_j=x_j+y_j$. The column equations are

```math
q_j+c_j=7c_{j+1}+x'_j,\qquad
q_j+h_{j+1}=7h_j+y'_{j+g}.
```

If $d$ and $d'$ are the two common digits at consecutive times, the
two low equations at $W,W+1$ force identical carries. Their differences
are bits differing by a multiple of 7. The high equation at $W$ then gives

```math
c_W=h_W=h_{W+1},\qquad d'+6c_W=2d.
```

In particular $d'$ is even. From time 1 onward, the digit either stays
at 0, stays at 6, or alternates between 2 and 4. In the alternating
case set $i=\lfloor 2d/7\rfloor$. At depth $W$ both carries equal $i$.

**The two extreme cases.** Suppose the common digit from time 1 is
$e=0$ or $6$. Follow the deepest $j<W$ with $q_j\ne 2e$. Such a pair
exists by time 2 whenever the window lasts that long. A leading digit
is positive, and a pair of sixes at the outside produces low digit 5.
The next pair inward has sum $2e$. For $e=0$, a carry into that pair
makes its next low digit 1. Otherwise the next high digit at $j+g$
is positive. For $e=6$, absence of a carry makes the next low digit
of the inner pair 5. Otherwise the next high digit at $j+g$ is below 6.
Thus a differing pair survives at depth at least $j+g$.

With no growth the outer sum $s=q_0$ at least doubles. Give it a score
of 0, 1, 2 or 3 in the ranges 1, 2–3, 4–7 and 8–12. Four times the
depth of the deepest differing pair plus this score increases at each
addition and is at most $4W-1$. Hence $N\le 4W+1$.
[Lean proof for the extreme cases](../formal/SevenExtreme.lean)

## 3. Propagating the alternating carries

At every depth store a label $(g,c_j,w_j)$ where

```math
w_j=
\begin{cases}
h_j & g=0,\\
y'_j+1-h_j & g=1.
\end{cases}
```

Call a label stable if it equals $(g,i,i)$ without growth or
$(g,i,d'+1-i)$ with growth. The cut at $W$ is stable from time 1.
The exterior at 0 has $c_0=0$ and $w_0=g$.

**Local lemma.** Suppose the cut at $j+1$ is stable for twelve consecutive
transitions of the alternating interval. The cut at $j$ is stable at
transition 7, numbering the transitions 0 through 11.

Here is the finite check. A vertex initially stores $(i,s)$, where
$s$ is the outer sum. If $f$ is the carry into the leading column,
then $g=\lfloor(s+f)/7\rfloor$, the next phase is $1-i$ and

```math
s'=(s\bmod 7)+
\begin{cases}
s+f & g=0,\\
1 & g=1.
\end{cases}
```

The two choices of $f$ coincide for $s\ge7$. The resulting 36 edges
carry the stable labels. Extend a path by one pair towards the outside.
On an edge with inner label $(g,C,w)$ choose a sum $q$ and bit $c$.
Require $q+c=7C+x'$ for a digit $x'$. Without growth, divide $q+w$
by 7 to obtain the new offset and $y'$ as quotient and remainder.
With growth, require $q+1=7h+w$ for a bit $h$, allow any digit $y'$,
and use offset $y'+1-h$. Append $q$ to the source vertex and $x'+y'$
to the destination. These rules follow from the two column equations.

At the first extension require a changed label at time 7. Every real
counterexample must give such a path. At each layer remove edges that
do not belong to a path across the entire time interval. An exterior
path would have $c=0$ and offset $g$ on every edge. None exists in the
first four layers. For another extension we may shorten the time
interval on the right, since any full path would still have that prefix.
At layer five even the shortened path is impossible.

| Layer towards the outside | Transitions kept for the test | Edges tested | Edges on complete paths |
|---:|---:|---:|---:|
| 1 | 12 | 5,616 | 1,096 |
| 2 | 9 | 4,148 | 830 |
| 3 | 8 | 7,332 | 1,476 |
| 4 | 7 | 6,088 | 736 |
| 5 | 3 | 108 | 0 |

The [Lean checker](../formal/SevenStrip.lean) verifies a colour for each
vertex at each time. Colour 0 has no prefix and colour 3 has no suffix.
On a full path the colours are 1 or 2, starting at 1 and ending at 2.
A transition from 1 to 2 cannot be exterior. In the last layer such a
transition is forbidden on every edge. The checker regenerates the edges
from [the digit rules](../formal/SevenGraph.lean).

**Iteration.** Each layer costs seven transitions on the left and four
on the right. Of the $N-1$ transitions from time 1, at least
$N-1-11W$ remain stable at the outside if this number is positive.
Two consecutive stable transitions there would need $c_0=1$ on one
of them, an impossibility. This proves the window theorem.
[Propagation in Lean](../formal/SevenAlternation.lean)

## 4. From time to a fraction of the digits

If $D_t$ is the width after $t$ additions, then

```math
t-3\le 3(D_t-D_0),\qquad 2(D_t-D_0)\le t+3.
```

For the first inequality use the score above. For the second, give
$s=1,\ 2\text{–}3,\ 4\text{–}6,\ 7,\ 8\text{–}12$ scores
$3,2,1,2,0$ respectively. The outer sum rule gives a score increase of
at least $1-3g$ for the first score and $2g-1$ for the second.
Both scores lie between 0 and 3. Sum over the steps.
[Length proof](../formal/SevenLength.lean)

For any sufficiently large $W$, wait until the width first reaches
$2W+2$. This happens because the width grows without bound in steps
of at most one. Within $11W+3$ further additions alignment must fail.
The width $D$ then satisfies $2D\le15W+10$. For any constant run
leaving $a$ digits on one side and $b$ on the other, alignment would
hold if both were at most $W$. Consequently

```math
2D < 15\max(a,b).
```

The run has length $D-a-b<13D/15$, or less than $11D/15$ if $a=b$.
Taking larger $W$ produces arbitrarily late examples. The
[formal proof](../formal/SevenObstruction.lean) also bounds the waiting
time from any given stage. These estimates do not assert optimality.

## 5. Reproduction

```sh
python3 -B -I scripts/seven.py
xmake -j4 seven_layers
python3 -B -I scripts/seven.py --native build/native/seven_layers
python3 -B -I scripts/seven.py --lean
```

[Python](../scripts/seven.py) regenerates the [23,292 edge tests](../results/seven.json)
and the [colour tables](../formal/SevenStripData.lean).
[Independent C++ code](../scripts/seven_layers.cpp) chooses output digits
first and keeps the whole graph. At five layers it checks
[13,766,402 edges](../results/seven_raw.json). With seven earlier and four
later transitions no marked path survives. Every choice with ten earlier
and later transitions in total admits a path in that relaxed five-layer
graph. Such a path need not come from actual integers.

The final command requires Lean 4.35.0, `leanexport`, `leanchecker` and
`nanoda_bin`. The [export report](../results/seven_lean.json) includes
the theorem statements. Erasing a colour table and substituting a
numeral for the exported proof are separate negative controls.
