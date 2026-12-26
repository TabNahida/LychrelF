# An all-length obstruction to repeating one binary return

**English** · [简体中文](binary-middle-recurrence.zh-CN.md) · [Topic index](topics.md)

## 1. Result and exact scope

The [finite-middle compatibility result](binary-return-compatibility.md)
exhibits the actual seed `201487878`, whose width-seven exterior follows
one complete carry-labelled return with pair word

```math
W=DADADD\,A^6,\qquad A=01,\quad D=11.
```

It consists of 24 additions and increases the middle width by 16. Its
exterior starts and ends at `(low, high) = (6,96)`. The seed completes
this particular walk once; its next attempt fails. That single failed
attempt did not exclude another initial middle.

**Theorem.** No finite initial middle, of any length or value, can
realize this same prescribed carry-labelled width-seven walk more than
29 consecutive times. If its initial middle width is at least 20, it
can realize at most 27 consecutive copies.

The constants are certified upper bounds, not claims of attainment.
The theorem also excludes an eventual infinite repetition of this
particular exterior walk. It permits arbitrary changes of the deeper
digits between returns; no temporal period of those digits is assumed.

This is **not** an exclusion of every trajectory with overflow word
`W`, every normalized return, another carry assignment at width seven,
or a sequence with changing double gaps. It does not prove that any
integer eventually reaches a palindrome. Palindromicity is irrelevant
to this obstruction: every actual trajectory must leave this prescribed
walk within the stated bound, whether or not it has met a palindrome.

## 2. The prescribed controls

Let the exterior width be seven, with `B=128`. The exact middle
recurrence from the previous result is

```math
T=M+R_m(M)+\alpha,\quad h=\lfloor T/2^m\rfloor,
\qquad M'=T-h2^m+e2^m,\quad m'=m+\delta. \qquad\text{(1)}
```

Here `alpha` is the carry leaving the low exterior block, `h` is the
carry entering the high exterior block, `delta` records numeral
overflow, and `e` is the high-block bit inserted at the front of the
middle. We set `e=0` when `delta=0`. Reversal retains the given width,
including leading zeroes.

For the fixed exterior walk, all four controls are prescribed:

| Raw index | Low carry alpha | High carry h | Overflow delta | Inserted bit e |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 1 | 0 |
| 1 | 0 | 0 | 1 | 0 |
| 2 | 0 | 0 | 0 | 0 |
| 3 | 0 | 0 | 1 | 0 |
| 4 | 0 | 0 | 1 | 0 |
| 5 | 1 | 0 | 1 | 0 |
| 6 | 0 | 0 | 0 | 0 |
| 7 | 1 | 1 | 1 | 1 |
| 8 | 1 | 1 | 1 | 1 |
| 9 | 1 | 1 | 1 | 1 |
| 10 | 1 | 1 | 1 | 1 |
| 11 | 1 | 1 | 1 | 1 |
| 12 | 1 | 1 | 0 | 0 |
| 13 | 1 | 1 | 1 | 1 |
| 14 | 1 | 1 | 0 | 0 |
| 15 | 1 | 1 | 1 | 1 |
| 16 | 1 | 1 | 0 | 0 |
| 17 | 0 | 1 | 1 | 1 |
| 18 | 1 | 1 | 0 | 0 |
| 19 | 1 | 0 | 1 | 1 |
| 20 | 0 | 1 | 0 | 0 |
| 21 | 1 | 1 | 1 | 0 |
| 22 | 0 | 0 | 0 | 0 |
| 23 | 0 | 0 | 1 | 0 |

The producer derives the table from the frozen all-width return
construction. The independent validator instead reconstructs the
24 actual integer additions of the saved witness, and reads each
boundary carry directly from their sums. These two derivations agree.

## 3. Retaining both ends of an arbitrarily long middle

Fix `r >= 1`, put `K=2^r`, and suppose `m >= 2r`. Retain the low
`r` bits of the middle as `u` and its high `r` bits as `v`. Both range
from zero through `K-1`; neither must have a leading one. The rest of
the middle is left arbitrary, including an empty central part.

For a raw step with controls `(alpha,h,delta,e)`, the exact necessary
boundary relation is

```math
u'=(u+R_r(v)+\alpha)\bmod K, \qquad\text{(2)}
```
```math
s=v+R_r(u)+q,\qquad q\in\{0,1\},\qquad
\lfloor s/K\rfloor=h,\qquad z=s-hK, \qquad\text{(3)}
```
```math
v'=\begin{cases}
z,&\delta=0,\\
eK/2+\lfloor z/2\rfloor,&\delta=1.
\end{cases} \qquad\text{(4)}
```

To derive (2), take the low `r` columns of (1). The reversed high
middle block contributes `R_r(v)` there and `alpha` enters its first
column. Equation (3) is the high `r` columns: the unknown central
part supplies a carry `q`, and the outgoing carry must equal the
prescribed `h`. On an overflow, (1) prepends the bit `e` to the
middle. Its new high `r` bits are therefore `e` followed by the first
`r-1` bits of `z`, which is exactly (4). This remains true for `e=0`;
the new leading zero must not be removed.

For `r=1`, (4) specializes to `v'=e` at each overflow. Thus the
overflow steps repeatedly reset the next inward high bit, rather than
allowing it to evolve independently. This was the structural reason
to compose complete returns while retaining the prescribed carries.

The relation is an overapproximation. We allow either `q` at every
step, even when the actual central part would force just one. In
particular, when the middle length is `2r`, its two retained blocks
touch, and the actual high incoming carry is already fixed by the
low block's outgoing carry. Keeping both possible values is harmless
for an exclusion. No sufficiency claim for an actual middle follows
from (2)--(4).

Compose all 24 relations, retaining every branch, to obtain a finite
return relation `T_r` on the `K^2` boundary states `(u,v)`. Each path
uses exactly one full return; there is no cutoff on the unretained
middle length and no sampling of its values.

## 4. Complete recurrent lifting at return boundaries

The width-zero graph consists of one vertex and its loop. Given the
retained graph at width `r-1`, extend every vertex `(u,v)` by all
four possible inward bits:

```math
(u+a2^{r-1},\ 2v+z),\qquad a,z\in\{0,1\}. \qquad\text{(5)}
```

For every resulting candidate source, compute its entire `T_r` image
using (2)--(4). Keep a return edge only if its target is also a
candidate and its source-target projection

```math
\pi_r(u,v)=(u\bmod2^{r-1},\lfloor v/2\rfloor) \qquad\text{(6)}
```

is a retained return edge at width `r-1`. Intermediate raw-step
states are unrestricted. A previously retained macro edge is not a
commitment to one particular intermediate path.

Compute the strongly connected components (SCCs) and retain exactly
the edges whose endpoints are in the same SCC. Retain their endpoint
vertices. Singleton vertices without self-loops are discarded.

Every higher-width return path projects to a lower-width return
path: these are the same exact exterior column additions with fewer
columns retained. Every edge of a closed walk is internal to an SCC.
Consequently (5) contains every extension of every recurrent state,
and the projection filter loses no higher-width cycle. The method
allows cycles with any number of returns and infinite nonperiodic
paths; it never assumes that the inward bits themselves return after
one copy of `W`.

The complete graphs are small:

| Inward width r | Candidates | Return edges | Retained vertices | Maximum condensation rank | Supported path bound B_r |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 4 | 2 | 1 | 1 | 27 |
| 2 | 4 | 16 | 4 | 0 | 26 |
| 3 | 16 | 80 | 7 | 1 | 26 |
| 4 | 28 | 357 | 14 | 3 | 25 |
| 5 | 56 | 173 | 6 | 2 | 11 |
| 6 | 24 | 112 | 10 | 1 | 9 |
| 7 | 40 | 190 | 10 | 2 | 8 |
| 8 | 40 | 180 | 8 | 4 | 6 |
| 9 | 32 | 42 | 6 | 1 | 1 |
| 10 | 24 | 0 | 0 | 0 | 0 |

At `r=10`, the candidate return graph has no edges. If an infinite
actual trajectory repeated the prescribed walk, its growing middle
would eventually have length at least 20. At each fixed inward width,
its return states would eventually lie in a cyclic SCC. Repeatedly
applying this fact through the ten layers contradicts the last row.
This already proves the infinite obstruction. The next section
controls finite transients too.

## 5. A finite bound that does not ignore transient components

An empty recurrent graph alone does not bound the trajectory merely
by the last graph's vertex count: lower layers have discarded
transient edges. An actual finite trajectory may use those edges.
We account for them explicitly.

Assume throughout a segment that the actual middle has length at
least 20. Its retained blocks are then disjoint at all ten widths.
Let `B_r` bound the length, in complete returns, of any actual path
represented in the width-`r` candidate graph and supported by the
remaining inward layers.

Contract the SCCs of that graph to its condensation DAG. A path
visits each SCC at most once. A run internal to a cyclic SCC lifts
to a path in the width-`r+1` graph: all its endpoints are retained,
and every projected macro edge is retained. Its length is therefore
at most `B_(r+1)`. An acyclic singleton has no internal edge. Each
edge between components consumes one complete return.

For each component `C`, define its cost

```math
c(C)=\begin{cases}B_{r+1},&C\text{ contains a cycle},\\
0,&\text{otherwise}.
\end{cases}
```

Evaluate the following recurrence in a topological order:

```math
d(C)=c(C)+\max\bigl(\{0\}\cup
\{d(P)+1:P\longrightarrow C\}\bigr),\qquad
B_r=\max_C d(C). \qquad\text{(7)}
```

At the last layer no cyclic component remains, so all costs are
zero and (7) is the longest path of its acyclic graph. Here there
are no edges at all, giving `B_10=0`. Induction proves (7) as an
upper bound for all actual paths under consideration. It can
overestimate attainability because it combines separate maxima,
which is acceptable for this obstruction.

Working outwards gives

```text
r:    10  9  8  7  6   5   4   3   2   1
B_r:   0  1  6  8  9  11  25  26  26  27
```

Every initial middle of width at least 20 starts in the four-state
width-one candidate graph, so it permits at most 27 consecutive
prescribed returns. Every complete return increases the middle
width by 16. From an arbitrary nonnegative initial width, two
returns suffice to make it at least 32, and hence at least 20.
Discarding these two returns and applying the bound gives `2+27=29`.
Equivalently, completing 30 consecutive prescribed copies is
impossible. This does not bound how often the same walk might occur
with other behavior in between.

As a coarser check, if `R_r` is the maximum condensation rank, then

```math
B_r+1\le (R_r+1)(B_{r+1}+1).
```

The product of `R_r+1` across the ten layers is 2880. This gives
2879 returns after disjointness and 2881 from arbitrary width.
Equation (7) improves it to 29 by counting which components are
cyclic, rather than charging every component for a long internal
run. Neither upper bound is inferred from observed numerical
trajectory lengths.

## 6. Routes considered, failures, and resource scope

The earlier idea of excluding a single reset is already refuted
by the uniform nonpalindromic reset family. The earlier idea of
requiring monotone zero-buffer depth is refuted by actual decreasing
returns. Both counterexamples remain valid. This proof instead
retains one entire prescribed sequence of both boundary carries
and all inserted bits, across successive returns.

An initial formulation kept every raw temporal phase as part of
the state and lifted the fixed width-seven cycle inward. It reached
an empty recurrent core at total exterior width 17. Its retained
vertex counts at total widths 8 through 17 were

```text
29, 80, 160, 261, 248, 354, 376, 205, 74, 0.
```

That discovery used maximum total width 40 and a 100,000-candidate
cap; it closed before either cap. It was not a scan of the
unrestricted overflow schedule or the arbitrary-gap language.
The 24-step macro composition above removes the redundant temporal
phase bookkeeping and gives the smaller complete certificate.
The raw-phase discovery is not a proof dependency and is not
independently replayed by this package.

The macro discovery first used maximum inward width 15 and closed
at 10; the durable producer requests exactly widths 1 through 10
with a 1,000-candidate cap per layer. Its largest candidate set has
56 states. Each source image is computed through all 24 raw steps
with every central carry allowed by (3). Exhaustion of the width
or candidate cap returns an explicit incomplete status and never
produces an obstruction or a finite path bound. No numerical
middle-length range is searched, and no existing graph cap is
raised.

The result does not close the larger structural problem. To apply
this strategy to variable double gaps, the control word itself
must become variable while preserving a finite sound relation.
The previously proved all-width local returns show why simply
discarding those compatibility constraints cannot settle that
problem. No indefinitely compatible growing middle family has
been found here.

## 7. Independent validation and reproduction

The certificate saves every candidate state, every return edge,
the complete SCC partition and condensation ranks, all 25
phase-reachable-set sizes for each source, the weighted distances
from (7), and the two finite bounds.

The independent validator imports no package arithmetic or SCC
routine. For each raw transition it embeds `(u,v)` into full
exterior blocks of width `7+r`, reverses those blocks by positional
bit sums, and uses exact addition. It checks the carry projected
into the original seven high columns, composes every allowed
branch, and regenerates every macro edge. This is separate from
the producer's inward formulas (2)--(4).

For every claimed SCC, the validator checks reachability from one
vertex in both directions. Every edge between components must
strictly increase the recorded rank. Together these checks prove
the exact component partition. It then independently recomputes
both the longest condensation ranks and the incoming-edge version
of (7), verifying all per-component distances and the final bound.

Focused tests additionally compare every inward one-step relation
at widths one through four against full exterior arithmetic,
check the necessary relation against actual finite-middle sums
including touching blocks and leading zeroes, and reject a missing
macro branch or a changed finite bound. Forced incomplete caps
must remain incomplete. The old actual 24-step return supplies
a positive control for finite realizability throughout the audit.

```bash
python3 scripts/certify_binary_middle_recurrence.py
python3 scripts/validate_binary_middle_recurrence.py
python3 -m unittest tests.test_binary_middle_recurrence
```

The new files use the `binary_middle_recurrence` prefix. Source
hashes bind these files and the frozen dependencies. All earlier
proof packages are unchanged. The durable theorem is an
all-middle-length obstruction with a finite explicit bound for
one prescribed return; it is not a longer finite-search claim
or a new Lychrel construction.
