# A finite obstruction for visible binary returns with flexible carries

## 1. Result

The [completed-return interface](binary-completed-returns.md) showed why
an obstruction for one prescribed carry word is insufficient: thirteen
prefix steps and the last recovery step allow either high carry while
preserving the same visible exterior blocks. This note retains all
those carry choices and allows the waiting gap to change at every return.

A return starts at `S_7=(low,high)=(6,96)`, follows the twenty-step
visible prefix to `K_7=(0,95)`, executes `k` waiting pairs, then resets
and recovers to `S_7`. The pair word is `DADADD A^(6+k)`, where `A=01`
and `D=11` specify the numeral-length overflows. Its length is `24+2k`
raw additions and its middle-width increase is `16+k`.

**Theorem.** Every actual finite binary integer satisfies both bounds:

1. It can execute at most **30** consecutive visible returns with `k=0`.
   If its initial middle has width at least 20, the bound is **29**.
2. It can execute at most **471** consecutive visible returns with
   `k` chosen independently from `{0,1}` at each return. If its initial
   middle has width at least 42, the bound is **469**.

These are upper bounds, not claims of attainment. All compatible
actual high carries are allowed. Palindrome avoidance is not assumed,
so the same bounds apply to nonpalindromic trajectories.

**Corollary.** An infinite sequence of completed visible returns in
this interface would have to use `k>=2` infinitely often. Every block
of 472 consecutive completed returns would contain such a gap. An
eventual tail using only gaps zero and one is impossible, even when
their order and the compatible free carries vary arbitrarily.

This does not exclude an infinite sequence with larger gaps, an
infinite wait that never completes another return, or an ordinary
trajectory that leaves the specified exterior interface. No new
Lychrel number or complete classification of binary trajectories is
claimed. The theorem strengthens the frozen fixed-carry obstruction
without changing any of its source files or claims.

## 2. Exact middle operations with the free carries retained

For a middle `(M,m)`, put `C=2^m` and

\[
T=M+R_m(M)+\alpha,
\]

where `R_m` retains exactly `m` bits and `alpha` is the low exterior
carry. The completed-return proof supplies the following operations:

| Operation | Domain | Resulting middle | Resulting width |
| --- | --- | --- | --- |
| `F_alpha` | every middle | `T` | `m+1` |
| `Z_alpha` | `T<C` | `T` | `m` |
| `L_alpha` | `T>=C` | `T-C` | `m` |
| `P_alpha` | `T<C` | `C+T` | `m+1` |
| `R_alpha` | `T>=C` | `T-C` | `m+1` |

The new symbol `R` names the second reset step; it differs from `L`
by retaining an additional leading zero. It is not a reversal symbol
when used as an operation label.

At an `F` step, the high exterior sum before the incoming carry is
even. Both high carries produce the same new high exterior, and the
inserted bit equals that carry. Thus the new middle is the **entire**
sum `T`; discarding the carry would give the wrong operation. In the
other operations the visible exterior fixes the high carry and the
inserted bit, giving the displayed domain and formula.

Let `PREF` denote the following complete indexed list of twenty
operations, in order:

| Index | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Operation | F0 | F0 | Z0 | F0 | F0 | F1 | Z0 | F1 | F1 | F1 |
| Index | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 |
| Operation | F1 | F1 | L1 | F1 | L1 | F1 | L1 | F0 | L1 | P1 |

A full visible return is exactly

\[
\mathrm{PREF}\;(L_0P_1)^k\;L_0R_1Z_0F_0.                 \tag{1}
\]

The `L_0P_1` pair is an actual wait. The suffix `L_0R_1` resets,
`Z_0` is the first recovery, and `F_0` is the last recovery. In
particular the last high carry is free; its possible value one must
not be excluded by importing the older prescribed recovery word.
Every compatible actual trajectory follows these operations, and
vice versa, by the exact column decomposition. The graph construction
below needs only the forward necessity.

## 3. Boundary relation for arbitrary finite middle length

Fix an inward width `r>=1`, put `B=2^r`, and suppose `m>=2r`.
Retain the low `r` middle bits as `u` and the high `r` bits as `v`.
These blocks are disjoint, possibly touching when `m=2r`. The remaining
central digits are left completely arbitrary.

Every raw operation has the low boundary successor

\[
u'=(u+R_r(v)+\alpha)\bmod B.                             \tag{2}
\]

Write its high boundary sum as

\[
s=v+R_r(u)+q,\qquad q\in\{0,1\}.                        \tag{3}
\]

The unknown central part supplies `q`. Both possible values are
allowed independently at every raw step. They need not both be
realizable by one evolving middle. The high boundary conditions are:

| Operation | Necessary domain | High successor `v'` |
| --- | --- | --- |
| F | every s | `floor(s/2)` |
| Z | `s<B` | `s` |
| L | `s>=B` | `s-B` |
| P | `s<B` | `B/2+floor(s/2)` |
| R | `s>=B` | `floor((s-B)/2)` |

For `F`, the complete high sum, including its outgoing carry, shifts
one place because the middle width grows. This gives `floor(s/2)`
without prescribing that outgoing carry. For `P` and `R`, the new
leading middle bit is respectively one and zero. For `Z` and `L`,
there is no width increase. The full middle high carry equals
`floor(s/B)`, so the domain tests are exactly the necessary high
carry tests.

Equations (2)--(3) and the table therefore contain every actual
successor. When the retained blocks touch, the actual central carry
is fixed by their neighboring columns, but retaining both values is
a safe enlargement. No converse actual-middle realization claim is
made for a boundary path.

Compose all raw relations in (1) to obtain `T_(r,k)`. For an allowed
gap set `G`, use the **union**

\[
T_{r,G}=\bigcup_{k\in G}T_{r,k}.                         \tag{4}
\]

Each edge represents one whole return, regardless of its length.
A new gap and new free carries may be chosen at every edge. The
construction never repeats one chosen carry word or one chosen order
of gaps. No palindrome filter is used.

## 4. Complete recurrent lifting

The width-zero graph is a single vertex with its self-loop. Given
retained vertices `(u,v)` at width `r-1`, enumerate all four lifts

\[
(u+a2^{r-1},\;2v+z),\qquad a,z\in\{0,1\}.               \tag{5}
\]

For every candidate source, compose every relation in (4), including
all intermediate states. Add an edge if its target is also a candidate
and the projected endpoint pair is a retained edge at the previous
width. The projection is

\[
\pi_r(u,v)=(u\bmod2^{r-1},\;\lfloor v/2\rfloor).          \tag{6}
\]

Projection of an actual return is a lower-width return with an allowed
gap, so this filter loses no actual recurrent path. The graph stores
the union of allowed macro edges; it does not require the same gap
label to be reconstructed in every relaxed layer. Omitting that extra
consistency only enlarges the represented paths and is safe for an
exclusion.

Compute the exact strongly connected components. Retain all edges
internal to components, and their endpoint vertices. Singleton
vertices with no self-loop are not retained. Every closed walk lies
inside these components. An infinite path in a finite graph eventually
stays in one cyclic component. Repeating this observation through the
finite sequence of lifts preserves every possible infinite actual
return trajectory once its middle is long enough.

For `G={0}`, the layer at `r=10` is edgeless. For `G={0,1}`, the
layer at `r=21` has four candidates and **two transient edges**; its
recurrent core is empty. The entire last graph need not be edgeless.
The complete flexible-gap layers are:

| r | Candidates | Return edges | Retained vertices | Maximum condensation rank | Supported path bound |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 4 | 12 | 3 | 1 | 469 |
| 2 | 12 | 36 | 4 | 2 | 468 |
| 3 | 16 | 84 | 7 | 1 | 466 |
| 4 | 28 | 405 | 15 | 1 | 465 |
| 5 | 60 | 908 | 22 | 2 | 464 |
| 6 | 88 | 1795 | 38 | 2 | 462 |
| 7 | 152 | 3929 | 47 | 3 | 460 |
| 8 | 188 | 5370 | 55 | 3 | 457 |
| 9 | 220 | 10204 | 50 | 4 | 454 |
| 10 | 200 | 12495 | 93 | 2 | 225 |
| 11 | 372 | 25010 | 126 | 2 | 223 |
| 12 | 504 | 33027 | 167 | 5 | 221 |
| 13 | 668 | 29020 | 97 | 6 | 108 |
| 14 | 388 | 9147 | 67 | 5 | 51 |
| 15 | 268 | 4749 | 66 | 3 | 23 |
| 16 | 264 | 4284 | 68 | 2 | 20 |
| 17 | 272 | 4054 | 38 | 4 | 18 |
| 18 | 152 | 1003 | 7 | 3 | 7 |
| 19 | 28 | 96 | 5 | 2 | 5 |
| 20 | 20 | 33 | 1 | 2 | 3 |
| 21 | 4 | 2 | 0 | 1 | 1 |

For `G={0}`, the respective candidate, edge and retained counts are:

```text
r:          1   2   3    4   5   6   7   8   9  10
candidates: 4  12  16   28  56  24  40  40  32  24
edges:     12  36  80  357 173 112 190 180  42   0
retained:   3   4   7   14   6  10  10   8   6   0
bounds:    29  28  26   25  11   9   8   6   1   0
```

The first two free-carry layers differ from the old prescribed-carry
certificate. The deeper counts agree, but agreement of counts is not
used as a proof shortcut: every new edge is independently recomputed.

## 5. Finite bounds include transient components

Empty recurrence alone does not give the stated finite bounds, since
lower layers discarded transient edges. The weighted condensation
argument explicitly counts them.

Suppose the middle is at least `2r_max` bits throughout. Let `B_(r+1)`
bound every supported path in the next candidate graph. In the
width-r condensation DAG, give each cyclic component cost
`B_(r+1)` and each acyclic singleton cost zero. A run inside a cyclic
component lifts, via (5)--(6), to a path in the next candidate graph.
It therefore has at most that component's cost. A transition between
components consumes one return; a condensation path never revisits
a component. Consequently the exact safe recurrence is

\[
d(C)=c(C)+\max\left(\{0\}\cup
\{d(P)+1:P\longrightarrow C\}\right),\qquad
B_r=\max_C d(C).                                          \tag{7}
\]

At the final layer there are no cyclic components. Formula (7) is
then simply the longest path in its DAG: zero for the edgeless
`G={0}` layer, and one for the `G={0,1}` layer. Computing backwards
gives the bounds 29 and 469 in the preceding tables. These constants
may overestimate attainability because different component maxima
need not be compatible; that makes them safe upper bounds.

Each completed return increases the middle width by at least sixteen.
Two initial returns therefore ensure width at least 20, and three
ensure width at least 42, even from an empty middle. Discarding those
initial returns gives

\[
2+29=31,\qquad3+469=472.                                  \tag{8}
\]

The growth also ensures that any hypothetical infinite return tail
eventually satisfies the disjointness requirement. These are conservative all-length bounds using only growth and the
complete boundary graphs. The following exhaustive initial-width lemma
reduces each transient allowance by one; it does not change any graph
or the supported path bounds 29 and 469.


### 5.1. Complete short-middle controls sharpen the transient allowance

Enumerate every middle value at every specified initial width from zero
through ten: exactly `1+2+...+2^10=2047` inputs, including all leading
zeroes and the empty middle. Test both complete visible words `k=0`
and `k=1`. No palindrome filter is applied. The exact outcomes are:

| Initial width | Middles completing gap zero | Middles completing gap one |
| --- | --- | --- |
| 0 through 8 | none | none |
| 9 | none | 28, 52, 88, 112 |
| 10 | none | none |

This is an exhaustive finite lemma, not a sampled trajectory claim.
The producer evaluates the exact completed-return middle map with at
most one waiting loop. The independent validator constructs the full
integer `(96 << (m+7)) + (M << 7) + 6`, reverses its complete binary
word, and checks each prescribed visible exterior and length change.
It checks 4,094 full-integer word attempts, two per initial middle.
The certificate retains every width's complete success list; altered
success lists are rejected by a focused test.

For gap zero, any trajectory completing even one return must initially
have `m>=11`. After that first return its width is at least 27, and
therefore at least 20. The remaining trajectory permits at most 29
returns by the complete graph proof. Thus its total is at most

\[
1+29=30.                                                  \tag{9}
\]

For gaps zero and one, suppose at least two returns complete. If the
initial width is at least eleven, those two returns bring it to at
least `11+16+16=43`. Otherwise the finite lemma forces initial width
nine and first gap one. Its width after the first return is then
`9+17=26`, and after the second is at least `26+16=42`. In either
case the width threshold of the second graph is reached after two
returns. The total is consequently at most

\[
2+469=471.                                                \tag{10}
\]

A trajectory completing fewer than the specified initial returns
already satisfies these bounds. The finite lemma supplies a rigorous
initial-width implication; all later widths and all possible return
sequences remain covered by the boundary proof. The larger 31 and 472
bounds in (8) remain valid intermediate results, while (9)--(10) are
the final theorem. No claim that these final bounds are optimal is made.

## 6. Positive controls, failed directions and resource scope

The actual seed `25205638`, with middle `311/11`, completes a
nonpalindromic gap-zero return in 24 additions. It changes prefix
carries at indices 0, 1, 3 and 5 relative to the old fixed word.
The actual seed `25171462`, with middle `44/11`, completes a
nonpalindromic gap-one return in 26 additions and changes the carry
at prefix index 17. Both are frozen controls from the completed-return
package. Their complete visible paths independently define the two
walks used by the new validator. The new obstruction includes these
previously omitted carry choices and does not claim an individual
return is impossible.

The waiting padding identity cannot be extended to completed returns:
the frozen `255/8` reset examples already change prefix compatibility
under padding. No padding normalization or inferred repeated-word
identity is used here. The successful route instead composes the
entire actual visible return while retaining both allowed high carries.

Initial discovery used a width-20 stopping point for `G={0,1}`. Its
last graph retained one vertex, so that run was incomplete. A targeted
extension computed the next four-candidate layer and found an empty
recurrent core at 21. The durable certificate requests exactly the
21 necessary layers and retains a 1,000-candidate cap. Its largest
layer has 668 candidates. This is a new relation including all free
carries; no old graph or bound file was modified.

Two broader finite-gap probes remain inconclusive at that same
1,000-candidate cap:

| Allowed gaps | Last complete width | Candidates in last complete layer | Last complete edges | Last retained vertices | Next candidates |
| --- | ---: | ---: | ---: | ---: | ---: |
| `{1,2}` | 11 | 724 | 109336 | 271 | 1084 |
| `{0,1,2,3,4}` | 11 | 792 | 169621 | 296 | 1184 |

The next layer was not computed in either probe; the candidate cap
was not raised. These are discovery observations, not independently
validated exclusion certificates. Their surviving relaxed states do
not prove any actual infinite orbit. The packaged theorem uses only
the two fully closed graphs for `{0}` and `{0,1}`. In particular,
there is no argument here that all bounded-gap families are excluded
or that an infinite orbit must have unbounded gaps.

The earlier arbitrary-gap projection barrier remains applicable:
allowing arbitrarily long waits lets relaxed boundary return times
escape with width. The present finite-gap result does not contradict
that barrier and does not resolve coherent unbounded returns.

## 7. Independent validation

The producer uses the inward formulas (2)--(3). The validator imports
no producer arithmetic and instead embeds each candidate boundary into
full exterior blocks of width `7+r`. If the old retained state is
`(u,v)` and the visible exterior is `(X,Y)`, those larger blocks are

\[
X+128u,\qquad Y2^r+v.
\]

It reverses these complete blocks, adds each possible central carry,
performs any numeral overflow, and retains a result precisely when
its seven outer bits and overflow match the next visible row. It does
**not** constrain the projected high carry to the carry of the witness
that supplied that row. This reconstructs every necessary successor,
including all free carry choices, without using the inward operation
table.

For every candidate source and each allowed gap, it composes all raw
relations independently and compares the complete target edge set and
all phase-reachable cardinalities. Every recorded SCC is checked by
reachability in both directions, and every intercomponent edge must
strictly increase the recorded rank. These conditions prove the exact
partition; the rank values and weighted distances are then independently
recomputed using incoming edges. Both broad growth bounds and their refinements using the complete
short-middle controls are checked.

Focused tests compare every one-step relation through inward width
four with full exterior arithmetic, including all retained states.
They also embed actual finite middles with touching and separated
blocks and check the necessary relation directly. Deliberately reduced
caps must stay incomplete and produce no uniform bound. Altering a
recorded edge or the bound must be rejected.

```bash
python3 scripts/certify_binary_flexible_returns.py
python3 scripts/validate_binary_flexible_returns.py
python3 -m unittest tests.test_binary_flexible_returns -v
```

The compressed certificate stores every candidate state, return edge,
phase cardinality, SCC, condensation rank and bound. All files use the
new `binary_flexible_returns` prefix. Source hashes bind the new package
and frozen prerequisites. The proof applies to all finite middles;
the computation is a complete finite certificate for the stated
relations, with explicit limits for every unresolved broader probe.
