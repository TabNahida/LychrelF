# Exactly three full traversals of the base-19 four-cycle are possible

**English** · [简体中文](base19-nonstationary-cycle-bound.zh-CN.md) · [Topic index](topics.md)

Use the retained-width auxiliary map $Q$ in base 19. Suppose the
first genuine radial pair remains 16, and the second pair follows

```math
24\longrightarrow25\longrightarrow27\longrightarrow32\longrightarrow24.
```

Across all finite source widths with two genuine radial pairs, a
consecutive segment can traverse this four-cycle at most **three full
times**. Three full traversals actually occur. A full traversal means
four maps returning to the same cycle phase; it is not merely a count
of four displayed states.

More precisely, the following bounds count consecutive maps that follow
the prescribed cycle while preserving the head:

| Initial second pair | Uniform upper bound on cycle maps | Attained map count |
|---:|---:|---:|
| 24 | 13 | 9 |
| 25 | 12 | 12 |
| 27 | 11 | 11 |
| 32 | 10 | 10 |

The exact optimum for starting phase 24 is left open. The other three
map bounds, and the maximum of three complete traversals, are sharp.
This result concerns one uninterrupted segment of this particular
cycle. It does not exclude other transitions, later re-entry, or
arbitrary persistent-head histories.

## A three-traversal actual trajectory

Start with the width-nine low-first digit word

```math
[16,18,8,0,12,0,0,7,0].
```

Its second radial sums at times zero through twelve are

```math
25,27,32,24,25,27,32,24,25,27,32,24,25.
```

All thirteen states have head 16, so these are twelve actual consecutive
cycle maps, closing three full traversals. The next two second sums
are 28 and 16; the head first changes to 15 at time fifteen. The source
is an arbitrary finite retained word. No width-three or width-four
kernel ancestry is asserted.

Additional actual witnesses attain eleven maps from initial second
pair 27 and ten from 32. Their width-nine initial words are respectively

```math
[16,18,18,18,17,0,6,9,0],\qquad
[16,18,18,3,7,0,2,14,0].
```

The width-seven word $`[16,18,10,18,0,6,0]`$ attains nine maps from
24. Its second sums are
$24,25,27,32,24,25,27,32,24,25$ before it leaves the cycle.
These improve the frozen two-traversal control in
[odd-persistent-head-second-pair.md](odd-persistent-head-second-pair.md).
The new report retains every digit of all four trajectories through
their first head change, together with both addition-carry arrays.

## A complete graph with arbitrary finite interiors

For sources with at least five genuine pairs, retain the prefix

```math
(16,X,A_2,A_3,A_4),\qquad
X\in\{24,25,27,32\},\quad0\le A_i\le36.
```

This gives exactly $4\cdot37^3=202{,}612$ vertices. There are no
additional third-pair restrictions and no preceding-image assumption.
An edge keeps all five output pairs and requires the output second
pair to be the next phase of the displayed cycle.

The interior's outgoing first and second carries may each be zero or
one. All four choices have actual finite-tail representatives. In the
six-bit summary convention of
[the finite-tail closure lemma](critical-prefix-entry-languages.md),
the low-first tails

```math
[0],\quad[0,10],\quad[1,18],\quad[18]
```

have constant summaries `000000`, `011011`, `100100`, `111111`.
Consequently the union over these four summaries is exactly the
unrestricted one-step prefix relation. It contains every actual
finite-interior edge. Conversely each individual edge can be closed
with a finite tail. Successive abstract edges are not assumed to use
one compatible evolving interior.

The verifier implements this relation twice. One implementation wraps
the six-bit interior responses through the five pairs. The other solves
the raw four-column carry equations, beginning at both legal roots and
accepting every final carry state. It compares the **entire output set**
for every one of the 202,612 source vertices, before restricting edges
to the prescribed cycle. This checks the boundary-summary construction
without sharing its wrapping equations.

The resulting graph has exactly 210,826 edges and is acyclic. The
report supplies one nonnegative integer rank for every vertex. Sinks
have rank zero; every other rank satisfies

```math
r(v)=1+\max_{v\to w}r(w).
```

Thus ranks decrease strictly on every edge, and bound the number of
remaining edges in any path. The largest ranks at initial phases
$24,25,27,32$ are respectively $13,12,11,10$. The report also
retains abstract paths attaining these graph bounds; their complete
temporal realizability is not claimed.

If an actual source width is at least ten, all later widths remain
above this threshold. Its five-pair prefixes therefore trace a path
in this graph throughout the prescribed cycle segment. This proves
the stated phase bounds for every such source, with no upper bound on
the width or value of its interior.

## Complete short-center boundary

For initial widths four through nine, the verifier checks every radial
profile with the required first two pairs. It ranges over every other
pair sum in $0,\ldots,36$, and over every middle digit in
$0,\ldots,18$ when the width is odd. One legal digit splitting
per profile suffices: $N+R(N)$, hence its actual next $Q$
word, depends only on these pair sums and the middle digit.

This is exactly 112,560 profiles, with the following maximum numbers
of consecutive cycle maps:

| Source width | Initial 24 | Initial 25 | Initial 27 | Initial 32 |
|---:|---:|---:|---:|---:|
| 4 | 0 | 0 | 2 | 1 |
| 5 | 5 | 7 | 7 | 6 |
| 6 | 5 | 4 | 6 | 6 |
| 7 | 9 | 8 | 7 | 6 |
| 8 | 9 | 8 | 7 | 6 |
| 9 | 9 | 12 | 11 | 10 |

These complete boundary calculations satisfy the same phase bounds as
the unrestricted five-pair graph. Widths below four have no genuine
second pair; a segment begins only after that pair exists. Together,
the finite boundary and the graph prove the bounds for all eligible
finite source widths. In particular, sixteen maps would be needed for
four full traversals, but every phase bound is smaller than sixteen.
The twelve-map actual witness proves that three full traversals are
possible, establishing the exact traversal count.

## Reproduction and scope

Run `python3 -B scripts/verify_base19_nonstationary_cycle_bound.py`.
It writes only
[the new report](../results/base19_nonstationary_cycle_bound.json),
including the rank certificate, a canonical edge hash, complete boundary
histograms, full actual witnesses, and SHA-256 source bindings.
The four selected witness trajectories are checked both by whole-integer
reversal and by separate digit-column additions. Reproduction uses only
the Python standard library; no SMT result is a premise of the proof.

The phase bounds use a finite graph that covers every possible interior,
not an extrapolation from a finite orbit search. The stronger questions
of eventual stationarity for all persistent-head histories and of
infinite auxiliary or ordinary reversal-addition survival are outside
this particular-cycle theorem.
