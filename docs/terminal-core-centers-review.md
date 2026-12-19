# Independent review of streamed terminal core centers

## Verdict and quantified scope

No conceptual defect was found in the terminal scheduling, exact
state/domain merging, or all-base quantifier in the
[width-seventeen classification](terminal-core-centers.md). For every
integer base b at least two, a core of width at most seventeen satisfying
the specified four-half-step return equation exists if and only if b
appears in the following list. Each attached width is its minimum within
that architecture:

```text
2:2, 26:3, 50:7, 98:14, 146:5, 482:8, 1010:15, 1106:12,
1286:7, 2906:15, 27026:13, 34706:11, 51326:15, 52866:16,
4073906:17.
```

This is a bounded-core-width statement with no bound on the numerical
base. It is neither an all-width classification nor a statement about
the shortest ordinary Lychrel seed. For example, the separately known
first core width eighteen in base eighteen is consistent with this
list. Turning a returning core into an ordinary Lychrel family also
requires an outer construction. The base-4073906 outer-family theorem
has a separate proof and review and is outside this review's scope.

The review read the producer, full 256-carry validator, reports, focused
tests, and prerequisite state, domain, and carry-equation derivations.
The owner package was not changed. The accompanying
`scripts/review_terminal_core_centers.py` adds focused independent
Fraction-arithmetic controls; it does not repeat the full width-seventeen
negative search.

## 1. Why no terminal center is omitted

At folded depth d, the retained source has odd-center width `2d+1`.
Each legal outgoing edge supplies an even center at width `2d+2` and
a target odd center at width `2d+3`. Any edge leaving that target first
supplies an even center at width `2d+4`.

Write `w=2d+1` and let N be the requested maximum width. When
`w+2 >= N`, the source odd center and the outgoing even center, whenever
their widths do not exceed N, are tested. The target odd center is
also tested if `w+2 <= N`. No target expansion can affect widths through
N, because its first new center has width `w+3 > N`. Thus discarding
the target after these queries is exact.

The boundary cases make the scheduling explicit:

| Maximum width | Last source odd width | Edge even width | Target odd width |
| ---: | ---: | ---: | ---: |
| 1 | 1 | Not queried | Not queried |
| 2 | 1 | 2 | Not queried |
| 3 | 1 | 2 | 3 |
| Even N at least 4 | N-1 | N | Not queried |
| Odd N at least 5 | N-2 | N-1 | N |

Earlier target odd centers are deferred until those targets become
sources in the next layer. Terminal target odd centers are queried
immediately and are never expanded. There is therefore no missing
center parity or off-by-one gap. For N=17, the last expanded source
width is fifteen and its edges test widths sixteen and seventeen.

For a path reaching depth d+1, there are d+2 low digits and d+1 high
digits. The high digits followed by the reversed low digits give the
odd word of width `2d+3`. Removing the duplicated center digit gives
the even word of width `2d+2`. This also verifies the reconstruction
used when an edge itself closes the core.

## 2. The quotient preserves existence

At each fixed depth, merging requires both the same rational affine
state and the same exact base domain. The state includes the two affine
digits and all eight carry bits. A domain is one arithmetic progression
intersected with an integer interval. Domains are not unioned or replaced
with a convex interval; overlapping but unequal domains remain separate.

All subsequent equations and digit bounds depend only on this state and
domain. Every retained parent is a legal path for every base in its
domain. Replacing any other parent with that representative therefore
preserves all possible accepted continuations. If equivalent domains
were ever represented differently, the effect would be extra work,
not loss of accepted bases.

Terminal edges are not deduplicated. Several such edges can reach the
same target and can record the same acceptance. This changes path
counts, not existence or minimum accepted width. The independent
validator intentionally counts terminal acceptances per incoming edge
as the producer does. The 296 saved paths are not asserted to be 296
distinct core words.

## 3. Exact arithmetic gives an all-base result

The initial domain is the full progression `b >= 2, b = 2 mod 4` and
all four boundary states are present. The universal arithmetic theorem
excludes every other base. Hence this initial restriction loses no
base for this return architecture. The separate modulo-three obstruction
is checked on accepted domains; the producer does not replace the
remaining infinite set with a finite sample.

For an affine digit `(a*b+c)/D` and a domain `b=r+M*k`, integrality is
the congruence

```text
a*M*k = -(a*r+c) mod D.
```

Let `g=gcd(a*M,D)`. No solution exists unless `g` divides `a*r+c`.
Otherwise dividing by g and inverting the remaining coefficient
produces exactly one progression for k modulo `D/g`. Its image is an
exact progression for b. Digit inequalities `0 <= (a*b+c)/D <= b-1`
and center equalities impose exact rounded integer interval bounds.
Successive intersections therefore represent every possible integer
base, including arbitrarily large ones. The affine denominators in
this construction are powers of two, but no floating-point inference
is used.

The four initial states in the review script are written explicitly,
and every saved positive path is rebuilt from that universal domain.
It does not start a path from its already accepted singleton base.
The independent Fraction routine reconstructs all intermediate digit
constraints and the final exact singleton center domain.

For the two new minimum-width paths, the final equality independently
simplifies to

```text
Width 16, even center:  11*(52866-b)/262144 = 0.
Width 17, odd center:      (4073906-b)/262144 = 0.
```

These equations identify the bases on those legal paths; they alone do
not prove exclusion of other paths. The complete layer enumeration is
needed for that exclusion and for the claimed minimum widths.

## 4. What the independent evidence checks

The complete producer expands 351,821 source state/domain pairs and
1,402,622 legal edges. Its source frontier sizes are

```text
4, 46, 252, 1061, 4225, 16712, 66165, 263356.
```

The final 1,050,805 edges each receive a target odd-center query. Their
order-independent query fingerprint is

```text
ea9f878ab5893f0de94f5a3191ddc1711d211725655a8de36b88dc398c19a1aa
```

The full validator imports neither the terminal producer nor its
eliminated successor generator. It reconstructs every retained frontier
and every terminal query by enumerating all 256 carry assignments.
Disjoint worker partitions cover every source. Target sets combine by
union; edge counts, acceptance counters, and digest sums combine by
addition, preserving serial enumeration semantics.

Its digest is the sum modulo `2^256` of SHA-256 values of exact query
records, paired with a separate count. This is an inventory and
transcription check, not a mathematical proof by hashing. Completeness
comes from the transition derivation, exact domains, and exhaustive
enumeration.

There is a shared-primitives qualification: the two full traversals use
the same `Affine`, `Domain`, initial-state routine, and odd-center
predicate. The earlier arithmetic derivation and independent
`validate_parametric_core_bases.py` checks, including 8,025,600 Fraction
membership comparisons, remain dependencies. The full replay is not a
second implementation of every arithmetic operation.

This review supplements it in three ways:

1. All 296 positive cores are checked using literal integer arithmetic
   for the complete four-half-step return. All 1,942 fixed-carry path
   edges and final center domains are independently replayed with
   Fraction expressions and interval/progression restrictions.
2. The four universal starts and the final-edge sources of shortest
   witnesses in each accepted base are collected, then deduplicated.
   On those exact unspecialized domains, all 256 carry assignments are
   enumerated independently. Both full-search transition implementations
   and their odd-center predicates must agree with the Fraction results.
   There are seventeen selected sources, 4,352 assignments checked,
   and 254 nonempty edge domains.
3. The independent validator's partition routine is checked against
   separately assembled target sets, counters, and digests for source
   width thirteen with N=17, source width fifteen with N=16, and source
   width fifteen with N=17. These exercise stored targets, terminal
   even-only queries, and terminal even-plus-odd queries respectively.

The machine-readable counts and source bindings are recorded in
`results/terminal_core_centers_review.json`. These selected-domain
controls strengthen independence but are not advertised as another
complete width-seventeen exclusion.

## 5. Resource limits and reproducibility

The producer checks its time and next-frontier thresholds before each
atomic source expansion. Incomplete layers cannot establish exclusions
or global minimum widths. In the completed run every source is processed,
the reported cap is null, and terminal storage is zero for the proved
scheduling reason. It completes in 126.695 seconds, below its
180-second discovery limit, with every stored frontier below one million
states.

The full 16-worker validator completes in 199.891 seconds. The discovery
time budget is not its validation time limit. The earlier interrupted
serial validator and failed sieved producer remain incomplete attempts;
neither is treated as negative evidence or as a completed audit.

To reproduce the focused review without rerunning the full search:

```bash
python3 scripts/review_terminal_core_centers.py
```

The report verifies the owner reports' source bindings and binds this
review, its script, the owner package, and prerequisite arithmetic
evidence. It leaves the frozen producer and validator artifacts intact.
