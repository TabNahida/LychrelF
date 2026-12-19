# Seven complete mixed-width center return graphs

## Scope and result

The complete mixed-width graph is empty in every stationary-positive,
single-critical base `b <= 3507` with `v2(b+5)=3`. There are exactly seven
such bases. This is a finite, exact computation, interpreted using the
reviewed [D5 center reduction](odd-valuation-three-five-step-center-graph.md).
It is not a proof that all qualifying bases have an empty graph.

For `b=2m+1`, the vertices are the literal retained-width states

```
(2T(b+1)+1, 3),                         T=1,3,...,2m-1,
(2W(b+1)^2+(2-delta)b^2+3+delta, 4),    W=1,3,...,2m-3,
delta = 1 if W>m, and 0 otherwise.
```

Starting at width `d`, the two candidate first-entry times are
`2L+3-d` and `2L+4-d`. The computation also checks every earlier time
at which width is at least `2L`; no S occurrence is found there either.
A trajectory is stopped only at its first undefined map or after both
prescribed horizons have been evaluated. Retained leading zeros are
preserved throughout.

| Base | L | Vertices | First-sum failures | Still defined at both horizons | Largest matching exterior prefix |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 147 | 42 | 145 | 51 | 94 | 2 |
| 515 | 120 | 513 | 409 | 104 | 4 |
| 2211 | 714 | 2209 | 1117 | 1092 | 3 |
| 2291 | 264 | 2289 | 802 | 1487 | 4 |
| 2691 | 632 | 2689 | 1589 | 1100 | 3 |
| 2963 | 696 | 2961 | 865 | 2096 | 2 |
| 3507 | 696 | 3505 | 1025 | 2480 | 3 |

Every graph has zero edges. The table counts both width families.
The longest matching prefix counts pairs from the exterior before the
first disagreement with S, at either prescribed entry horizon.

The complete census covers 14,311 vertices and 15,600,866,886 addition
columns. The two base147 family counts reproduce the frozen controls:
48 of 73 width-three vertices and 46 of 72 width-four vertices survive
both horizons. Base3507 agrees with its frozen minimum-entry theorem.
The other five bases are new complete literal mixed-graph controls in
this package. These are complete vertex enumerations, not random samples.

## What follows, and what does not

Under the reviewed D5 prefix, center, and padding hypotheses, graph
emptiness excludes unbounded outside S-depth from every finite seed in
each of these seven bases. The general graph theorem has `H=0`, so with
`c=2L-5` it gives

```
depth <= 1+floor(n/c),
depth >= 2 implies n >= 2L+c*(depth-2).
```

The stronger D4 premises, when imported from the frozen four-row
classification, allow the corresponding three-digit graph theorem with
`c=2L-4`. The census does not establish an exact minimum width for a
first S occurrence, or sharpness of either width bound.

The many trajectories still defined at the horizon illustrate why
termination alone would be an inadequate test. Absence of an edge,
together with the structural theorem, means that a kernel never acquires
S; it does not mean that its trajectory eventually becomes undefined.
No arbitrary auxiliary-termination theorem or ordinary Lychrel
construction follows from this computation.

## A candidate next theorem

Every surviving kernel in this bounded census already disagrees with S
within its first five radial pairs, even though the complete block has
42 to 714 pairs. A promising next problem is to prove a bound, in terms
of initial retained width and the base, on the maximum attainable
stationary exterior prefix of these kernels. A bound below L would
certify empty graphs without evolving every complete word.

The observed constant five is only a finite diagnostic. It is not
asserted as a universal bound, and a proof would have to control the
carries coming from the interior: a free choice of boundary carry would
not necessarily represent an actual kernel trajectory. The separate
arithmetic-permutation reduction can also reduce cycle exclusion to
rejecting a selected set of vertices; the present census supplies a
complete reference against which such smaller certificates can be
compared.

## Reproduction and evidence

The [standalone C++ enumerator](../scripts/explore_valthree_mixed_center_census.cpp)
implements two digit-by-digit additions per Q map. It uses no inverse
product or symbolic center closure. The [Python driver and checker](../scripts/explore_valthree_mixed_center_census.py)
first enumerates every arithmetic candidate below the bound to verify
the seven-base list, then supplies each exact stationary word.

The [per-vertex records](../results/valthree_mixed_center_census_records.txt)
include initial width and parameter, first undefined map, first S
occurrence if any, matching-prefix lengths at both horizons, final
retained width, a deterministic FNV1a checksum of the final literal word,
and the exact number of addition columns. The [JSON report](../results/valthree_mixed_center_census.json)
contains complete failure-time and matching-prefix histograms, the
stationary reference words, SHA256 bindings, and 69 separate exact-integer
reconstructions of boundary, longest-surviving-failure, and strongest-prefix
vertices. Those controls use integer reversal and integer addition rather
than the enumerator's carry-column implementation. They are selected
cross-checks; completeness comes from enumerating every vertex.

```
python3 -B scripts/explore_valthree_mixed_center_census.py
python3 -B scripts/explore_valthree_mixed_center_census.py --review-only
```

The first command rebuilds the complete finite census; the second checks
saved record completeness and reruns the independent integer controls.
Only the new files in this package are written. No inherited producer,
certificate, test result, README, or experiment log is modified.
