# Arithmetic pruning and complete small-base center-return exclusions

## Main advances

This continuation addresses the general center-return question left by the
[exceptional finite-center completion](odd-valuation-three-center-completion-research-continuation.md).
It provides a new necessary arithmetic structure for every applicable D4
graph, complete graph exclusions in a bounded class of seven bases, and
an exact limitation of early-termination filtering. The results concern
retained-width auxiliary Q, not ordinary reverse-and-add trajectories.

The [arithmetic theorem](odd-center-return-arithmetic.md) proves that every
actual three-digit center edge T->U satisfies

    U = aT+(a-1)/3 modulo m,
    m=(b-1)/2, a=4^(2L) modulo m.

The structural single-critical assumptions force gcd(3,m)=1, so this is
a permutation of the m odd center labels. An actual directed cycle must
be one complete arithmetic orbit. Certifying one absent outgoing edge
in each orbit therefore excludes all cycles. This statement is uniform
in the parameters under its explicit D4 and stationary-padding premises.
It does not assume an experimentally observed termination pattern.

The separate [independent mathematical review](odd-center-return-arithmetic-review.md)
finds no proof or implementation error. It also identifies the common
conserved quantity 4^(-n)(3x+1) modulo m. In the D5 graph, two retained
widths can share the same residue; the one-vertex-per-orbit argument must
then be replaced by a cut of a complete fiber. This prevents an invalid
transfer of the D4 method to base 224691.

## Complete bounded result and consequences

The [complete mixed-width census](valthree-mixed-center-census.md) covers
every stationary-positive single-critical base b<=3507 with v2(b+5)=3:

    147, 515, 2211, 2291, 2691, 2963, 3507.

It evaluates all 14311 local width-three and width-four centers through
their prescribed first-entry horizons, or until the first undefined map.
Every graph is empty. The computation uses 15600866886 addition columns,
preserves retained leading zeros, and records every vertex outcome.
Sixty-nine selected complete trajectories are independently reconstructed
by integer reversal and integer addition, including their final digit
checksums. These cross-checks are not presented as a second complete
enumeration; the C++ enumeration supplies completeness.

All seven bases also satisfy the frozen D4 classification, because none
is its unique fourth-predecessor exception. Thus H=0 in the reviewed
three-digit graph theorem. For initial width n and later outside S-depth
d>=2, the following bounds hold:

| Base | S pairs L | Necessary initial width for depth d>=2 |
| ---: | ---: | --- |
| 147 | 42 | n >= 84+80(d-2) |
| 515 | 120 | n >= 240+236(d-2) |
| 2211 | 714 | n >= 1428+1424(d-2) |
| 2291 | 264 | n >= 528+524(d-2) |
| 2691 | 632 | n >= 1264+1260(d-2) |
| 2963 | 696 | n >= 1392+1388(d-2) |
| 3507 | 696 | n >= 1392+1388(d-2) |

In particular, a fixed finite seed has bounded outside S-depth in each
of these bases, and no compatible positive stationary-block-growth cycle
exists. The base147 result reproduces an earlier graph exclusion; the
base3507 result agrees with its earlier stronger minimum-entry theorem.
The five other bases receive complete literal graph exclusions here.
The displayed necessary bounds are not asserted sharp. Graph emptiness
does not decide the exact minimum width for a first S occurrence.

## Smaller independently reconstructed certificates

The arithmetic sieve is exercised against the complete census, using it
only to choose inexpensive witness labels. Every selected trajectory is
then recomputed through the earlier integer-reversal implementation.

| Base | Original three-digit vertices | Arithmetic orbits / reconstructed cuts | Undefined witnesses | Surviving nonentry witnesses |
| ---: | ---: | ---: | ---: | ---: |
| 147 | 73 | 25 | 19 | 6 |
| 2291 | 1145 | 65 | 61 | 4 |
| 3507 | 1753 | 25 | 25 | 0 |

All 115 nonedges are independently established, checking 1776044 addition
columns. Every arithmetic orbit contains one of these witnesses, proving
acyclicity without recomputing the unselected centers. This smaller
certificate proves absence of cycles; only the full census proves that
all edges are absent. Selection was informed by the census, so the
reported reduction is a certificate-checking reduction, not a claim
that optimal witness locations were known in advance.

The arithmetic method also has clear limits. In bases 515 and 2211,
a=1 and every vertex is its own arithmetic orbit. In these examples
the modular argument alone gives no reduction in the required number
of individual edge exclusions.

## Why six-map termination is insufficient

The [six-map kernel classification](odd-valuation-three-six-map-kernel-filter.md)
examines all odd labels T in 1,...,2m-1 for every m=1 modulo eight,
m>=9, without requiring a stationary reference. The endpoint T=2m-1
always fails at its second Q map. Apart from nineteen explicitly listed
small (m,T) pairs that fail at the sixth map, there are no other failures
within six maps. The largest exceptional m is 145. Therefore for every
m>=153 a six-map termination test removes exactly one of the m centers.

The classification exhausts affine carry branches on an unbounded
two-parameter integer domain. Rational projections are used only to
discard provably empty containing domains; they are not treated as
proofs of integer feasibility. The exceptional domains force a finite
parameter range before their integer points are enumerated. Separate
integer trajectories check complete small parameter ranges and selected
very large cases. This records a failed general strategy as a proved
limitation rather than silently extending a finite cutoff.

The [separate review](odd-valuation-three-six-map-kernel-filter-review.md)
audits the unbounded carry induction and domain simplification, reconstructs
all 33 bounded failure-domain projections with a different exact method,
and checks 4256 complete small kernels plus 196 selected large kernels.
It does not replay the full 27115-cell surviving symbolic product; those
layer counts remain the author's execution results. Both the review and
the integration report preserve this distinction.

The endpoint's missing edge removes its whole arithmetic orbit from
possible cycles, so the two methods do reinforce one another. It does
not remove all orbits in general, especially in the identity-permutation
cases above.

## Evidence and remaining research

The new arithmetic module has six targeted unit tests. Independent
arithmetic review covers 2672 parameter pairs, 669328 labels, 81244
orbits and 8832 complete edge-cut subsets. The bounded graph census,
the 115-cut integer reconstruction, and the six-map symbolic result
have separate scripts and reports. The integration report binds their
sources and preserves the preceding checkpoint's 2384 direct
non-overview file bindings. Historical test suites and large historical
proof products are imported rather than rerun or relabeled as new tests.

Useful reproduction commands are:

```sh
python3 -B -m unittest tests.test_odd_center_return_sieve
python3 -B scripts/review_odd_center_return_arithmetic.py
python3 -B scripts/explore_valthree_mixed_center_census.py --review-only
python3 -B scripts/certify_odd_center_return_sieve.py
python3 -B scripts/verify_odd_valuation_three_six_map_kernel_filter.py
python3 -B scripts/check_odd_center_arithmetic_continuation.py
```

Omit `--review-only` to rebuild the entire new mixed-center census.
The integration command checks evidence and source preservation; it does
not itself replay all numerical or symbolic trajectories.

In the seven-base census every surviving vertex already disagrees with S
within its first five radial pairs at the candidate entry horizons. This
suggests studying the actual short-kernel exterior dynamics directly.
The constant five is only an observed finite diagnostic, not a theorem
for all bases or all times. A proof must preserve the constraints on
interior carries; allowing arbitrary boundary carries can change the
reachable language.

Universal center-graph acyclicity, later-critical-site resets, higher
valuations, and auxiliary persistence with bounded stationary depth all
remain open in this project. No result here proves that an ordinary
base-ten seed is Lychrel or gives a new ordinary Lychrel construction.
The broader exploration goal remains active.
