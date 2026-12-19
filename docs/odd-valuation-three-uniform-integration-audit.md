# Integration audit of the uniform valuation-three continuation

## Results and review roles

The [standalone continuation](odd-valuation-three-uniform-research-continuation.md)
records two new proof routes and the closure of an earlier review gap.

* The [four-row theorem](odd-valuation-three-four-row-cutoff.md) proves
  Pre^4(P1)=empty for stationary-positive single-critical valuation-three
  bases with m>=786433. A separate researcher reconstructed every affine
  layer through a sum/difference engine and reviewed the root, orientation,
  temporal, and finite-center implications. The final contradiction is a
  pending-digit gap of at least 19, not just an unexplained empty output.
* The [formal-memory theorem](odd-valuation-three-formal-memory.md) extends
  the Fourier estimate to usable first-site valuation-three segments
  without antipodal symmetry. It retains all frequencies and absorbs
  missing conductor primes using the weaker prime-at-least-seven condition.
  The [completion review](odd-valuation-three-formal-memory-completion-review.md)
  independently audits that argument and checks the base balance by CRT.
* The [mantissa composition review](odd-valuation-three-mantissa-composition-review.md)
  closes the explicitly outstanding end-to-end review of the preceding
  infinite selected-family and all-width theorem. Its sources remain
  unchanged; no correction was required.

The current paper is a root-authored synthesis of these reviewed packages.
Its integration audit checks scope and evidence; it does not claim a
separate end-to-end mathematical review of this new paper itself.
There is no proof-assistant formalization. No new ordinary Lychrel
construction follows from this continuation.

## Frozen baseline and file policy

The authoritative predecessor is

    results/valuation_three_selective_checkpoint_verification.json
    cfaaf0cdcba8379a0cb61c042daca461ca140caa9c01930fa8e00b751b83a94f

It has 2281 direct non-overview bindings across 2273 distinct paths,
and a total inventory of 2276 files including its manifest and the two
overviews. Every inherited non-overview file is unchanged. Only README.md
and docs/experiments.md are updated among inherited files. There is no
commit, reset, or cleanup of the longstanding untracked workspace.

The new checkpoint computes its exact inventory delta against that
baseline and records SHA256 for every new non-overview file. Its own
manifest is excluded from its hash inventory to avoid self-reference.
After further additions, use preservation of this checkpoint rather than
expecting its exact-inventory equality to continue to hold.

## Computational evidence

| Evidence | Exact check | Limit |
| --- | --- | --- |
| Four-row producer | 32 residue classes, 22 columns each, all u>=3072 | No finite-center realization is added. |
| Independent four-row reconstruction | 736 complete layers, 238592 state/domain records, 704 stationary columns, seven mutations rejected | Same final layer counts alone would not suffice; entire states and domains are compared. |
| Formal-memory author controls | Four quarter classes, 348 base residues, four local lifting controls, 14 saved terminal boundaries | Analytic character estimates are written proofs, not extrapolations from these controls. |
| Independent memory completion | Exact rational cutoff, smaller-threshold negative control, CRT reconstruction of the 348-element coset, odd-root quotient | No inevitable encounter or global P1 extinction is asserted. |
| Earlier mantissa composition review | 35 unbounded affine reference margins, 15192 saved frontier comparisons, full mathematical composition | Historical raw products and the selection census were read, not rerun. |

The new cutoff certificate contains 27324422 uncompressed JSON bytes.
It is stored compressed with deterministic gzip metadata. Each residue
has the same count profile and exactly 192 penultimate raw stacks.
The reconstruction also checks ordinary stationary class ranges, since
raw self-output legality alone can admit a dead reference branch.

The producer and independent reconstruction use distinct direct-input
and sum/difference equations. Both retain all target carry choices,
intersect exact integer affine domains, and reject unsupported parameter
halving rather than silently omitting a parity class. The independent
terminal argument checks the common first-two-row forms for every saved
stack and domain before applying its positive gap.

## Scope checks

The broad cutoff yields a conditional first-entry bound four from
width at least 2L and excludes loss/recovery. Its necessary five-edge
statement is not an entry bound five. At width 2L-1, only actual
fourth entry through P1 remains possible. Neither existence nor
emptiness of that finite-center language has been proved in general.
Consequently this package does not assert a minimum initial width or
an all-width positive growth coefficient for all these bases.

The earlier selected members of N=7021*2401^k retain their independently
reviewed minimum width2L, entry bound3, and all-width inequality. The
new broad bound applies to every k>=1. The frozen base-3507 complete
triple survivor and the local boundary-11 survivor remain valid; they
are compatible with a four-row boundary-19 exclusion above a larger
base threshold.

The formal-memory theorem requires the entire first-site phase-two-to-
current segment to stay in the exact deletion domain and have n<L.
It does not automatically restart after a later modified critical site.
For N>=2^36 its all-history budget is sufficient for a local window,
but a usable window encounter remains a separate assertion. The exact
balance theorem concerns the full formal reference cycle, not physical
continuation of a tail through every critical state.

The inherited test record remains 1254 plus [28,21,14,7]; those suites
and historical producers were not rerun. New exact producers, verifiers,
and mutation controls ran as recorded. Integration reads their saved
reports and source bindings without repeating the large symbolic products.

## Reproduction and next proof target

For the frozen new state, use

```sh
python3 -B scripts/check_valuation_three_uniform_checkpoint.py --write
python3 -B scripts/check_valuation_three_uniform_checkpoint.py
```

The first command records the checkpoint and the second checks it.
The verifier preserves inherited hashes, compares the exact new inventory,
validates all report source hashes and material scope flags, checks
English text and local links, parses Python and JSON, and runs whitespace
checks. It does not regenerate a historical artifact.

The individual new mathematical checks are available as

```sh
python3 -B scripts/validate_odd_valuation_three_four_row_cutoff.py
python3 -B scripts/validate_odd_valuation_three_formal_memory.py
python3 -B scripts/review_odd_valuation_three_formal_memory_completion.py
python3 -B scripts/review_odd_valuation_three_mantissa_composition.py
```

Replaying them can update their own reports, so treat changes in evidence
as a new checkpoint revision rather than rewriting a frozen proof package.

The immediate structural target is the actual fourth-center pullback
at width 2L-1 and its smaller-width predecessors. The arithmetic target
is a sufficient first-site fatal-window encounter, potentially on a
two-critical arc with a controlled available length. Smaller qualifying
bases below the new cutoff also remain outside its uniform proof.
The research goal remains active.
