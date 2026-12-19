# Integration audit of the balanced orbit pulse theorem

## Mathematical result and review scope

The [standalone continuation](odd-pulse-balanced-research-continuation.md)
proves complete first-site pulse extinction by J-1 for every qualifying
stationary-positive, two-critical, valuation-two odd-base reference with
N=2b+7>=2^44. Both relative root parities and all earlier boundary
histories are included. The new short odd-root condition is N>1280 and
N>=60L+328; it joins the inherited long-orbit range L>=N/1024 without
a gap. Even roots retain their stronger inherited cutoff N>=2^28.

The conclusion concerns the same necessary L-pair inverse-prefix
relation and yields its third normalized reset and fourth avoiding-chain
exclusion. It does not classify all smaller qualifying moduli, other
reference classes, all-width entry, unrestricted auxiliary termination,
finite-center realization, or earlier local-window reachability. No new
ordinary Lychrel construction follows from this continuation. Existing
ordinary constructions elsewhere in the repository remain valid.

The pure arithmetic theorem has fewer hypotheses: for N>1280 coprime
to 30 and K=<4>, equality 3K=5K forces the scaled coset 3K/N to
meet the punctured core. It is not an arbitrary translated-coset theorem.
Temporal composition additionally uses the actual reference class,
memory bound, seed residue, and usable phase range.

## Frozen predecessor and file policy

The frozen predecessor is

    results/short_orbit_pulse_checkpoint_verification.json
    f29d549c844fd99ff49e829c715bba5ad60acd1ebf3360076b24649a3ec9061e

Its 2156 direct non-overview hash bindings span 2145 distinct paths.
Every binding is checked against current bytes. Only README.md and
docs/experiments.md change among inherited files. Historical proof
documents, certificates, scripts, tests, and reports remain unchanged.

The predecessor's exact-inventory checker is not a checker for this
larger checkpoint: it correctly rejects new files. Preservation instead
uses its frozen manifest and the inherited hash-preservation routine.
The new checkpoint specifies its own exact inventory, including all
new producer and reviewer files.

## Authored results and independent reviews

| Package | Authored exact controls | Independent review |
| --- | --- | --- |
| [Balanced cover](odd-pulse-balanced-orbit-cover.md) | Two exact integer certificates, 558 and 852 component edges; terminal coefficients, eight three-column margins, core containment, and cutoff overlap | [Integer-lattice reconstruction](odd-pulse-balanced-orbit-cover-review.md) checks the final graph; [fraction reconstruction and temporal review](odd-pulse-same-orbit-arithmetic-balanced-review.md) checks the graph and the full extinction composition |
| [Order absorption and terminal arithmetic](odd-pulse-same-orbit-arithmetic-bounds.md) | 28 local orders, four mixed orders, sixteen terminal residue classes, the 11701 late-hit example, and all endpoint margins | [Independent arithmetic review](odd-pulse-same-orbit-arithmetic-review.md) checks the proof, exact small controls, and eight source bindings |
| [Four-column paired avoidance](odd-pulse-four-column-paired-endpoints.md) | 139 endpoints, 66 atoms, 116 edges; twenty dyadic entries and 1900 coset residues | [Independent endpoint review](odd-pulse-four-column-paired-endpoints-review.md) reconstructs the graph and controls, including the one endpoint approached from below and the unequal bin counts |
| [Longer fatal language](odd-pulse-longer-fatal-language.md) | 24 states, thirteen recurrence depths, three grids, 32 raw cases with 7680 edges, six affine branches, and 2100 complete-occupancy cycle columns | [Independent language review](odd-pulse-longer-fatal-language-review.md) independently checks the reduction, determinant identity, grids, whole branches, family cycles, and every saved raw guard |

Both independent balanced-cover implementations reconstruct the complete
1953-endpoint, 1024-atom, 2160-edge safe graph and the 386-vertex,
852-edge component containing (0,1/1280). Neither imports the authored
builder or an optimization solver. Each checks all integer edge costs;
the four nonself exits from zero have cost exactly one. The second
checker also rejects a deliberately altered potential.

The independent temporal review checks the actual critical orbit,
antipodal half-period, all terminal phases, inward margins, all-history
memory, and the overlap at 2^44. In particular, P-4 is excluded by
punctures and P-6 uses a three-column window ending at J-1. This
distinguishes a full-orbit encounter from a usable raw extinction event.

The longer-language review independently checks the saved raw guards
and frontier-size metadata but does not replay the 7680 raw edges.
Those edges remain authored finite controls, with source bindings and
implementation review. The all-length recurrence and unbounded family
proofs are independently reviewed; they do not rely on promoting these
finite raw controls to an infinite theorem.

Producer fields such as `independent_review_of_this_package_recorded`
and `independent_review_of_new_package_recorded` describe the reports
when written, before separate review. Their false values are preserved.
The current completed review status comes from the separately bound
review documents and reports, not from rewriting producer history.

## Intermediate derivations and failed approaches retained

The certificate JSON preserves both the original unpunctured core and
the final punctured core. The former covers the full orbit but does
not settle the terminal timing issue. The discovery section records
the 64-bin attempts, refinement to 256 bins, and the later punctures.
Two redundant primal searches were stopped after the explicit integer
certificate was found; neither supplies a proof premise.

During authored validation, two overly strong checker assertions were
corrected: the terminal endpoint distance is at least 1/512, with the
actual minimum 7/512, and the coefficient 60-36*(5/3) is zero with
a positive constant margin. The mathematical inequalities already used
the valid weak bounds; these corrections do not alter the theorem.

The paired-avoidance family records why distinct avoiding cosets do
not supply equal histograms. The unbounded limiting survivor family
records why arbitrarily long fatal words do not replace root membership.
The weighted-squareful and fixed-cofactor arithmetic derivations remain
archived even though their extinction cutoffs are now subsumed by the
uniform theorem. These are substantive boundaries of the proof method.

## Verification inventory and reproduction

The new checkpoint binds four authored reports and three independent
checker reports, with 65 report source bindings. Two additional review
tables bind six source hashes. It records all five independent review
notes, the integer certificate, this audit, and the standalone continuation.
There are 27 new bound files besides the new manifest, or 28 additions
including it. The new inventory has 2175 files excluding that manifest.

The inherited 1254 tests and previous deltas [28,21,14,7] are retained.
No historical suite, historical raw replay, or broad base scan is rerun
at integration. New exact verification scripts provide the relevant
checks; no unrelated unittest module is added.

The checkpoint validates source hashes, report scope, exact inventory,
English text, local Markdown links, JSON, Python syntax, and whitespace.
Its commands are

```sh
python3 -B scripts/check_balanced_pulse_checkpoint.py --write
python3 -B scripts/check_balanced_pulse_checkpoint.py
```

The `--write` form records the current integration; the other form
verifies equality with the saved manifest. The full new proof can be
reproduced independently with

```sh
python3 -B scripts/validate_odd_pulse_balanced_orbit_cover.py
python3 -B scripts/review_odd_pulse_balanced_orbit_cover.py
python3 -B scripts/odd-pulse-same-orbit-arithmetic-balanced-review.py \
  --certificate results/odd_pulse_balanced_orbit_cover_certificate.json
python3 -B scripts/odd-pulse-longer-fatal-language-review.py
```

This is a computer-assisted exact proof with independent mathematical
and programmatic review, not a proof-assistant formalization. The
research goal remains active. The next mathematical priorities are
lowering the sufficient cutoff, resolving the remaining qualifying
moduli, and connecting the auxiliary result to broader dynamics.
