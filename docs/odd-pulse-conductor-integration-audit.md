# Integration audit: conductor and antipodal pulse research

## Outcome and theorem scope

This checkpoint integrates six new proof packages and the
[standalone continuation](odd-pulse-conductor-research-continuation.md).
The priority remains odd-base first-pulse extinction. It is not marked
as a completed general theorem or as ordinary Lychrel existence.

In the qualifying stationary-positive, two-critical, valuation-two class,
with N=2b+7 and L=ord_N(-2), the reviewed conclusions are:

* Every even-root N>=2^28 is extinct by J-1.
* Either root parity is covered at N>=2^44 if L>=N/1024, or more
  generally if L>(200/3)sqrt(N)(1+ln N)+50/3.
* Every positive qualifying exponent k=1 modulo four in N=6661^k
  is covered: k>=5 by an independent analytic refinement, k=1 by an
  archived complete seed-superset certificate.

All extinction statements include arbitrary earlier boundary history and
inherit the third normalized reset and fourth avoiding-chain exclusion in
the same necessary L-pair inverse-prefix relation. They do not imply that
an earlier local root window is unreachable. The remaining small moduli,
short odd-root orbits, unrestricted auxiliary termination, and ordinary
Lychrel existence remain open.

## 1. Reviewed packages

| Proof package | Independent review | Evidence and logical role |
| --- | --- | --- |
| [Conductor compensation and filtered gaps](odd-pulse-conductor-refinement.md) | [Review](odd-pulse-conductor-refinement-review.md) | Analytic character proof, exact local-order identities, and even-root cutoff |
| [Complete 6661-power family](odd-pulse-refined-family-extinction.md) | [Review](odd-pulse-refined-family-review.md) | Unbounded analytic range plus previously validated finite k=1 bridge |
| [Expanded fatal interval union](odd-pulse-robust-interval-union.md) | [Review](odd-pulse-robust-interval-union-review.md) | Full local branch elimination, seed residue, antipodal count, endpoint subtraction |
| [2^44 cutoff composition](odd-pulse-antipodal-cutoff.md) | [Review](odd-pulse-antipodal-cutoff-review.md) | All-history memory bound and exact sufficient length comparisons |
| [Limiting language and signed packing](odd-pulse-short-orbit-symbolic-obstructions.md) | [Review](odd-pulse-short-orbit-symbolic-review.md) | Formal survivors and necessary arithmetic restrictions, without seed reachability |
| [Finite-cover obstructions](odd-pulse-short-orbit-cover-attempt.md) | [Review](odd-pulse-short-orbit-cover-review.md) | Uniformly nonqualifying avoidance examples and proofs of the missing hypotheses |

Each review is by an agent other than the author of that package. The
integrating parent reviewed the family, cutoff composition, symbolic
language, and finite-cover packages; separate agents reviewed the parent's
conductor proof and the expanded-interval author's local proof. The
narrative continuation was checked by its integrating author against these
reviewed sources. No independent paper-wide review or proof-assistant
certificate is asserted.

The cutoff producer's saved flag that its independent review was not yet
recorded remains unchanged. Its subsequent separate review and this
manifest record the completed review without rewriting historical output.

## 2. What the finite controls do and do not prove

The conductor package checks 66 conductor cases, 640 gcd identities over
five moduli, two negative hypothesis controls, and 42 gap-mass terms.
Its unbounded estimate is the written conductor argument, not the examples.

The expanded interval producer checks 22,072 parameter cases, 710,752
complete raw sources, and 1,420,584 edges. These include 2,080 initial
exceptional sources and 1,480 intermediate ordinary boundary rows. The
review independently checks both affine itineraries and the height-three
branch, twelve exact margin inequalities, three witness edges, and four
finite counting controls. It does not repeat that full new raw scan.

The cutoff composition checks all fifty terms through K=51 and every
rational margin. Its review separately recalculates U_51, the positive
memory margin at 2^44, unit density above 6/25, and the relative-length
counting margin. The two failed-bound controls do not assert survival.

The family package imports the previously independently validated k=1
certificate at fixed hashes. The archived full seed first empties at
relative phase 13, before J-1=1107. No historical tail replay, k=5 or k=9
large-orbit enumeration, or new broad scan is performed.

The symbolic controls cover two entire affine branch intervals, seven
selected periodic words, a twelve-column antipodal cycle, and twenty-eight
signed packing residues. The cover controls check a four-point coset and
150 selected numerator residues. Their reviews reproduce these small
read-only controls and independently inspect the general arguments.
They carefully preserve the gap between a formal survivor and an actual
critical-seed path.

All new cutoff constants and algebraic controls use integers or rational
numbers. No floating tolerance establishes an infinite inequality.

## 3. Baseline and reproducibility

The frozen predecessor is

    results/character_pulse_checkpoint_verification.json
    SHA256 967fba9402a0fd7a2e5f1845a8cd446596677dd1ca221d0acce9765ab70f94a7

Its 2,111 non-overview direct bindings cover 2,097 distinct paths and remain
unchanged. Only README.md and docs/experiments.md change among inherited
files. The 1,254 inherited tests and the subsequent deltas 28,21,14,7 are
preserved without rerun. This checkpoint adds six report-producing
companions, six reviews, a paper, an integration audit, and its checker.

The [checkpoint verifier](../scripts/check_conductor_pulse_checkpoint.py)
checks all 63 direct validation-source bindings and 28 review bindings.
It checks report scope, exact planned inventory, English text, local links,
Python syntax, JSON, and whitespace. It binds all 27 new files other than
the manifest itself. It does not call historical test or scan entry points.

```sh
python3 -B scripts/check_conductor_pulse_checkpoint.py
```

The producer commands are preserved inside their respective notes for
deliberate reproduction. The integration command verifies their saved
evidence rather than regenerating it.

## 4. Next unresolved mathematical step

For actual odd roots, -1 and 3/5 lie in K=<4>. Signed packing bounds the
order from below on a logarithmic-squared scale, but the reviewed global
encounter method still needs a square-root scale with a logarithm. Formal
survivor languages and nonqualifying avoiding families show which weakened
arguments cannot supply the missing implication.

The next step is to use actual same-orbit membership together with the
qualifying local-order and period-parity restrictions to force a fatal
visit, or to prove a seed-reachable obstruction that does not require
such a visit. The current checkpoint preserves both routes and records
the research goal as active progress.
