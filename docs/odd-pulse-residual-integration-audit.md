# Integration audit of the lower cutoff and bounded order classification

## Result and mathematical scope

The [standalone continuation](odd-pulse-residual-research-continuation.md)
proves complete first-site pulse extinction by J-1 for every qualifying
stationary-positive, two-critical, valuation-two odd-base reference with
N=2b+7>=2^28. Both relative root parities and all earlier boundary
histories are included. The preceding uniform cutoff 2^44 is lowered
by a factor of 65536. The complete intermediate 2^30 proof is retained.

The new memory estimate is |s_t|<(N-105)/36 throughout the usable
critical half-arc. For odd roots it combines with the frozen balanced
orbit encounter and a general all-history budget interface. For even
roots the centered compulsory-root barrier is strictly larger. The
complete terminal composition has been independently reviewed for both
parities, including the last useful odd-root start P-6.

An independent line of work classifies every qualifying odd-root modulus
with L=ord_N(-2)<=8004, without a modulus ceiling. Exactly nine qualify,
and all nine have complete raw extinction certificates. The global minimum
odd-root order is 1284, attained only at N=57781; the minimum qualifying
odd-root modulus is 6661. Every member of N=109^a*4441^b with a,b>=1
and a+2b=3 modulo four also has extinction.

These are theorems in the necessary L-pair inverse-prefix relation. They
give its third normalized reset and fourth avoiding-chain exclusion.
They do not prove all-width entry, unrestricted auxiliary termination,
finite-center realization, or earlier-window unreachability. No new ordinary
Lychrel construction follows from this continuation; earlier constructions
elsewhere in the repository remain valid.

## Frozen predecessor and file policy

The predecessor was verified before new work began:

    results/balanced_pulse_checkpoint_verification.json
    4ebf9a1dc4286607ffb21bc8c1eacbcb0926771698e9bfb8684ac1d12c8f9b18

Its 2189 direct non-overview bindings span 2173 distinct paths. All are
preserved byte for byte. Only README.md and docs/experiments.md change
among inherited files. The baseline inventory, including those overviews
and the predecessor manifest, contains 2176 files.

The old exact-inventory checker correctly rejects this expanded inventory.
Preservation uses the frozen manifest and inherited hash-checking routine;
the new checker independently specifies the exact additions. No historical
proof, certificate, test, report, or producer is rewritten.

## New packages and independent review

| Authored package | New result and exact evidence | Independent review |
| --- | --- | --- |
| [Adaptive memory](odd-pulse-adaptive-memory-bound.md) | Unit-gap cancellation, O(n^(2/3)) exceptional count, odd Fourier support, and uniform cutoff 2^30; exact rational controls and four imported reports with 39 checked bindings | [Memory and general budget review](odd-pulse-budget-memory-review.md): exact cyclotomic Gauss inversion, odd-only reconstruction, gap controls, all-real monotonicity, and full terminal composition |
| [Half-character supplement](odd-pulse-adaptive-memory-half-character.md) | Exact imprimitive half-sum factorization, cotangent/tangent pairing, weighted gap lengths, and cutoff 2^28; rational margin 506943471155623/820312500 | [Supplement review](odd-pulse-budget-memory-review-half.md): six exact half-sum identities, thirteen prefix reductions, 26 paired kernels, weighted capacity controls, constants, and both root parities |
| [Residual arithmetic](odd-pulse-residual-arithmetic.md) | Both signed gcds for every odd h<=2001; complete factorizations and divisor enumeration; nine accepted moduli, an infinite mixed family, and a CRT counterexample | [Arithmetic reconstruction](odd-pulse-residual-arithmetic-review.md): recurrent power generation, primality and product checks, full cyclic order measurement, complete candidate dispositions, independently expressed fatal intervals, and family verification |
| [General budget and raw bridges](odd-pulse-budgeted-finite-bridge.md) | Exact budget min((N-328)/32,(N-105)/36), nine complete raw frontiers, 2440 edges, and 2472 source/output sets including empty sets | [Raw and budget reconstruction](odd-pulse-residual-arithmetic-bridge-review.md): independent reference decoding and inversion, complete target sets, first-empty phases, and all eight rational budget controls |

The initial analytic reviewer imports no author implementation and uses
exact cyclotomic polynomial arithmetic. The supplementary reviewer reuses
that independent arithmetic library, while deriving the new half-sum and
paired-kernel controls separately. The analytic inequalities and
monotonicity arguments prove the unbounded claims; finite controls are
not substituted for those proofs.

The arithmetic reviewer independently reconstructs all 2002 signed gcds,
527 nontrivial factorizations, 1680 divisor incidences, 335 congruence
candidates, 101 exact-order cases, 60 even ratio logarithms, and nine
positive qualifying cases. It checks all 184 distinct factor primes.
The absence of a modulus ceiling follows from the signed-gcd divisibility
theorem, not from a large finite modulus scan.

The raw reviewer imports neither the authored direct inverter nor the
frozen sum-and-difference inverter. It reconstructs every complete
source/output target set, including empty sets, from all four phase-two
rows. Boundary rows are allowed; none appear in these nine frontiers.
The largest frontier has 32 rows, and the latest first-empty phase is 33.
The finite raw certificate alone does not prove the list exhaustive; the
separate arithmetic classification supplies that premise.

Producer fields recording `independent_review_of_this_proof_recorded: false`
are creation-time snapshots. They remain unchanged. Completed review is
established by the separate review notes and reports bound here.

## Intermediate and failed arguments retained

The initial unit-gap proof removes the previous exponential gcd loss by
excluding A=0 on a nonrepeating unit arc and counting only nonzero multiples
of gcd(2^k-1,N). Explicit nonunit and full-order-return controls retain the
reason those hypotheses matter. The weighted refinement then charges the
length consumed by short gaps as well as long gaps.

The 2^30 proof and its independent review remain intact even though the
half-character supplement improves the cutoff to 2^28. The half-sum proof
retains the positive 1/(4q) term in the tangent estimate before bounding
it, and states the qualifying conductor hypotheses q=1 modulo four,
q>=13. General odd conductors are not silently included.

The mixed-family proof is independently complete using the frozen 2^44
theorem and two explicit exceptions, (a,b)=(1,1),(1,3). Under 2^28
only (1,1) needs a finite bridge; the larger finite window is retained
as a valid independent intermediate argument.

The signed-gcd shortcut fails at N=3597109=61*109*541. Local ratio
membership, synchronized fourth-root signs, positivity, half-order, and
exact order hold, but local logarithms disagree modulo twelve. The
counterexample documents why full CRT phase compatibility is required.

## Inventory and reproduction

Four authored packages and four independent review packages contribute
24 files. The standalone continuation, this audit, and the checker bring
the number of new bound files to 27. With the new manifest there are 28
additions and 2204 files in the exact inventory, or 2203 excluding it.
The eight reports bind 94 source hashes; the raw review table supplies
three additional checked bindings.

The inherited 1254 tests and previous deltas [28,21,14,7] are retained
without rerunning historical suites. New targeted raw replays were
performed and independently reconstructed for the nine cases. No old
census, broad base scan, or historical raw suite was rerun. Integration
checks saved evidence and hashes without rerunning these new producers.

The checker validates exact inventory, all frozen hashes, current report
scope, English text, local Markdown links, Python syntax, JSON, and
whitespace:

```sh
python3 -B scripts/check_residual_pulse_checkpoint.py --write
python3 -B scripts/check_residual_pulse_checkpoint.py
```

The first command records the integration; the second verifies the saved
manifest. Relevant independent mathematical and finite checks can be
reproduced separately:

```sh
python3 -B scripts/odd-pulse-budget-memory-review.py
python3 -B scripts/odd-pulse-budget-memory-review-half.py
python3 -B scripts/review_odd_pulse_residual_arithmetic.py
python3 -B scripts/odd-pulse-residual-arithmetic-bridge-review.py
```

This is an exact computer-assisted proof with independent mathematical
and programmatic reviews, not a proof-assistant formalization. Within
the qualifying odd-root class, any remaining instance must have N<2^28
and L>8004, hence L>=8012 and N>24036, after removing previously proved
families and cases. Smaller even-root instances and other reference
classes remain separate. The research goal remains active.
