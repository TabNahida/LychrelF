# Independent review of the 2^44 antipodal cutoff composition

## Verdict

The [cutoff composition](odd-pulse-antipodal-cutoff.md) passes independent
mathematical review at the source hashes below. For every qualifying
stationary-positive, two-critical, valuation-two instance, both root
parities are covered by

    N>=2^44 and L>(200/3)sqrt(N)(1+ln N)+50/3.

The simpler `N>=2^44, L>=N/1024` condition is also valid. Both conclusions
empty the complete incoming pulse superset by J-1, retaining all earlier
ordinary and exceptional boundary histories. No correction is requested.

The reviewer read the proof and its companion, independently recalculated
the gap sum and margins using rational arithmetic, and compared the
companion's read-only functions with every saved mass term, constant, and
predecessor check. The twelve direct report sources and twenty-one
predecessor bindings agree. The report-writing entry point, inherited
suites, and old raw-tail scans were not run.

## 1. The memory budget does not assume a long orbit

The valuation-filtered B_k from the independently reviewed conductor note
is valid for every qualifying modulus. Summing its fifty weighted terms
for k=2,...,51 gives U_51=1108095590. The equivalent computation starts
with 38150 and adds the eight nontrivial excess terms in the source.

Using n<P<N/6 gives `4|Z_t|<4+4U_51+N/78`. The strict inequality is
safe because the universal order bound is strict; the floor is bounded
above without assuming a favorable residue. This retains every possible
exceptional event and all ordinary contacts between events.

At N0=2^44, the exact exponential lower sum proves ln2<7/10. The
formal-memory coefficient is below 6519/3276800. The logarithmic derivative
of x^(-1/2)(1+ln x)(2+ln x) is negative for ln x>=8, and ln N0>22.
Consequently the coefficient comparison persists above N0. Subtracting
the complete actual-memory upper bound from (N-9)/64 gives

    (104159/127795200)N-283672471497/64.

The coefficient is positive. At N0 the value is
`618138337458553/62400>0`, independently recalculated. Thus the budget
|s_t|<m/16 holds throughout the usable arc using only the upper bound
L<N/3. There is no circular import of the desired lower length bound.

## 2. The stronger count imports precisely the reviewed local theorem

The [interval-union review](odd-pulse-robust-interval-union-review.md)
establishes all local branches, including initial h=3 and the exclusion
of the exceptional beta=-1 by the seed residue. The cutoff memory bound
retains that residue because every correction is divisible by four.
At N0 the size requirement m>=55, hence m>=9(m/16)+24, holds.

The unit density satisfies

    delta(N)=31/128-855/(128N)-4/sqrt(N).

Its difference from 6/25 at N0 is
`123091615198337/56294995342131200>0`. Both subtracted errors decrease,
so the strict density bound holds for all larger N. The reviewed exact
half-orbit identity and endpoint subtraction give usable hits at least

    (L/4)U_F/phi(N)-4sqrt(N)(1+ln N)-1.

Substituting U_F/phi(N)>6/25 yields exactly the stated sufficient length
condition. The sharper delta(N) denominator is positive and therefore
may also be used as written. The last admissible start is P-6; its third
column ends at P-3=J-1. No earlier-window unreachability inference enters.

For L>=N/1024, the decreasing function (1+ln N)/sqrt(N) bounds the
hit margin below by `(741/26214400)N-1`. At N0 its value is
`12431917031/25>0`. This independent rational computation verifies the
relative-length corollary and its strict encounter conclusion.

## 3. Failed estimates and statement scope

The companion correctly records negative margins for the same calculation
with K=52 and for L>=N/2048 using density 6/25. They are failures of those
particular coarse bounds, not counterexamples or optimality statements.

The saved report's flag `independent_review_of_this_composition_recorded`
is false because it predates this separate audit. That historical report
is preserved unchanged; this review and the integration manifest record
the subsequent independent review. Neither report nor review claims all
short odd-root orbits settled, unrestricted auxiliary termination, or
ordinary reverse-and-add Lychrel existence.

## 4. Exact bindings

| Source | SHA-256 |
| --- | --- |
| docs/odd-pulse-antipodal-cutoff.md | 3350792910ea56f51c7011e1732e4f3a541a335582f162435fd35f75d43a1547 |
| scripts/validate_odd_pulse_antipodal_cutoff.py | f9c5d7aac6c03a20724f5392ad9cb5871f51cdeef214737b1c7fe15e0f7ca15a |
| results/odd_pulse_antipodal_cutoff.json | 3ab80139d8e104e7eabd5006d544e82683e499efb662582c2c13c923a647eb26 |
| docs/odd-pulse-robust-interval-union-review.md | 85b594be79773bcb8be2fe5886b5fa803e64bd0e7f60ecfdaf068d51708386bf |
| results/character_pulse_checkpoint_verification.json | 967fba9402a0fd7a2e5f1845a8cd446596677dd1ca221d0acce9765ab70f94a7 |

Only this new audit document was written during the review. No reviewed
proof, report, or inherited source was changed.
