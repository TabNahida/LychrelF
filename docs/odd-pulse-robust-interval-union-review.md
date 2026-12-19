# Independent review of the robust four-interval extinction region

## Verdict and verification scope

Review date: 2026-10-20. The
[robust interval-union proof](odd-pulse-robust-interval-union.md) passes
independent mathematical review at the hashes below. The modulo-four
memory restriction, the additional height-three branch, both reference
itineraries, the antipodal count, and the final sufficient length bound
are valid. No source correction is requested.

The local theorem concerns actual histories from the complete critical
pulse seed. Such histories retain the seed congruence. Merely choosing
an arbitrary odd local memory inside the absolute bound would not meet
its hypotheses; the saved counterexample correctly demonstrates that
distinction. The argument eliminates a scalar superset of all raw
columns and therefore does not rely on scalar paths being realizable
after boundary contacts.

This review checked twelve affine inequality margins by exact rational
substitution, verified the three saved counterexample edges directly
from the raw equations, and reproduced the four new finite antipodal
counting controls through the checker's read-only function. It inspected
the reported 22072 local cases and their complete-fiber implementation
without replaying that raw scan. No historical tail scan, old test suite,
or report-writing entry point was run. All nine report source bindings
match their files, and the frozen checkpoint retains 2111 direct
non-overview bindings and 2097 distinct bound paths.

## 1. The residue restriction survives all previous switches

The frozen lifted-memory recurrence gives, at even phases,

    P_t=s_t-2d_t=-1 modulo four,
    P_(t+2)-P_t=8d_t-4+4(z_(t+1)-z_t).

The switch terms are multiples of four, so the restriction is valid
after arbitrary earlier exceptional events. In classes A and C, d=0
and s=3 modulo four. Complementing a class with d=1 sends s to -s:
the original s=1 modulo four becomes three modulo four as required.

For the upper-case quantity

    beta=(8r-5m+4c+s-4)/2,

the numerator is zero modulo four because m=s=3 modulo four. Thus
beta is an even integer. In particular a negative beta cannot equal
-1, the value exchanged by the raw endpoint involution to 2m+1.
The exclusion is exact, rather than a strict-inequality approximation
that might miss one integer endpoint. The ordinary target beta=0 is
retained and eliminated at the third column.

## 2. Initial heights and reference itineraries

Under m>=9S+24 and the stated r interval, every legal normalized source
has height h in {-1,1,3}. For h<=-3 its largest possible value is
(-13m+7S-8)/16<-1; for h>=5 its smallest possible value is
(47m-7S-6)/16>2m+1. These inequalities apply to the full raw source
range, including its exceptional endpoints.

The lower itinerary B,D,C and upper itinerary A,A follow from the
stationary recurrence, with initial first pair (c,0). The dividing
conditions 2r+c<=m-2 and 2r+c>=m are exhaustive for a usable reference.
The intervening equality 2r+c=m-1 cannot decode to an ordinary next
state. Equality 2r+c=m gives r2=0 and is excluded by the explicitly
assumed interior reference segment. In the remaining lower case,
r2>3m/2+1 forces the third class C; in the upper case, r1>m/2 and
0<r2<m force the two A states. The unspecified third upper high carry
is safely allowed to take either Boolean value.

## 3. Both three-column eliminations are complete

For the lower itinerary the first differences are contained in

    {a,a+m,a+2m,a+3m}, 2<=a<=m-1.

Only a and a+m are legal and both are strictly interior. Their second
differences are contained in {B,B+m,B+2m}, where m+2<=B<=2m-1.
Only B survives. The larger third difference is G<=-2, so neither
third output is legal. No exceptional exchange is possible at either
of the first two columns under these bounds.

For the upper itinerary the first candidates are

    {alpha-m,alpha,alpha+m,alpha+2m},
    m+2<=alpha<=2m-1.

Both retained values are interior. The value alpha-m can only come
from initial h=3 and cannot be discarded merely because r is above
m/2. From alpha, the second differences are beta-m and beta.
The inequality beta<=m-2 excludes beta-m, and parity excludes the
exceptional negative value of beta. Every survivor is therefore the
ordinary target beta in [0,m-2]. The interval upper endpoint gives
gamma>=2m+2, killing both third differences gamma and gamma+m.

The extra first value alpha-m permits the extra second value beta+m.
This value is strictly interior, and its original height-three source
supplies additional information:

    rho=r+(s+3m)/2<=2m+1,
    2r+s<=m+2, r<=(m+S+2)/2.

Substitution into the third difference yields

    gamma-m>=(5m-9S-20)/2>=2m+2.

The final inequality is equivalent to m>=9S+24. This kills both
gamma-m and gamma on the extra branch, including the equality case.
The proof consequently covers the entire advertised interval without
a gap at r=m/2.

As an exact all-parameter margin check, write m=9S+24+u with u>=0.
The twelve affine estimates used for height exclusion and intermediate
legality have nonnegative coefficients in S and u and nonnegative
values at S=1,u=0. In particular the final extra-branch margin is
exactly u/2. This verifies the estimates over the full real parameter
domain S>=1, not just at the integer budgets sampled by the companion.

The invalid-residue witness is also sound. Its normalized values
505,550,887,228 and outputs 1055,549,1115 satisfy the saved raw
sum/difference equations and all digit bounds at m=443. The second
difference is -1 and is exchanged to 887. Its memory s=17 violates
the actual seed congruence, so this example is a counterexample to
the discarded weaker local statement, not to the proved theorem.

## 4. Interval size and disjointness

The four coordinate intervals are genuinely separate. Since
0<Rlo<=Rhi<m, their ordering is I_C, -I_A, I_A, -I_C in the
canonical residue range, with gaps between the four ordinary coordinate
classes. Complementation sends the normalized coordinate to 2m-r and
preserves the relevant memory bound and residue restriction.

Rounding each interval loses at most one from its real width:

    floor(Rhi)-ceil(Rlo)+1>=m/4-S/8-9/8.

Fourfold addition gives |F|>=m-S/2-9/2. At S=m/16, this is exactly
(31N-855)/128. Inclusion-exclusion is applied separately on the four
disjoint integer intervals; hence the error in the unit count is at
most 4*2^omega(N). No orbit density is inferred from this integer
count alone.

## 5. Exact half-orbit counting and the endpoint subtraction

For K=<4>, of order P=L/2, the qualifying half-period identity gives
4^(P/2)=-1. Since F=-F, its indicator on every unit coset cK has
period P/2 in the time index. Every consecutive P/2 indices therefore
contain exactly half the full-period hits. This removes the incomplete
time-interval Fourier bound entirely; it is not an assumed cancellation
or an asymptotic equidistribution claim.

In the normalized subgroup extension formula, the principal whole-group
character appears exactly once among the extensions of the trivial
subgroup character. Its contribution is P*U_F/phi(N). The average of
the other extensions has absolute value at most 4B_I, because each of
the four interval sums is at most B_I. The inverse-index normalization
is retained. Halving the count gives the claimed error 2B_I and main
term (L/4)*U_F/phi(N).

The first P/2 even-phase points are phases 2,4,...,P. Three points
must be removed to obtain the usable start range ending at P-6.
Two are provably outside F: phase P is critical D, whose complemented
r=m is above Rhi; phase P-2 is the complement of the critical-A
minus-two state. Its class is A and its r=(m-3)/4 is below Rlo,
with exact gap (3m+S+6)/16. Thus only phase P-4 can remove a hit,
and subtracting one is justified. The resulting sufficient condition

    (L/4)*U_F/phi(N)>2B_I+1

leaves three legal columns and guarantees extinction by P-3=J-1.
The four saved new arithmetic controls reproduce this identity and the
endpoint subtraction; they are controls of the proof, not its premise.

## 6. Final analytic sufficient bound and its scope

The independently reviewed conductor refinement supplies
B_I=2sqrt(N)(1+ln N), phi(N)>=2^omega(N)sqrt(N), and the uniform
actual-memory bound |s_t|<m/16 for N>=2^52. Its proof of that memory
bound uses L<N/3, not its older sufficient lower bound on L. Importing
the memory result into the new encounter argument is therefore valid.

The four-interval unit fraction obeys

    U_F/phi(N)>=31/128-855/(128N)-4/sqrt(N)>6/25.

The last inequality is exact at N=2^52, and both error terms decrease
afterwards. The margin at that cutoff is

    31524338398112897/14411518807585587200>0.

The memory margin at the same cutoff was separately checked as
(31/135168)*2^52>14586066889/64. Also m>=55 ensures
m>=9(m/16)+24, and the cutoff is far above that local size requirement.

Substituting the density and character bound into the encounter condition
gives (L/4)*(6/25)>4sqrt(N)(1+ln N)+1. Solving for L yields precisely

    L>(200/3)*sqrt(N)*(1+ln N)+50/3.

No additional logarithmic factor is missing: the antipodal identity
already removed the time-prefix Fourier loss. This is a sufficient
length condition at N>=2^52, valid in either root parity. The proof
does not assert that every qualifying modulus satisfies it, nor that
every earlier local root window is unreachable. The reset consequences
retain their necessary fixed-prefix scope; ordinary Lychrel existence
and unrestricted auxiliary termination are not claimed.

## 7. Exact reviewed bindings

| Source | SHA-256 |
| --- | --- |
| docs/odd-pulse-robust-interval-union.md | f6779da90c2a6d240ad33ff1e62f67e828b1b73bfa1bd84fff68072d246c2ec8 |
| scripts/validate_odd_pulse_robust_interval_union.py | 4b92f22ff0ca53a6414511568e2bec7156e77456063a40c1f06d454202a1e4aa |
| results/odd_pulse_robust_interval_union.json | 800b8241f73f72827034846e36f61bca65a1d45e2cdec19b1bcfa0aaf19fb483 |
| docs/odd-pulse-conductor-refinement.md | b9143f0c4abe35102df9bc31ead7d0b7ea0841a0738b1d13a0a566580b7e504b |
| docs/odd-pulse-conductor-refinement-review.md | 2eb5142ef43d0d8eca7aa04e90f03410f475f512667b070162ef1b6b4835e76b |
| results/character_pulse_checkpoint_verification.json | 967fba9402a0fd7a2e5f1845a8cd446596677dd1ca221d0acce9765ab70f94a7 |

All nine prerequisite source hashes recorded by the interval-union
report were verified. Only this new review document was written for
the audit; the examined package and every inherited file were preserved.
