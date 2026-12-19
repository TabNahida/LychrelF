# Independent review of boundary contacts and exceptional-gap counting

## Verdict and evidence boundary

The derivations in
[the boundary-contact note](odd-pulse-boundary-contact-constraints.md)
support its stated necessary raw constraints and uniform sublinear event
bound. No blocking error was found in the complete boundary classification,
the centered recurrence, the short-gap congruence, or the counting argument.
Ordinary boundary visits inside an exceptional gap are retained correctly.

This review inspected the producer and its saved report, checked every
saved source binding, and independently checked the Boolean error extrema
and all formal boundary pairs. It did not rerun the 171,798-edge local
experiment. The reported numerical experiment is a control of the
formulas, not the proof of the unbounded theorem.

## 1. Complete boundary classification

For a normalized target, digit legality fixes the switch: z=-1 at
target -1, z=1 at target b, and z=0 at an ordinary target. Substituting
all sixteen pairs from {-1,0,2m,b} into

    y=rho+rho'-(b+1)z

leaves exactly six pairs when the output lies in [0,4m] and differs
from the omitted value 2m:

    0 -> 0: y=0,
    -1 -> 2m and 2m -> b: y=2m-1,
    0 -> -1 and b -> 0: y=b,
    2m -> 2m: y=4m.

The two-symbol inner alphabet associates these outputs uniquely with
C=0, m-1, b, and 3m respectively. The classification is exhaustive at
the normalized level; existence from a particular fiber still needs the
listed raw carry conditions.

Those conditions also follow directly. For 0 -> 0, y=0 forces both
pending and low digits to zero, so the source has e=f. The e=f=0 case
has u=v=0, giving the swapped first pair and excluding (a,d)=(1,0).
The e=f=1 case has u+v=2m, giving the midpoint solution and exactly
the two unequal-first-carry endpoint alternatives. For -1 -> 2m the
source fiber is forced and u=v=2m, giving the displayed swapped pair
and excluded (0,1) pair. For 0 -> -1 the target and low-digit bounds
force the source (e,f,p)=(0,1,1), again with u+v=2m. Complementation
supplies the remaining three cases without adding or dropping fibers.

Substitution into the phase-dependent reference constants gives exactly
the six coordinate cases in the note. Requiring the following reference
state to be interior is essential: some apparent solutions at r=m or
at an endpoint are rejected by that requirement. Each signed coordinate
pair is separated by P phases on the qualifying unit orbit. Consequently
the half-arc has at most one candidate from +/-5/4 and one from +/-7/4.
This statement limits consecutive boundary contacts; it does not bound
all boundary contacts by two.

## 2. The recurrence and exceptional-gap identity

The identity `2w=2r+c+2d+3 modulo N` holds separately in all four
ordinary classes. Using `4m=-9 modulo N` in the two output formulas
gives, with q=4rho+9,

    q'=-q-4w+delta-10z modulo N.

Direct Boolean extrema are [-14,14] in even phase and [-13,13] in
odd phase. These ranges safely include unrealizable Boolean combinations;
the argument uses them only as upper bounds.

For consecutive exceptional visits at a and a+k, every intervening
target is ordinary, including any occurrence of 0 or 2m. Thus the
intervening switches are zero. Only the last switch contributes, with
`q_(a+k)=-5z_(a+k-1)`. The geometric contribution of the reference is

    -4*sum_(j=0)^(k-1) (-1)^(k-1-j)*(-2)^j*w_a
      =4*(-1)^k*(2^k-1)*w_a.

Moving the last switch term to the other side therefore gives exactly

    4(2^k-1)w_a=A modulo N,
    A=-(-1)^k*q_(a+k)-q_a-(-1)^k*H,
    |A|<=14k+10.

The endpoint representatives have magnitude five; they are not replaced
by representatives depending on m. No post-boundary scalar existence
assumption enters this derivation. The omission of output 2m excludes
k=1, consistently with the raw boundary table.

## 3. Counting and universal asymptotics

On a nonrepeating n-column reference segment, the E exceptional targets
produce E-1 gaps. Gaps longer than K consume at least K+1 columns each,
so their number is at most floor(n/(K+1)). For fixed 2<=k<=K there are
28k+21 possible integers A. Each congruence has at most
gcd(2^k-1,N) solutions because four is invertible modulo odd N.
Distinct starting phases have distinct coordinates, so this counts
short gaps. Summing is a union bound; overlapping congruence solutions
cannot invalidate it. This proves

    E<=1+M_K(N)+floor(n/(K+1)).

For n>=16 and K=floor(log_2(n)/2), one explicit form of the universal
bound is

    E<=1+(28*log_2(n)+42)*sqrt(n)+2n/log_2(n).

The first additional term is o(n/log n), since
`(log n)^2/sqrt(n)` tends to zero. Thus the claimed O(n/log n) bound
is uniform in N and the base under the stated nonrepetition hypothesis.
It is not valid on an arbitrary segment repeatedly traversing a short
reference cycle. The actual first critical half-arc satisfies the
nonrepetition requirement.

## 4. Prime-power mass and explicit constants

For p=6661, the nonzero lifting coefficient gives

    gcd(2^k-1,p^h)
      =1+sum_(j=1)^h (p^j-p^(j-1))*1_(2220*p^(j-1) divides k).

This identity also confirms the truncation at h. Summing the weight
28k+21 over positive multiples of d_j gives
`14d_j*u_j*(u_j+1)+21u_j`. The unrestricted baseline sum from k=2
through K is `14K^2+35K-49`, including K=1 where it is zero. Hence
the exact mass formula has the correct endpoint and constant terms.

Each nonzero divisor layer contributes at most
`K*(p-1)/2220=3K` to the unweighted gcd sum. Therefore

    M_K <= (28K+21)*K*(1+3ell)
        <= 49K^2*(4+log K), K>=1.

The last inequality uses `ell<=1+log(K)/log(p)` when a divisor layer
is present and `3/log(p)<1`; it also holds when ell=0. The constants
are independent of h.

For an explicit interpretation of the stated asymptotic estimate, take
n>=32, H=log(n+2), x=(n/H)^(1/3), and K=floor(x). Then H>3, K>=1,
`log K<=H/3`, `4+log K<=2H`, and K+1>x. It follows that

    E <= 100*n^(2/3)*log(n+2)^(1/3), n>=32.

The constant 100 is conservative and is supplied here to make the
uniformity explicit. The exact mass formula in the original note is
stronger for numerical use. The saved horizon controls choose among
several K values; no claim that those choices are optimal is needed.

## 5. Scope and source bindings

The report contains 192 raw boundary edges, 1,040 reference columns,
24 extreme-reference columns, 171,798 locally generated raw edges,
696 gap certificates, and 2,398 ordinary-boundary intermediate-state
occurrences. The latter count is useful evidence that the validator
does not discard ordinary boundaries inside gaps. It also records
24 direct prime-power mass comparisons.

The bounds concern necessary corrections on actual paths. They do not
give seed reachability of a local witness, constrain the formal center
by themselves, or prove extinction at an odd signed root without another
argument. In particular a local zero-correction witness is consistent
with every event-count upper bound.

The independently reviewed source snapshots are:

| File | SHA-256 |
| --- | --- |
| docs/odd-pulse-boundary-contact-constraints.md | 2dfbca86e44b3a4dcfd27d263d2423c39c1b32338cca0d140116a42187de2d78 |
| scripts/validate_odd_pulse_boundary_contact_constraints.py | 7b3178aba84dc93d962ad68f128a2e45c5a4f79bbba1349b133d9ce59358aac0 |
| results/odd_pulse_boundary_contact_constraints_validation.json | 26e4adcf49b813d4a98d53fef14c34dc67ac073722612f08a384e176710adb4d |

All seven prerequisite hashes in that report were checked against disk.
The report binds the unchanged root-window checkpoint
`9c498b82c2fe2c9840716b75820343c7bc33fe669e498ea101708c5fdbd1d80e`.
No existing proof, producer, result, or checkpoint was modified by this
review.
