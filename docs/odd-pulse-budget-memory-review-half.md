# Independent review of half-character memory and weighted gap lengths

## Outcome and relation to the preceding review

The [half-character supplement](odd-pulse-adaptive-memory-half-character.md)
passes independent review with no blocking findings. The improved
all-history budget

    N>=2^28 => |s_t|<(N-105)/36

is valid throughout the usable critical half-arc. Its composition gives
complete first-site pulse extinction by J-1 for both relative root
parities in the qualifying stationary-positive, two-critical,
valuation-two reference class.

The [preceding independent review](odd-pulse-budget-memory-review.md),
including its exact general budget and terminal audit, remains frozen.
This new review checks the additional character estimate, the weighted
exceptional-gap argument, the lower cutoff, and the direct even-root
composition. The conclusions retain the necessary L-pair inverse-prefix
scope. Ordinary Lychrel existence, unrestricted termination, all-width
entry, and exhaustive smaller-modulus classification are not asserted.

The baseline remains `results/balanced_pulse_checkpoint_verification.json`,
SHA-256 `4ebf9a1dc4286607ffb21bc8c1eacbcb0926771698e9bfb8684ac1d12c8f9b18`.
All files created here are new reviewer-owned files.

## 1. The exact imprimitive half-sum identity

For an odd character chi modulo N induced from a primitive psi of
conductor q, let R contain the distinct prime factors of N absent
from q. For every d dividing R, N/d=q*h with h odd. Therefore

    floor((N-1)/(2d))=(q*h-1)/2
                    =q*(h-1)/2+(q-1)/2.

Every inclusion-exclusion prefix consists of complete primitive periods
followed by the same half-period. Since psi is nonprincipal, its complete
periods sum to zero. This proves exactly

    S_chi(N)=S_psi(q)*product_(p|R)(1-psi(p)),            (1)

where S denotes the prefix ending at half the canonical odd modulus.
Repeated powers of a missing prime do not add factors, and smaller
exponents of a prime already present in q do not require an exclusion.

The factor can genuinely vanish when psi(p)=1. For an upper bound,
its magnitude is at most 2^omega(R). The inherited conductor absorption
2^omega(R)*sqrt(q)<=sqrt(N) consequently applies to (1). No arbitrary
prefix estimate is substituted for this exact half-period reduction.

The conductor assumptions in the next step follow from qualification:
all primes dividing N, and hence q, are at least 13 and congruent to
one modulo four. An odd character has nonprincipal conductor q>1,
so q>=13 and q=1 modulo four. The proof would require adjustment
for an arbitrary odd conductor outside this class.

The independent companion checks (1) in exact root-of-unity arithmetic
for six induced characters with conductor 13. The controls include
repeated prime powers, two missing primes, a nontrivial factor, a
factor of magnitude two, and exact annihilation by a missing prime.
Every inclusion-exclusion prefix reduction is checked separately.

## 2. Primitive half-period pairing and its constants

Put M=(q-1)/2. The primitive Gauss inversion has coefficient magnitude
1/sqrt(q). Oddness makes the coefficients at h and q-h negatives.
Pairing those frequencies gives, up to an overall sign from the
Fourier convention,

    sum_(a=1)^M [exp(i*a*theta)-exp(-i*a*theta)]
      =i*[cos(pi*h/q)-(-1)^h]/sin(pi*h/q),
    theta=2*pi*h/q.                                    (2)

The absolute kernel is cot(pi*h/(2q)) for odd h and
tan(pi*h/(2q)) for even h. The argument lies strictly between zero
and pi/4. Thus cot x<=1/x follows from tan x>=x, while
tan x<=4x/pi follows from convexity and the chord joining zero to
pi/4. These inequalities apply to the entire paired frequency range.

Write q=4a+1. Keeping nonunit frequencies as a harmless upper bound,
the odd harmonic sum and even arithmetic sum give

    |S_psi(q)|
      <=sqrt(q)*[(1/pi)*(2+ln a)
                     +1/8+1/(4q)-3/(8q^2)].            (3)

The even-frequency identity used here is exact:

    (2/q^2)*a(a+1)=1/8+1/(4q)-3/(8q^2).

The positive correction 1/(4q) cannot simply be omitted. The author
retains it, then bounds it using q>=13. Specifically,

    1/8+1/(4q)<=15/104<3/20,
    2+ln a<ln q+2-ln 4<ln q+2/3.

Since the latter bracket is positive, 1/pi<8/25 may be substituted
without reversing the inequality. The remaining constant is exactly

    (8/25)*(2/3)+3/20=109/300.

Consequently

    |S_psi(q)|<sqrt(q)*[(8/25)*ln q+109/300].            (4)

Equations (1) and (4) prove the stated imprimitive half-sum bound.
The independent checker verifies the multiplied form of (2) as an
integer polynomial identity at every paired frequency for q=13,17,25.
The q=25 control tests the geometric identity and does not claim that
25 is a qualifying conductor. The analytic cotangent and tangent
inequalities are proved above, not inferred from these controls.

The complete parity sum has an extra factor two. Its normalized
subgroup-extension average retains that factor, and the odd-frequency
time-prefix norm contributes at most (16/25)*(1+ln(P/2)/2).
The memory cocycle contributes four and an additive bound three.
Thus the multiplier is precisely 4*2*(16/25)=128/25, giving

    |s_t^0|<(128/25)*sqrt(N)*B(N)*(1+ln(N/12)/2)+3,
    B(N)=(8/25)*ln N+109/300.                           (5)

The replacement of P/2 by N/12 uses the strict inherited order
bound. The zero and all even time frequencies still vanish as in
the preceding review.

## 3. The weighted gap count retains the length constraint

For E>0 exceptional visits let e_k count consecutive gaps of length
k. The unit-gap theorem gives e_k<=C_k=28k+20 for k>=2, the
number of gaps is E-1, and their total length is at most n. Subtract
the latter length divided by K+1 from the count:

    (E-1)-n/(K+1)
      <=sum_k (1-k/(K+1))*e_k
      <=sum_(k=2)^K (1-k/(K+1))*C_k.                   (6)

All terms with k>=K+1 are nonpositive. Dropping them is the correct
direction for an upper bound. The remaining weights are nonnegative,
so the individual capacity bounds can be substituted. For E=0 the
final inequality is immediate and requires no definition of E-1 gaps.

The exact mass is

    W_K=(14/3)*K^2+(58/3)*K-48+48/(K+1),
    E<=1+W_K+n/(K+1).                                  (7)

The moment sum behind it is
(28/3)*K^3+24K^2+(44/3)*K-48. Direct substitution proves
W_K=V_K-T_K/(K+1). Formula (7) is a real bound, so a floor
need not appear. It remains valid when the chosen K exceeds the
actual arc: only actual gaps below the order are used, and unused
positive capacity terms merely enlarge the bound.

This refinement includes ordinary boundary contacts inside each gap,
just as the frozen gap congruence did. Its leading optimized bound is
14*(3n/28)^(2/3)+O(n^(1/3)), a factor 3^(-1/3) below the
previous upper bound's leading coefficient. This compares two proved
upper bounds, not attainable raw event densities.

The independent companion checks the polynomial identities and tests
the bound against the maximum gap counts in selected relaxed capacity
models. Those models use only lengths and capacities; they are not
claimed to describe realizable raw trajectories.

## 4. Exact cutoff and both root parities

At N0=2^28, the previously proved rational logarithm bounds give the
formal coefficient

    2342464219/120000000000.

The normalized coefficient in (5) has logarithmic derivative

    -1/2+1/(ln N+109/96)+1/(2+ln(N/12)).

For N>=N0 one has ln N>18 and ln 12<3, so this is less than
-1/2+1/18+1/17<0. Hence the coefficient bound extends to every
larger N; it is not a finite numerical check of logarithms.

At K=167,

    W_K=2799922/21, 2/(3(K+1))=1/252.

Combining (5), (7), |s_t-s_t^0|<=4E, and n<P<N/6, then
subtracting from S=(N-105)/36 gives exactly

    (3602750467/840000000000)*N-14933195/28.

Its slope is positive, and at N0 its value is
506943471155623/820312500>0. The independent checker reproduces
each rational value. The discrete optimizer is also correct: the
successive differences of W_K+N0/(6(K+1)) increase strictly and
are -224194/10521 at K=166 and 73418/10647 at K=167.

For odd roots, N0>2112, so the preceding review's general budget
interface and complete terminal audit apply unchanged. Extinction is
by P-3=J-1, including a possible last useful visit at P-6.

For even roots, use the [centered root criterion](odd-pulse-centered-root-criterion.md),
not merely the older m-6 bound. It combines the preceding and root
columns with the inherited seed congruence and requires every survivor
to have |s_t|>=m-4=(N-25)/4. The new budget is strictly smaller:

    (N-25)/4-(N-105)/36=(2N-30)/9>0.

The [critical-root cocycle](odd-pulse-critical-root-cocycle.md) places
the compulsory even signed-root phase at 7<=t<=P-4. Thus its
two-column contradiction finishes by t+1<=P-3=J-1. Arbitrary
earlier boundary histories remain covered by the memory estimate and
the centered barrier. This proves the either-root conclusion directly
with the new memory bound.

## 5. Reproducibility

```sh
python3 -B scripts/odd-pulse-budget-memory-review-half.py
```

The new checker reuses only the integer cyclotomic arithmetic helpers
from the frozen independent review; it imports no author implementation.
It checks the exact half-sum identities, paired kernels, weighted mass,
cutoff and optimization, and verifies the source bindings of both the
preceding review report and the new author report. No historical suite,
broad scan, or raw frontier is replayed. The analytic arguments above
establish the unbounded claims; the finite checks supplement them.
