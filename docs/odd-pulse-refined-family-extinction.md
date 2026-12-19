# Pulse extinction for every qualifying power of 6661

## The result and its precise scope

For every positive integer k with k=1 modulo four, put

    N=6661^k, b=(N-7)/2, m=(N-9)/4,
    L=2220*6661^(k-1), P=L/2, J=P-2.

The complete incoming-superset first-site length-one pulse is empty by
relative phase J-1. This includes all earlier ordinary and exceptional
outer-boundary contacts. In this family the compulsory signed-root visit
has odd relative phase.

The proof has two parts. A refinement of the frozen character and
boundary-gap estimates proves the assertion analytically for every
qualifying exponent k>=5. The independently validated, archived complete
seed calculation supplies k=1. Thus the formerly uncovered exponents
k=5 and k=9 require neither their enormous reference cycles nor a new
raw-tail replay.

The frozen history reduction then gives a third normalized reset at the
absolute boundary i2-2. In the complete necessary L-pair inverse-prefix
relation, Pre^3(P_(0,1)) is empty and every fourth avoiding chain is
excluded. These conclusions have exactly the scope of
[the previous family theorem](odd-pulse-family-extinction.md) and
[the reset theorem](odd-two-critical-reset.md). They do not prove
ordinary reverse-and-add Lychrel existence, unrestricted auxiliary-map
termination, or an all-width entry bound.

This note only uses estimates already present in the frozen
[character proof](odd-pulse-character-bound.md),
[long-orbit proof](odd-pulse-long-orbit-extinction.md), and
[boundary-contact proof](odd-pulse-boundary-contact-constraints.md).
The improvement is to retain the single prime divisor and the exact
short-gap mass instead of their general upper bounds. All logarithms
below are natural.

## 1. The family and its arithmetic certificate

The [root-window family proof](odd-pulse-root-window.md), Section 5,
establishes that p=6661 is prime and

    ord_p(-2)=ord_p(2)=2220=4*3*5*37,
    (-2)^2220=1+1751p modulo p^2,
    (-2)^1560=3/5 modulo p,
    5^2220=5312 != 1 modulo p.

The nonzero lifting coefficient gives L=2220*p^(k-1) at every exponent.
It also lifts the critical coordinate into the root orbit. The last
congruence excludes the positivity trap already modulo p. These are
stationary-positive references with exactly two critical sites, halfway
power -1, and odd signed-root visit parity. Since p has order four
modulo 16 and p=5 modulo 16, the valuation-two condition is exactly
k=1 modulo four. All the pulse size assumptions hold already at k=1.

For the quantitative argument the useful consequences are

    omega(N)=1, L/N=2220/6661>1/16, L<N/3,
    gcd(2^j-1,N)=1 for 2<=j<=64.                    (1)

Here omega counts distinct prime divisors. The last identity follows
from ord_p(2)=2220>64: divisibility by p would require 2220 to divide j.
It consequently holds at every prime-power exponent, not just at a
checked finite list of moduli.

## 2. The unrelaxed character constants

Write H(N)=(1+log N)(2+log N). Before substituting a general divisor
bound, the frozen character theorem gives

    |s_t^0|<=8*2^omega(N)*sqrt(N)*H(N)+3.

The subgroup interval-visit argument of the frozen long-orbit theorem
similarly gives, for any unit c and any 0<=n<=P,

    |#{0<=j<n: c*4^j mod N in I}-n*U/phi(N)|
       <=2*2^omega(N)*sqrt(N)*H(N),                 (2)

where U is the number of units in the integer interval I. The unique
principal whole-group character contributes the main term n*U/phi(N).
The other terms are bounded after averaging character extensions with
the required inverse-index normalization. Equation (2) allows arbitrary
interval endpoints and does not replace a prefix by a full-period average.

In the present family these estimates become

    |s_t^0|<=16*sqrt(N)*H(N)+3,
    D(N)=4*sqrt(N)*H(N).                            (3)

No stronger character-sum theorem is needed for this refinement.

## 3. Uniform actual-memory control at N>=2^60

Let C(x)=x^(-1/2)(1+log x)(2+log x). Its logarithmic derivative with
respect to log x is

    -1/2+1/(1+log x)+1/(2+log x).

For x>=2^60, the elementary bounds 1/2<log 2<1 imply log x>30.
These strict logarithm bounds follow by integrating 1/u on [1,2].
The derivative is therefore at most -1/2+1/31+1/32<0. At the cutoff,
monotonicity and the upper bound log 2<1 give

    C(N)<61*62/2^30,
    16*61*62/2^30=1891/33554432<1/1024.

Consequently

    |s_t^0|<N/1024+3.                              (4)

Take K=64 in the frozen boundary-gap theorem. By (1) its exact mass is

    M_64(N)=sum_(j=2)^64 (28j+21)
           =14*64^2+35*64-49=59535.               (5)

For every actual history at phase t, write n=t-2. The theorem, which
includes ordinary boundary contacts between exceptional visits, says

    |Z_t|<=1+59535+floor(n/65), s_t=s_t^0+4Z_t.

Throughout 2<=t<=J, n<P<N/6. Thus (4)-(5) give

    |s_t|<N/1024+238147+2N/195.                    (6)

This is less than m/16=(N-9)/64. To see the margin explicitly,

    1/64-1/1024-2/195=877/199680>1/256,
    238147+9/64<2^18.

For N>=2^60 the coefficient margin times N exceeds 2^52, which
dominates the displayed constant. Hence

    |s_t|<m/16 on every actual history, 2<=t<=J.   (7)

The correction in (6) is essential: a bound on the formal center alone
would not give (7) after earlier exceptional switches.

## 4. A robust extinction interval contains enough units

The [lifted-memory theorem](odd-pulse-lifted-memory.md), in its early
extinction argument, proves extinction in three columns from an even-phase ordinary A state
when every surviving history has |s_t|<=m/16 and

    21m/32<=r_t<=43m/64.                           (8)

It remains valid after arbitrary earlier outer-boundary contacts. In
class A the reference coordinate is w=r+2m+6. Therefore use

    I=[2m+6+ceil(21m/32), 2m+6+floor(43m/64)].     (9)

These coordinates are strictly inside class A. Its number ell of
integers obeys

    ell>=m/64-1=(N-265)/256.

There are two terms in inclusion-exclusion for coprimality with a prime
power, so |U-ell*phi(N)/N|<=2. The elementary odd-modulus inequality
phi(N)>=sqrt(N) then gives

    U/phi(N)>=1/256-265/(256N)-2/sqrt(N)>1/512.    (10)

The final strict inequality holds at N=2^60 by rational arithmetic;
both subtracted terms decrease afterwards. A sharper one-term rounding
error is unnecessary. The main term in (2) uses this density among
units, not the density among all residues.

## 5. Force an even-phase visit with time left for extinction

In the canonical critical-A orientation,

    w_(2+2j)=-3*4^j modulo N.

The initial multiplier -3 is a unit. Select the even phases from 2
through P-6 inclusive. Since P=2 modulo four, their number is

    n_time=P/2-3=L/4-3.

Every selected phase t leaves t+3<=P-3=J-1. By (2)-(3) and (10),
the number of visits to (9) is greater than

    n_time/512-D(N).

Using L>=N/16 and the monotonic estimate from Section 3,

    n_time/512>=N/32768-3/512,
    D(N)/N<4*61*62/2^30.

The difference of the two coefficients is positive:

    1/32768-4*61*62/2^30
      =17640/2^30=2205/134217728>0.                (11)

At N>=2^60 this coefficient times N exceeds 3/512. Thus at least one
selected even phase belongs to I. If the pulse has not already died,
(7)-(9) apply simultaneously to every surviving path, and the robust
raw three-column lemma empties the entire frontier by J-1.

The proof forces a visit somewhere in the half-arc. It does not require
extinction at the odd signed-root column.

## 6. Close all exponents, including the archived k=1 case

Because 6661>2^12, every k>=5 has N=6661^k>2^60. Sections 1-5
therefore prove extinction for every qualifying exponent k>=5, including
the previously uncovered k=5 and k=9. The only remaining positive
exponent k=1 modulo four is k=1 itself.

For k=1, the frozen [pulse certificate](../results/odd_pulse_memory_certificate.json.gz)
has a base-3327 control with the following exact data:

| Quantity | Value |
| --- | ---: |
| N; m; L; P | 6661; 1663; 2220; 1110 |
| First and second absolute critical phases | 449; 1559 |
| First site complemented to critical A | true |
| Absolute seed boundary | 451 |
| Absolute target boundary i2-2 | 1557 |
| Absolute first empty boundary | 462 |
| Relative extinction phase; relative target J | 13; 1108 |

The [independent validation](../results/odd_pulse_memory_validation.json)
and [proof review](odd-pulse-memory-review.md) verify the complete
incoming seed superset and every tail layer of this control. In
particular the certificate's first tail layer is the full normalized
seed and its last layer is empty. This imports a previously verified
finite theorem; it does not infer uniform extinction from a sample.
The archived file hashes are

    certificate: 812b2f22dfa20839de28a1a4a8fc80b2c8c82a71ae8543d6a9bcf78e37f7e617
    validation:  8b7e1a5522212efd5afd52a45879f51b6212976fb0525c9ebaf9eb23a6cdebab

Since 13<J-1, this bridges k=1 to the analytic range and proves the
stated all-exponent family theorem. The older global uniform flags stay
false in their historical records; they describe the scope proved at
the time, not a prohibition on this later family-specific deduction.

## 7. Reset consequences and compatibility with local survivors

The frozen three-history reduction splits the inner word into the
stationary sector, the first-site length-one pulse, and the first-site
length-two pulse. The existing two-row reset handles the stationary
sector; the length-two sector is empty before i2-2. The theorem here
empties the complete incoming superset in the remaining sector. Every
depth-three stationary-prefix stack surviving to i2-2 must therefore
have all three normalized pending values equal to the reference value.

The frozen local reset theorem then starts with every one of the 4096
triples having that normalized value and arbitrary carry bits. Its
seven-column calculation excludes Pre^3(P_(0,1)), and its other
exclusions rule out every fourth avoiding chain in the complete
necessary L-pair prefix relation. No equality between the actual
root-reachable set and the incoming superset is needed for this step.

The long odd-root local windows constructed in the root-window note
remain valid local raw paths. Extinction by J-1 does not imply that
every earlier root window is unreachable, nor that every local window
must be incompatible with the seed. The result only asserts that no
actual seed path survives through the full tail to the stated boundary.

## 8. Verification and preserved approaches

Run only the new, inexpensive checker:

```sh
python3 -B scripts/validate_odd_pulse_refined_family_extinction.py
```

It uses exact integer and rational arithmetic for the prime/order/lift
certificate, the 63 short-gap gcds, monotonicity constants, memory and
unit-density margins, and visit-count positivity. It verifies the
archived k=1 hashes and extracts its scalar boundaries and layer sizes.
It does not replay raw transitions, enumerate a large orbit, or rerun
inherited suites. The mathematical proof of the unbounded inequalities
is Sections 1-6; the finite checks are arithmetic controls for it.

The earlier general proof used N>=2^128 and left k=1,5,9 outside its
analytic range. Its generic divisor and exponential gap-mass estimates
are valid but unnecessarily large for one prime divisor with local
order 2220. Optimizing a growing gap cutoff or evaluating huge digit
orbits is unnecessary: fixed K=64 already makes the exact mass small
enough. No failed numerical experiment is silently promoted to proof.

All non-overview files bound by the frozen character-pulse checkpoint are preserved:
2111 direct non-overview bindings and 2097 distinct bound paths. The
new report binds this proof, its checker, the frozen checkpoint, and
every imported proof or finite result used here.
