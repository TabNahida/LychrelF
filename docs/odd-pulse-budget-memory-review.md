# Independent review of adaptive pulse memory and the general cover budget

## Review outcome and exact scope

The [adaptive memory proof](odd-pulse-adaptive-memory-bound.md) passes
independent mathematical review, with no blocking findings. Its uniform
all-history estimate

    |s_t|<(N-105)/36, N>=2^30,

and the resulting qualifying auxiliary-pulse extinction by J-1 follow
from the stated assumptions. The same conclusion holds for either root
parity, using the inherited stronger cutoff 2^28 for even roots.

This review also verifies the more general interface to the frozen
[balanced-cover theorem](odd-pulse-balanced-orbit-cover.md). For a
qualifying odd-root reference, any all-history budget S satisfying

    S>=1, N>1280,
    S<=min((N-328)/32,(N-105)/36)                         (1)

at every eligible even starting phase suffices. The budget refers to
actual histories from the critical seed, which retain the exact lift
and the even-phase congruence s-2d=3 modulo four through every earlier
exceptional event. It does not authorize arbitrary restarted memories
without that congruence.

The reviewed quantifiers concern the stationary-positive, two-critical,
valuation-two reference class and its necessary L-pair inverse-prefix
relation. They do not assert ordinary Lychrel existence, unrestricted
termination, all-width entry, earlier-window unreachability, or completion
of the smaller-modulus classification.

The frozen checkpoint is
`results/balanced_pulse_checkpoint_verification.json`, SHA-256
`4ebf9a1dc4286607ffb21bc8c1eacbcb0926771698e9bfb8684ac1d12c8f9b18`.
This review creates only new reviewer-owned files. Its companion uses
no author implementation, historical test entry point, raw replay, or
broad base scan.

## 1. Why the unit-gap count removes the gcd loss

Write d=gcd(c,N)<N, and consider a unit solution of c*w=A modulo N.
Necessarily d divides the integer A. The value A=0 is impossible:
multiplication by the unit inverse of w would force N to divide c.
Hence, for |A|<=H, only the 2 floor(H/d) nonzero multiples of d
can contribute. Each congruence has at most d unrestricted solutions.
The union of their unit solutions therefore has size at most

    2d floor(H/d)<=2H.                                  (2)

This is a union bound. Distinct integer values of A that coincide
modulo N need not be distinct, and counting them again is harmless.
No cancellation between character sums or between raw histories is
being assumed here.

The frozen exceptional-gap congruence is

    4(2^k-1)w_a=A modulo N, |A|<=14k+10.                 (3)

The reference coordinates w_a are units and distinct throughout the
critical half-arc. The qualifying local-order argument gives
ord_N(2)=ord_N(-2)=L. An actual gap on n<L columns has k<=n<L,
so the gcd in (3) is strictly smaller than N. Thus (2) applies and
gives at most 28k+20 possible starting phases for each k.

The previously proved impossibility of consecutive exceptional visits
at distance one remains necessary: the sum begins at k=2. For E
exceptional target visits from the ordinary seed, there are E-1 gaps
when E>0. Gaps of length at least K+1 are disjoint and use at least
K+1 columns each. The resulting bound is exactly

    E<=1+V_K+floor(n/(K+1)),
    V_K=sum_(k=2)^K(28k+20)=14K^2+34K-48.               (4)

If K exceeds n or L, only actual lengths below L are counted by the
proof. Extending the nonnegative numerical sum to K preserves the
bound. Consequently the statement is valid for every integer K>=1.
In particular, a fixed K=185 remains legitimate even for a shorter
qualifying orbit.

The lifted decomposition s_t=s_t^0+4Z_t gives |Z_t|<=E because every
nonzero switch enters an exceptional target. Ordinary boundary contacts
inside a gap were retained in the derivation of (3), so none is removed
by this new count. Taking K of order n^(1/3) proves the claimed uniform
O(n^(2/3)) correction bound. For the author's precise choice
x=(n/28)^(1/3), K=floor(x), n>=28, one has n/(K+1)<28x^2 and
therefore E<42x^2+34x-47.

Both exclusions in (2) are substantive. A nonunit w can solve A=0
with d<N; a complete order return gives d=N even for unit w. The
author's negative controls retain these failures. They are excluded
in the theorem by the actual unit reference and the strict gap bound
k<L, rather than by an empirical search.

## 2. Primitive Fourier normalization and conductor absorption

The quadratic sine estimate is valid on the complete unit interval:

    sin(pi*x)>=pi*x*(1-x), 0<=x<=1.                     (5)

For 0<=x<=1/2 put y=pi*x. The alternating Taylor bound gives
sin y>=y-y^3/6. Since pi^2<12 and y<=pi/2, one has
y^3/6<=y^2/pi, proving (5) there. Reflection gives the other half.
No numerical approximation to sine is needed.

Let psi be a primitive nonprincipal character of conductor q, extended
by zero on nonunits, and define

    G(h)=sum_(a mod q) psi(a)*exp(2*pi*i*h*a/q).

The frozen primitive argument proves G(h)=0 at nonunit frequencies and
G(h)=conjugate(psi(h))*G(1) at unit frequencies. Parseval then yields
|G(1)|=sqrt(q). Fourier inversion has coefficient G(h)/q, so its
nonzero coefficients have magnitude 1/sqrt(q). This normalization is
essential: neither sqrt(q) nor 1/q is the correct magnitude alone.

The geometric prefix sum has magnitude at most
1/abs(sin(pi*h/q)). By (5),

    1/sin(pi*h/q)<=(q/pi)*(1/h+1/(q-h)), 1<=h<q.

Summing all nonzero frequencies, including nonunits as an upper bound,
therefore gives

    |sum_(a=1)^M psi(a)|
      <=(1/sqrt(q))*(2q/pi)*H_(q-1)
      <=(2/pi)*sqrt(q)*(1+ln q).                         (6)

Lengths exceeding q reduce modulo q because the full character sum
is zero. The argument uses primitivity and nonprincipality, and applies
to both character parities.

For a nonprincipal character modulo qualifying N induced from psi,
the excluded primes absent from q contribute exactly 2^omega(R)
inclusion-exclusion terms. Every such prime is at least 13, so

    4^omega(R)*q<=N.

Combining this with (6), before replacing q by N, proves the same
bound with sqrt(N) and ln N. Repeated prime powers and a conductor
containing only some of their exponents do not add exclusion terms.
The principal conductor is not included in this nonprincipal argument.

On units, canonical parity satisfies f_N(N-x)=-f_N(x). Ambient even
characters, including the principal character, therefore have zero
complete parity sum. For odd characters the exact identity

    sum_x f_N(x)chi(x)
      =-2chi(2)*sum_(a=1)^((N-1)/2) chi(a)

gives the bound (4/pi)*sqrt(N)*(1+ln N). A character of <4>
extends to the unit group. The usual extension formula averages the
d ambient characters with weights of magnitude 1/d, where d is the
subgroup index. Hence the same complete-sum bound applies to each
twisted orbit sum without an extra factor d.

## 3. Odd time support and the incomplete-prefix estimate

Put P=ord_N(4)=L/2. Qualifying arithmetic gives
4^(P/2)=-1. For any unit c, the parity sequence
f_j=f_N(c*4^j) obeys

    f_(j+P/2)=-f_j.

Pairing the two half-periods in a complete time Fourier sum produces
the factor 1-(-1)^l. Thus every even frequency vanishes, including
the zero frequency. This is an exact identity, established before
the triangle inequality; it is not a presumed balance of a prefix.

For an interval indicator of length n<=P, use normalized coefficients

    I_hat(l)=(1/P)*sum_(j=0)^(n-1) exp(-2*pi*i*l*j/P).

Only odd l remain when reconstructing its parity sum. The geometric
bound and (5) give

    sum_(l odd)|I_hat(l)|
      <=(1/pi)*sum_(l odd)(1/l+1/(P-l))
      =(2/pi)*sum_(j=0)^(P/2-1)1/(2j+1).                (7)

Here P is even, so reflection l -> P-l preserves oddness. With
M=P/2, convexity of 1/x gives, for j>=1,

    1/(2j+1)<=(1/2)*integral_j^(j+1) dx/x.

The j=0 term is exactly one. Summing proves that (7) is at most
(2/pi)*(1+(ln M)/2), also when M=1. Translation of the interval
only changes coefficient phases.

The exact memory cocycle contributes a factor four and an additive
bound three for the two possible phase parities. Combining the two
Fourier estimates therefore gives precisely

    |s_t^0|<=(32/pi^2)*sqrt(N)*(1+ln N)
                          *(1+(ln(P/2))/2)+3.          (8)

The constant is 4*(4/pi)*(2/pi), and no zero-frequency term is
added. Finally L<N/3 implies P/2<N/12, so the replacement of
ln(P/2) by ln(N/12) is strict and valid. The number of base-four
steps in the inherited cocycle lies within the range of this interval
estimate. Every actual history is then controlled by (4) in addition
to its formal memory, rather than by (8) alone.

The independent companion checks these normalizations exactly in
cyclotomic rings, using four primitive characters of conductors 9 and
13, including both parities and a composite conductor. It checks
nonunit-frequency vanishing, unit-frequency substitution, the exact
Gauss norm, and all additive inversion coefficients. Three separate
parity orbits of periods 6, 14, and 26 check every even frequency and
every incomplete prefix reconstructed using odd frequencies alone.
These small algebraic controls verify formulas, not qualification or
raw survival for the selected moduli.

## 4. Rational cutoff and its extension to every larger modulus

The displayed finite integral and exponential certificates correctly
prove

    25/8<pi<10/3, ln 2<347/500,
    ln 2>56/81, ln 3>13/12,
    ln 12>799/324>49/20, ln 12<3.                       (9)

All are independently checked using rational arithmetic. In particular,
pi^2<12 justifies (5), and 32/pi^2<2048/625. At N0=2^30,
the formal-memory coefficient is bounded strictly by

    (2048/625)*(1091/50)*(2037/200)/2^15
      =2222367/100000000.                              (10)

This estimate is uniform, not just a check at one integer. The function
x^(-1/2)(1+ln x)(1+(ln(x/12))/2) has logarithmic derivative

    -1/2+1/(1+ln x)+1/(2+ln(x/12)).

For x>=N0, (9) gives ln x>20 and ln 12<3, making the derivative
less than -1/2+1/21+1/19<0. Hence (10) holds for every x>=N0.

At K=185, V_K=485392 and n=t-2<P<N/6. Equations (4) and (8)
therefore bound every actual memory strictly by

    (2222367/100000000+1/279)*N+7+4*485392.

Subtracting this from (N-105)/36 gives exactly

    (6106623/3100000000)*N-23298935/12.                  (11)

The coefficient is positive. The value at N0 is
25220858289079/145312500>0, so (11) remains positive above the
cutoff. This proves the claimed all-history memory budget uniformly.

The integer optimization assertion is also correct. The increment of
V_K+N0/(6(K+1)) is

    28K+48-N0/(6(K+1)(K+2)).

Its next increment increases by
28+N0/(3(K+1)(K+2)(K+3))>0. The increments at 184 and 185 are
-37456/51615 and 4324988/52173, respectively. Therefore 185 is
the exact integer minimizer within this stated one-parameter bound.
Optimality of the overall extinction cutoff is not asserted.

## 5. General all-history budget for the balanced cover

The two terms in (1) are equal at N=2112. The first is the smaller
on 1280<N<=2112, and the second is the smaller thereafter. Thus
S=(N-105)/36 is admissible for every N>=2112. The alternative
S=(N-328)/36 is a conservative admissible choice for every N>1280.

The first inequality in (1) immediately supplies N>=32S+328.
For S>=1 it also implies N>=16S+252, since the difference between
the two right sides is 16S+76. The second supplies N>=36S+105,
which is exactly the inherited local requirement m>=9S+24. These
are all the core-containment and local-size inequalities used in the
four-column theorem. Its A/C intervals and their antipodes retain
their closed integer endpoints: an integer within the real interval
automatically satisfies its ceiling/floor version.

The inherited terminal calculation must also remain valid. For the
P-6 core coefficients a=41,89,169,217, the eight endpoint margins
multiplied by 256 are

    c*N-16S-d,
    (c,d)=(13,161),(3,15),(5,137),(11,39),
          (13,33),(3,143),(5,9),(11,167).                (12)

Condition 3N>=16S+143 suffices together with N>1280. It follows
immediately from N>=32S+328, since
3(32S+328)-(16S+143)=80S+841>0. As an independent arithmetic
audit, the companion substitutes the exact largest allowed S on both
branches of (1) and verifies every margin in (12) as an affine
function throughout the complete branch interval. The finite first
branch includes both endpoints; its local-size margin decreases to
zero at 2112 and must not be treated as increasing.

The arithmetic cover itself needs N>1280, gcd(N,30)=1, and 3K=5K
for K=<4>.
It does not depend on S or on the earlier linear-in-L estimate. The
qualifying odd-root hypotheses supply these conditions and the actual
seed phase w_t=-3*4^((t-2)/2) at even t. Antipodal symmetry transfers
a full coset hit to one of the even phases 2,4,...,P. The complete
terminal audit then gives:

* A hit through P-8 dies within four columns, before P-3.
* A hit at P-6 belongs to the three-column region by (12), and dies
  at P-3 exactly.
* At P-4 the only core coefficients are 9 and 41 out of
  25,9,57,41 modulo 64. Their displacement 3/(64N) is smaller
  than the puncture radius 1/4096 for N>1280, so they are excluded.
* The phases P-2 and P lie outside the core.

The usable class has P>=10; alternatively the inherited packing bound
excludes P=2 or 6 when N>1280. Every necessary local reference
window is therefore within the same usable pulse segment. No candidate
late hit is simply discarded without its terminal justification.

Consequently (1), with actual all-history seed memory, suffices for
extinction by P-3=J-1. The adaptive theorem uses this at
S=(N-105)/36 and N>=2^30. It no longer needs the earlier split by
orbit length. This is a new composition of frozen results, not a
retroactive alteration of their original sufficient hypotheses.

## 6. Reproducibility and evidence boundary

Run the new independent checker:

```sh
python3 -B scripts/odd-pulse-budget-memory-review.py
```

The checker independently reconstructs finite Fourier identities with
integer polynomial arithmetic, verifies selected unit-congruence counts,
checks the exact rational cutoff and discrete optimization, and checks
the complete affine budget margins. It also binds the reviewed author
files and checks every source binding in the author's report.

The proof of the unbounded statements is the algebra and analysis
reviewed above. Finite controls supplement that proof; they are not
used to infer it. Raw frontier propagation and the finite arithmetic
classification belong to separate packages in this round and are not
claimed as results of this review. This is an independent mathematical
review with exact computational checks, not a proof-assistant
formalization.
