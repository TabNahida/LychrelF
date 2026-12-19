# Unit-gap cancellation and odd Fourier support in pulse memory

## Result and scope

Consider the qualifying stationary-positive, two-critical, valuation-two
odd-base reference used in the [balanced-cover theorem](odd-pulse-balanced-orbit-cover.md).
Write

    b=2m+1, N=4m+9, L=ord_N(-2), P=L/2, J=P-2.

For every actual history from the critical pulse seed, throughout its
usable first half-arc, this note proves

    N>=2^30  =>  |s_t|<(N-105)/36.                         (1)

The complete first-site incoming superset therefore becomes empty by
J-1 for every qualifying reference with N>=2^30, of either relative
root parity. For odd roots, (1) supplies the memory budget for the
existing punctured balanced cover, independently of orbit length. Even
roots already have the reviewed stronger cutoff 2^28. The inherited
history reduction gives the third normalized reset and excludes fourth
avoiding chains in the same necessary L-pair inverse-prefix relation.

This improves the preceding uniform cutoff 2^44 by a factor of 16384.
The main new statements are not a numerical optimization: unit reference
coordinates remove the exceptional-gap gcd loss entirely, and
antipodality removes every even frequency from the memory estimate.
A general parameterized memory bound appears in (14) below.

These remain auxiliary-prefix results. They do not prove ordinary
Lychrel existence, unrestricted auxiliary termination, all-width entry,
or unreachability of an earlier local root window. The smaller qualifying
range is not declared exhaustively checked. No historical scan or test
suite is rerun in this package.

## 1. A unit congruence has fewer small right-hand sides

Let N be odd, let c be an integer with d=gcd(c,N)<N, and restrict w to
unit residues modulo N. For any H>=0, the number of such w for which

    c*w=A modulo N, |A|<=H

for at least one integer A is at most

    2*d*floor(H/d)<=2H.                                  (2)

Indeed d must divide A. The right-hand side A=0 is impossible: multiplying
c*w=0 by the inverse of w would imply N divides c, contrary to d<N.
There are only 2 floor(H/d) remaining possible multiples of d in the
stated interval. Each linear congruence has at most d solutions, before
restricting to units. Summing these bounds proves (2). Different A may
coincide modulo N; counting their solutions more than once only increases
the upper bound.

The excluded A=0 is essential. At N=65537 and c=4*(2^32-1), every
unit is a solution with A=0, because d=N. There are 65536 such residues,
far more than 2*(14*32+10)=916. Thus the lemma must not be applied at a
complete order return. Likewise the unit hypothesis is essential to the
argument excluding zero; it is an inherited property of the actual
reference, not an assumption about arbitrary scalar trajectories.

## 2. A uniform quadratic mass for exceptional gaps

The [boundary-contact theorem](odd-pulse-boundary-contact-constraints.md)
proves that consecutive exceptional visits k columns apart satisfy

    4*(2^k-1)*w_a=A modulo N, |A|<=14k+10.                (3)

All intermediate ordinary boundary contacts are allowed. Consecutive
exceptional visits have k>=2. The qualifying reference is a unit orbit:
its initial coordinate is a unit because gcd(N,3)=1, and multiplication
by -2 preserves that fact. The inherited local-order argument also gives
ord_N(2)=ord_N(-2)=L. On a segment of n<L columns, every actual gap has
k<=n<L, so gcd(2^k-1,N)<N.

Apply (2) to (3). For each fixed k there are at most 28k+20 possible
starting coordinates, independently of the gcd and of the prime support
of N. Reference coordinates do not repeat on this segment, so the same
bound applies to starting phases across every actual history.

For K>=1 define

    V_K=sum_(k=2)^K (28k+20)=14K^2+34K-48.               (4)

If E is the number of exceptional target visits from an ordinary seed,
then

    E<=1+V_K+floor(n/(K+1)).                             (5)

There are E-1 gaps after the first visit. The gaps longer than K are
nonoverlapping and have total length at most n, giving the last term.
The remaining gaps use (2)-(4). If K>=L, the proof only sums actual
lengths k<=min(K,n), all still below L; extending the numerical sum to
K is harmless. Thus (5) is valid for every choice of K>=1, without an
unstated requirement K<L.

The lifted-memory decomposition is

    s_t=s_t^0+4Z_t, |Z_t|<=E, n=t-2.

Consequently every actual history satisfies

    |s_t-s_t^0|<=4+4V_K+4 floor((t-2)/(K+1)).             (6)

This strengthens the previous generic O(n/log n) bound to a uniform
O(n^(2/3)) bound. For n>=28, put x=(n/28)^(1/3) and K=floor(x).
Then K<=x<K+1, and (5) gives explicitly

    E<42x^2+34x-47.                                     (7)

The special prime-power mass remains a valid historical result, but its
order of growth is no longer needed for the uniform estimate. The
previous exponential gcd mass was an overestimate caused by counting
all small integers A independently of their required divisibility and
then multiplying by the gcd.

## 3. A quadratic sine bound and primitive character normalization

For 0<=x<=1,

    sin(pi*x)>=pi*x*(1-x).                              (8)

On 0<=x<=1/2, put y=pi*x. The elementary Taylor lower bound
sin(y)>=y-y^3/6 and pi^2<12 give

    y-y^3/6 >= y-y^2/pi = pi*x*(1-x),

since y<=pi/2<6/pi. Reflection around x=1/2 proves the other half.
Section 6 provides rational certificates for the only bounds on pi
needed here. Thus, for 1<=h<q,

    1/sin(pi*h/q)<=(q/pi)*(1/h+1/(q-h)).

Let psi be any primitive nonprincipal character of conductor q. The
[reviewed Gauss/Fourier proof](odd-pulse-character-bound.md) gives Fourier
coefficients of magnitude 1/sqrt(q) at unit frequencies and zero
elsewhere. A finite geometric sum at h has magnitude at most
1/abs(sin(pi*h/q)). Keeping all nonzero frequencies as an upper bound
therefore proves, for every prefix length M,

    |sum_(a=1)^M psi(a)|
      <=(2/pi)*sqrt(q)*H_(q-1)
      <=(2/pi)*sqrt(q)*(1+ln q).                         (9)

Full periods contribute zero, as in the inherited proof. No assumption
that psi is odd is needed in (9).

Now let chi modulo N be induced from psi, and let R contain the primes
of N absent from q. Inclusion-exclusion introduces 2^omega(R) terms.
Every prime divisor of a qualifying N is at least 13, and the
[conductor absorption](odd-pulse-conductor-refinement.md) gives

    2^omega(R)*sqrt(q)<=sqrt(N).

Applying (9) before that absorption proves the same bound with q
replaced by N for every nonprincipal chi modulo N.

For the canonical parity function f_N(x)=2*(x modulo two)-1, even
characters have complete sum zero. Odd characters satisfy the exact
identity

    sum_(x mod N) f_N(x)*chi(x)
      =-2*chi(2)*sum_(a=1)^((N-1)/2) chi(a).

It follows that every complete parity-character sum has magnitude at
most

    (4/pi)*sqrt(N)*(1+ln N).                            (10)

The normalized subgroup-extension average used in the inherited proof
preserves this bound: its d ambient characters have coefficients of
absolute value 1/d. No subgroup-index factor is lost or introduced.

## 4. Antipodality removes the even time frequencies

Set K0=<4>, with |K0|=P, and fix any unit c modulo N. Qualifying
arithmetic gives 4^(P/2)=-1 modulo N. For

    f_j=f_N(c*4^j), 0<=j<P,

we therefore have f_(j+P/2)=-f_j. The complete twisted sum at frequency
l is zero whenever l is even, including l=0: pairing j with j+P/2
contributes the factor 1-(-1)^l. This exact cancellation precedes any
triangle inequality.

Let I_n be an interval indicator on Z/PZ. Its normalized Fourier
coefficient obeys

    |I_hat_n(l)|<=1/(P*abs(sin(pi*l/P)))

for l!=0. Apply (8) and sum only odd frequencies. With M0=P/2,

    sum_(l odd)|I_hat_n(l)|
      <=(2/pi)*sum_(j=0)^(M0-1) 1/(2j+1)
      <=(2/pi)*(1+(1/2)*ln M0).                         (11)

The first equality in the upper estimate uses the fact that P-l is
odd exactly when l is odd. For the last step, convexity of 1/x gives

    1/(2j+1)<=(1/2)*integral_j^(j+1) dx/x, j>=1.

Keep the j=0 term equal to one and sum the integrals. This proves
(11), including M0=1, when the sum of integrals is empty. A translation
of the interval changes only Fourier phases, so the estimate applies
to every consecutive interval of length at most P.

Combining (10) and (11), then multiplying by the memory cocycle's
factor four and retaining its additive bound three, proves

    |s_t^0|<=(32/pi^2)*sqrt(N)*(1+ln N)
                         *(1+(1/2)*ln(P/2))+3.          (12)

The exact factor is 4*(4/pi)*(2/pi)=32/pi^2. The new frequency
restriction uses antipodality of the parity sequence, whereas the
balanced fatal-region cover uses antipodality of an interval indicator;
these are separate applications with different conclusions.

The qualifying order bound L<N/3 gives P<N/6. Therefore (12) implies

    |s_t^0|<(32/pi^2)*sqrt(N)*(1+ln N)
                         *(1+(1/2)*ln(N/12))+3.         (13)

Together, (6) and (13) give the advertised adaptive all-history bound:
for any K>=1, throughout the usable half-arc,

    |s_t|<(32/pi^2)*sqrt(N)*(1+ln N)
                         *(1+(1/2)*ln(N/12))
              +7+4V_K+2N/(3*(K+1)).                    (14)

The actual horizon t-2 can be kept in (6) when a particular instance
allows a sharper value. No lower bound on L is used in (14).

## 5. Why the larger memory budget is admissible

The punctured balanced cover supplies a hit independently of L for
qualifying odd-root references with N>1280. Its exact raw and terminal
composition requires

    N>=32S+328, N>=16S+252, N>=36S+105,
    3N>=16S+143.                                        (15)

For every N>=2112 choose

    S=(N-105)/36.                                       (16)

Then the local-size condition is exact: m=9S+24. The remaining margins
are respectively

    N-32S-328=(N-2112)/9,
    N-16S-252=(5N-1848)/9,
    3N-16S-143=(23N-867)/9.

All are nonnegative. Thus the balanced-cover proof needs only the
memory estimate (1), rather than its old sufficient condition
N>=60L+328. In particular there is no need to divide the proof into
short- and long-orbit cases or to establish a new interval-discrepancy
encounter estimate.

The final-phase audit is inherited intact: hits through P-8 use four
columns; a hit at P-6 uses the old three-column region; P-4 is excluded
by the punctures; P-2 and P miss the core. Extinction is therefore no
later than P-3=J-1. The budget controls all actual incoming histories,
including every earlier exceptional switch, not just the formal path.

## 6. Exact rational constants at N0=2^30

The companion uses rational arithmetic only. The following finite
certificates suffice:

* Integrating the alternating geometric bounds for 1/(1+x^2) on
  [0,1] gives

      4*sum_(j=0)^63 (-1)^j/(2j+1) < pi
        < 4*sum_(j=0)^6 (-1)^j/(2j+1).

  The left rational is greater than 25/8; the right is less than
  10/3. Hence 32/pi^2<2048/625 and pi^2<12.
* The seven-term exponential sum at 347/500 is greater than two,
  proving ln 2<347/500.
* The positive identity

      ln((1+z)/(1-z))=2*sum_(j>=0) z^(2j+1)/(2j+1)

  gives ln 2>56/81 and ln 3>13/12 from their first two terms.
  Thus ln 12>799/324>49/20. Also exp(3)>1+3+9/2+27/6=13,
  so ln 12<3.

At N0=2^30, sqrt(N0)=2^15 and ln N0<1041/50. Therefore the
coefficient of N in (13) is strictly less than

    (2048/625)*(1091/50)*(2037/200)/2^15
      =2222367/100000000.                              (17)

The function

    A(x)=x^(-1/2)*(1+ln x)*(1+(1/2)*ln(x/12))

is decreasing for x>=N0. Its logarithmic derivative is

    -1/2+1/(1+ln x)+1/(2+ln(x/12)).

Here ln x>20 and ln 12<3, so this is less than
-1/2+1/21+1/19<0. Hence (17) holds uniformly above N0.

Choose K=185. Formula (4) gives V_185=485392, and (14) becomes

    |s_t|<(2222367/100000000+1/279)*N+7+4*485392.        (18)

Subtract the right side from (N-105)/36. The exact result is

    (6106623/3100000000)*N-23298935/12.                 (19)

Its coefficient is positive, and at N0 its value is

    25220858289079/145312500 > 0.                       (20)

Thus (18) proves (1) for every N>=2^30.

This K is the exact integer minimizer of the continuous-horizon gap
bound V_K+N0/(6*(K+1)). Consecutive differences are

    28K+48-N0/(6*(K+1)*(K+2)),

which strictly increase with K. At K=184 and 185 they are respectively
-37456/51615 and 4324988/52173, so the minimum is at 185. This
finite choice certifies the stated cutoff; it is not claimed optimal
among stronger character estimates or all possible pulse arguments.

## 7. Reproducibility and retained limitations

Run

```sh
python3 -B scripts/validate_odd_pulse_adaptive_memory_bound.py
```

The validator checks the rational pi and logarithm certificates, the
quadratic mass identity and minimizer, every budget margin, selected
unit-congruence counts, and exact antipodal parity cancellation on four
selected modular orbits. It preserves all 2189 direct non-overview
bindings of the balanced checkpoint across 2173 distinct paths and
checks the source bindings of its imported reports. These controls do
not replace the analytic proof in Sections 1-6. No numerical trigonometry,
floating-point logarithm, solver, historical raw replay, or broad modulus
scan is used.

A negative control retains the complete-return congruence for which A=0
cannot be removed. The new O(n^(2/3)) estimate is applied only on a
nonrepeating unit reference arc with actual gap lengths below the order
of two. It does not constrain arbitrary nonunit or periodic scalar
histories. The remaining mathematical tasks include smaller qualifying
moduli and the bridge from these necessary auxiliary-prefix relations
to unrestricted dynamics and ordinary Lychrel existence.
