# Long stationary orbits force pulse extinction in either root parity

## The theorem and its scope

Assume the stationary-positive, two-critical, valuation-two odd-base
pulse setting. Write

    b=2m+1, N=4m+9, L=ord_N(-2), P=L/2, J=P-2.

If

    N>=2^128 and L>=N/16,                            (1)

the complete incoming-superset first-site length-one pulse is empty
by relative phase J-1. The compulsory signed-root visit may be even
or odd. Earlier ordinary and exceptional outer-boundary contacts are
allowed.

More generally, at the same modulus cutoff it suffices that

    L>8192*N^(3/4)*(1+log N)*(2+log N)+12.           (2)

All logarithms are natural. The result is an interval-visit theorem:
a suitable even-phase reference state is forced somewhere in the
critical half-arc. It does not require the signed-root column itself
to kill the pulse.

The frozen history reduction consequently gives the third normalized
reset at absolute phase i2-2 and excludes fourth avoiding chains in
the complete necessary L-pair inverse-prefix relation. These are the
same consequences and scope as the
[earlier family theorem](odd-pulse-family-extinction.md). They do not
assert unrestricted auxiliary-map termination, an all-width entry
bound, or ordinary reverse-and-add Lychrel existence.

In particular the theorem applies to the odd-root family

    N=6661^k, k=1 modulo four, k>=13.               (3)

No new raw replay of k=1,5,9 is claimed here. The cutoff is conservative.

## 1. Imported estimates and the interval to be visited

The [formal-memory character theorem](odd-pulse-character-bound.md)
proves, throughout the usable half-arc,

    |s_t^0|<=16*N^(3/4)*(1+log N)*(2+log N)+3.      (4)

It also establishes gcd(N,15)=1, `L<N/3`, and

    2^omega(N)<=2*N^(1/4),                          (5)

where omega counts distinct prime divisors. Every prime divisor is one
modulo four and at least 13. The base-independent factor two in (5)
allows the possible factor 13; every other prime is at least 17.

The [boundary-gap theorem](odd-pulse-boundary-contact-constraints.md)
proves, for an actual history after n=t-2 columns,

    |Z_t|<=1+M_K(N)+floor(n/(K+1)),
    M_K(N)<= (28K+21)*2^(K+1),
    s_t=s_t^0+4Z_t.                                (6)

The first critical half-arc is nonrepeating, as required in that
counting theorem. Ordinary boundary visits between exceptional events
remain included. The accompanying
[independent review](odd-pulse-boundary-contact-review.md) checks this
point and the complete gap count.

The robust three-column extinction lemma from
[the lifted-memory theorem](odd-pulse-lifted-memory.md) applies whenever
the relative phase t is even, the reference is A with

    21m/32<=r_t<=43m/64, and |s_t|<=m/16           (7)

on every history. It gives emptiness at t+3, including earlier boundary
histories. The reference coordinate in class A is w=r+2m+6. Therefore
the integer interval to be visited is

    I=[2m+6+ceil(21m/32), 2m+6+floor(43m/64)].      (8)

Its coordinates are strictly within the ordinary A class. At the large
cutoff all size assumptions of the local extinction lemma hold.

## 2. Uniformly small actual memory on the whole half-arc

Set

    B(x)=x^(-1/4)*(1+log x)*(2+log x).

Its logarithmic derivative with respect to log x is

    -1/4+1/(1+log x)+1/(2+log x),

which is negative for log x>=8. At x>=2^128, use
`1/2<log 2<1` to obtain

    16*B(x)<16*129*130/2^32<1/1024.

The last inequality is exact rational arithmetic. Thus (4) gives

    |s_t^0|<N/1024+3.                              (9)

Take K=64 in (6), so `M_K<=1813*2^65`. For every relevant t<=J,
`n=t-2<P<N/6`. Hence

    |s_t|<N/1024+7+7252*2^65+2N/195.              (10)

This is smaller than m/16=(N-9)/64 for every N>=2^128. Indeed the
coefficient difference is

    1/64-1/1024-2/195=877/199680>1/256,

whereas the remaining positive constant satisfies

    7+9/64+7252*2^65<2^79.

At the cutoff the coefficient margin alone exceeds 2^120. Both sides
of this comparison are fixed exact integers or rational numbers; no
floating-point estimate certifies it. Since the coefficient is positive,
the inequality persists as N increases. We have proved

    |s_t|<m/16 for every actual history and 2<=t<=J. (11)

This uses the entire pathwise correction. Replacing actual memory by
its formal center without (6) would not justify (11).

## 3. The interval contains enough units

Let ell be the number of integers in I and U the number coprime to N.
Rounding the endpoints in (8) gives

    ell>=m/64-1=(N-265)/256.

Inclusion-exclusion over the distinct prime factors of N gives

    |U-ell*phi(N)/N|<=2^omega(N).                  (12)

For each squarefree divisor, the number of its multiples in an integer
interval differs from ell divided by that divisor by less than one.
Summing those errors proves (12).

For odd N, phi(N)>=sqrt(N). This follows factor by factor from
`p^(a-1)*(p-1)>=p^(a/2)` for every odd prime p and a>=1, then by
multiplication. Combining this with (5) and (12) yields

    U/phi(N)>=1/256-265/(256N)-2*N^(-1/4)>1/512,   (13)

for N>=2^128. The two subtracted terms decrease with N, and their
sum at 2^128 is already less than 1/512. The unit density, rather
than the density among all residues, is the main term needed below.

## 4. Character sums for an arbitrary interval

For every nonprincipal character chi modulo odd N,

    |sum_(x in I) chi(x)|
      <=2*2^omega(N)*sqrt(N)*(1+log N).             (14)

Characters are extended by zero on nonunits. To verify the parity issue
in this extension of the formal-memory proof, let psi be the primitive
character inducing chi, of conductor q>1. The elementary Gauss-sum
argument in that proof uses primitivity and nonprincipality to give
zero at nonunit Fourier frequencies and magnitude sqrt(q) at unit
frequencies. It does not require psi to be odd. Consequently the same
geometric-sum and sine estimates prove

    |sum_(a=1)^M psi(a)|<=sqrt(q)*(1+log q)

for primitive even characters as well as odd ones.

Inclusion-exclusion for the primes dividing N but not q gives at most
2^omega(N) such primitive prefix sums. Taking the difference of two
prefixes for the two endpoints of I adds the factor two in (14).
This deals with imprimitive characters without assuming that N is
prime or that the character conductor equals N. The principal
character is deliberately excluded from (14); it has interval sum U.

## 5. The principal term in subgroup and time averages

Let G be the unit group modulo N and K=<4>, of order P and index
d=phi(N)/P. Fix any unit c. For a character chi of K, define

    A_chi=sum_(h in K) 1_I(c*h)*chi(h).

Every character of K extends to G. Averaging its d extensions, as in
the normalized character proof, expresses A_chi as an average of
complete interval character sums, with coefficients of modulus one.
There is a principal character of G in this extension set if and only
if chi is trivial; it then occurs exactly once and has coefficient one.
Its contribution is U/d=P*U/phi(N). Therefore (14) gives

    |A_chi-1_(chi trivial)*P*U/phi(N)|
      <=2*2^omega(N)*sqrt(N)*(1+log N).             (15)

The average contains the factor 1/d. Omitting it would incorrectly
introduce an index factor. Omitting the principal term would incorrectly
treat the positive interval indicator like the odd parity function.

Expand a length-n time interval on Z/PZ in normalized Fourier
coefficients. Its coefficient at zero is n/P and its Fourier l1 norm
is at most 2+log P, by the geometric-sum bound and the harmonic-series
estimate. The zero-frequency principal contribution in (15) is thus
exactly n*U/phi(N). For every 0<=n<=P,

    |#{0<=j<n: c*4^j mod N in I}-n*U/phi(N)|
      <=2*2^omega(N)*sqrt(N)*(1+log N)*(2+log P)
      <=D(N),

    D(N)=4*N^(3/4)*(1+log N)*(2+log N).             (16)

This is a prefix estimate on a particular unit coset, not merely a
complete-period estimate or an average over cosets. It is valid for
noncyclic G as well: only K needs to be cyclic, which it is by definition.

## 6. Force a legal even-phase visit with three columns remaining

In the canonical critical-A reference,

    w_(2+2j)=-3*4^j modulo N.

The initial unit c=-3 is legitimate because gcd(N,3)=1. Use the even
phases from 2 through P-6 inclusive. Their number is

    n=P/2-3=L/4-3,

and the last selected phase satisfies `t+3<=P-3=J-1`. Thus the entire
three-column extinction window remains inside the interval where the
frozen pulse reduction is valid.

By (13) and (16), the number of visits to I is at least

    n/512-D(N).                                   (17)

Its positivity is exactly the general sufficient condition (2). Under
the simpler condition L>=N/16, use monotonicity of B again:

    n/512>=N/32768-3/512,
    D(N)/N<=4*129*130/2^32.

The remaining coefficient is strictly positive:

    1/32768-4*129*130/2^32
      =(131072-67080)/2^32
      =63992/2^32>0.

Multiplying this by N>=2^128 exceeds 3/512. Hence (17) is positive,
and the integer visit count is at least one.

At that even phase the reference meets (7), and every surviving path
meets (11). The robust raw three-column lemma empties their union by
t+3<=J-1. If the pulse died earlier, the conclusion already holds.
No root-visit parity or root-window occupancy hypothesis is used.

## 7. Consequences for the odd-root family and for inverse prefixes

The frozen 6661-family theorem gives

    L=2220*6661^(k-1), L/N=2220/6661>1/16,

with positivity, exactly two critical sites, and odd compulsory signed
root visits. For k=1 modulo four the valuation is two. Since
6661>2^12, every k>=13 gives N>2^156>2^128. Thus every member in (3)
satisfies the new theorem. This is an infinite odd-root extinction
result, including arbitrary earlier exceptional histories.

The existence of arbitrarily long locally legal odd-root windows,
even ones matching the formal memory, is compatible with this result.
Those windows were never proved reachable from the pulse seed. The
present proof forces a reference visit to a different interval and
uses the global seed-memory bound to eliminate every actual history.
It does not locate that fatal interval relative to any chosen local
root window.

For the prefix consequence, let B=i2-2 be the absolute boundary. The
frozen three-history reduction divides the relevant stationary-prefix
stack into its stationary, first-site length-two, and first-site
length-one sectors. The first resets by the previous two-row theorem;
the second is already empty before B; the new result empties the entire
incoming superset of the last. All three normalized rows therefore
equal the reference at B. The frozen 4096-triple length-one calculation
then gives `Pre^3(P_(0,1))=empty`, and the other selections were already
excluded from fourth avoiding chains. The absolute B and relative J
are not interchangeable indices.

## 8. Exact validation and remaining scope

The companion verifies the cutoff, memory margin, unit-density bound,
and positive interval-count margin using exact rational arithmetic.
Small cyclotomic-polynomial calculations check primitive even-character
Gauss identities, normalized subgroup-extension identities, and time
Fourier orthogonality with integer coefficients. They introduce no
floating-point tolerance. Exact finite interval counts check the
inclusion-exclusion normalization.

These controls check the implementation and constants. The unbounded
character estimates and extinction implication are the proofs above,
not extrapolations from sampled modular orbits. No enormous reference
word, raw pulse scan, or historical validation suite is rerun.

```sh
python3 -B scripts/validate_odd_pulse_long_orbit_extinction.py
```

The result is saved in
[`results/odd_pulse_long_orbit_extinction.json`](../results/odd_pulse_long_orbit_extinction.json),
with source hashes. Qualifying odd-root instances below the cutoff or
with insufficient orbit length remain outside this theorem. Together
with the separately proved large even-root theorem, this advances the
odd-base auxiliary problem but does not establish ordinary Lychrel
existence.
