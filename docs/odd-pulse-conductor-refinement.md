# Conductor absorption and lower uniform pulse-extinction cutoffs

## Results and scope

In the qualifying stationary-positive, two-critical, valuation-two setting,
put b=2m+1, N=4m+9, L=ord_N(-2), P=L/2, and J=P-2. The formal
memory starts at s_2^0=1. This note proves the stronger uniform estimate

    |s_t^0|<=8*sqrt(N)*(1+ln N)*(2+ln N)+3.          (1)

The exponent three quarters in the preceding
[character theorem](odd-pulse-character-bound.md) is unnecessary: keeping
the conductor while counting imprimitive exclusion terms removes that
loss. Every character of every qualifying composite modulus is covered.

A second refinement uses the exact two-adic valuation of local orders to
bound exceptional-gap congruences more sharply. Together they lower the
uniform extinction thresholds to:

* every qualifying even-root instance with N>=2^28;
* every qualifying instance of either root parity with N>=2^52 and
  L>=N/16.

For the second statement the more general sufficient condition is

    L>2056*sqrt(N)*(1+ln N)*(2+ln N)+12.             (2)

Each conclusion empties the complete incoming-superset first-site pulse
by J-1, including all earlier boundary histories. It therefore gives the
third normalized reset and exclusion of fourth avoiding chains in the
same necessary L-pair inverse-prefix relation as the frozen theorem.
Smaller even-root moduli and insufficiently long odd-root orbits remain
outside these uniform statements. Earlier local root windows are not
proved unreachable merely because survival through J is excluded.

These are auxiliary-prefix results, not ordinary Lychrel existence or
unrestricted auxiliary termination. The previous checkpoint remains
unchanged. This note records the improved argument and its constants
rather than retrospectively rewriting the weaker proof.

## 1. Absorb imprimitive exclusions into the conductor

All prime divisors of a qualifying N are at least 13, and gcd(N,15)=1.
Let a nonprincipal character chi modulo N be induced by a primitive
character psi of conductor q>1 dividing N. Let R be the product of
primes dividing N but absent from q, and let r=omega(R).

The frozen primitive Gauss/Fourier proof gives, for every M>=0,

    |sum_(a=1)^M psi(a)|<=sqrt(q)*(1+ln q).

It applies to even nonprincipal characters as well as odd ones. The
exact imprimitive inclusion-exclusion formula is

    sum_(a=1)^M chi(a)
      =sum_(d|R) mu(d)*psi(d)*sum_(v=1)^floor(M/d) psi(v).

There are 2^r terms. Crucially, the missing primes that produce those
terms also divide N/q. Since each missing prime is at least 13>4,

    4^r*q <= q*product_(p|R) p <= N,
    2^r*sqrt(q) <= sqrt(N).                         (3)

The inequality holds even when q contains lower exponents of primes
already present: that only increases N/q without adding exclusions.
Thus every nonprincipal character modulo N satisfies

    |sum_(a=1)^M chi(a)|<=sqrt(N)*(1+ln N).         (4)

No estimate of omega(N) is required in (4). Replacing sqrt(q) by
sqrt(N) before counting terms, as in the preceding proof, unnecessarily
lost this compensation. The primitive principal conductor q=1 is not
part of this argument: a nonprincipal chi cannot be induced by it.

For the parity function f_N(x)=2*(canonical x modulo two)-1, even
characters have complete sum zero. Odd characters give

    sum_(x mod N) f_N(x)chi(x)
       =-2chi(2)*sum_(a=1)^((N-1)/2) chi(a).

Consequently every complete parity-character sum has magnitude at most
`2*sqrt(N)*(1+ln N)`. The principal character is even and contributes
zero here. The normalized subgroup-extension average preserves this
bound; the time-interval Fourier l1 norm contributes at most 2+ln P.
The exact memory cocycle multiplies the parity sum by four and adds a
constant of magnitude at most three. Since P<=N, this proves (1).

For an arbitrary integer interval I, taking the difference of two
prefixes in (4) gives

    |sum_(x in I) chi(x)|<=2*sqrt(N)*(1+ln N)        (5)

for every nonprincipal chi. Retaining the principal character separately
in the subgroup and time averages therefore gives the improved discrepancy

    |#{0<=j<n: c*4^j modN in I}-n*U/phi(N)|
      <=D(N)=2*sqrt(N)*(1+ln N)*(2+ln N),           (6)

where U counts the unit residues of I, c is a unit, and 0<=n<=P.
The normalization and principal term are those proved in the
[long-orbit note](odd-pulse-long-orbit-extinction.md). Only their bound
on the nonprincipal complete sums has changed.

## 2. Exact local-order restrictions on exceptional gaps

The qualifying identity (-2)^P=-1, P=2 modulo four, forces the order
of -2 modulo every p^e dividing N to have two-adic valuation two.
The order of 2 has the same valuation and is in fact equal to that order.
To see this, let d=ord_(p^e)(-2), with v2(d)=2, and let r be the
order of 2. We have r|d. An odd r would give (-2)^(2r)=1, forcing
d|2r, a contradiction. For even r, (-2)^r=1, so d|r and r=d.

Write that local order as 4u with u odd. For every positive k,

    gcd(2^k-1,N)=1, if 4 does not divide k.         (7)

If k=4*2^a*h with h odd, a>=0, then

    gcd(2^k-1,N)=gcd(2^(2h)+1,N).                  (8)

Indeed p^e divides 2^k-1 exactly when u|h. In that case
2^(2u)=-1 modulo p^e, the unique element of order two, and h/u is
odd, so 2^(2h)=-1. Conversely 2^(2h)=-1 implies that the local
order divides 4h but not 2h, and hence u|h. This equivalence holds
for every e up to the exponent in N, proving equality of the complete
gcds, including repeated prime factors.

Since h is odd, 5 divides 2^(2h)+1. But 5 does not divide N, so

    gcd(2^k-1,N) <= B_k,
    B_k=1                                  if 4 does not divide k,
    B_k=(2^(2h)+1)/5                        if k=4*2^a*h, h odd. (9)

The expression is an integer. It is conservative when the numerator
contains several factors of five, all of which could be removed.
No factorization of that numerator is needed.

The hypotheses matter. N=17, k=8 violates (8) because its order of two
has valuation three. N=5, k=4 violates (9) because removing the factor
five is then illegal. Neither is a qualifying modulus. These examples
prevent extending the lemma to arbitrary odd bases without its premises.

Define the base-independent finite upper sum

    U_K=sum_(k=2)^K (28k+21)*B_k.

The frozen [exceptional-gap theorem](odd-pulse-boundary-contact-constraints.md)
now gives, on n=t-2 columns of the critical half-arc,

    |Z_t|<=1+U_K+floor(n/(K+1)),                    (10)

for every K>=1. Ordinary boundary contacts inside the gaps are still
allowed. The two finite sums used below are exactly

    U_23=130970, U_43=56976822.                    (11)

For example the baseline sum with B_k=1 is 14K^2+35K-49. Up to
k=23 the only increases are at k=12, where B_k=13, and k=20,
where B_k=205. Thus U_23=8162+357*12+581*204=130970.
The companion records every term of both sums.

## 3. Logarithmic constants with rational certificates

Put A(x)=x^(-1/2)*(1+ln x)*(2+ln x). Its logarithmic derivative is

    -1/2+1/(1+ln x)+1/(2+ln x),

negative whenever ln x>=8. The old elementary lower bound ln2>1/2
puts both cutoffs below in this monotone region. For the upper bound,

    exp(7/10)>sum_(j=0)^4 (7/10)^j/j!>2,

so ln2<7/10<3/4. The finite rational comparison is checked exactly.
No floating-point evaluation of a logarithm is used to certify a cutoff.

At N0=2^28, ln N0<98/5, giving

    8A(N0)<8*(103/5)*(108/5)/2^14=2781/12800.     (12)

At N1=2^52 it is convenient to use the weaker ln2<3/4, giving

    8A(N1)<8*40*41/2^26<1/4096.                  (13)

Monotonicity extends each coefficient bound to every larger N.

## 4. Even-root extinction from N>=2^28

Let t be the compulsory even signed-root phase. The frozen arithmetic
has 7<=t<=P-4, and L<N/3. Thus n=t-2<P<N/6.
Using K=23 in (10), together with (1) and (12), every actual history has

    |s_t|=|s_t^0+4Z_t|
      <(2781/12800+1/36)*N+7+4U_23.              (14)

The first equality in (14) identifies the actual integer being bounded;
the inequality uses the triangle inequality, not an assumed sign of Z.
The correction coefficient is 4n/24<N/36. The seven constant units
are three from the formal memory and four from the first possible event.

Every survivor of the preceding and root columns requires
`|s_t|>=m-4=(N-25)/4`. Its difference from the right side of (14) is

    (571/115200)*N-(7+4U_23+25/4).                (15)

The coefficient exceeds 1/256 and the constant is
`2095573/4<2^20`. Therefore at N>=2^28 the difference is strictly
positive. This contradiction proves extinction by t+1<=P-3=J-1,
without restricting earlier exceptional histories.

The frozen history reduction and local triple exclusion give the third
normalized reset and fourth avoiding-chain exclusion, with exactly the
same necessary-prefix scope as the preceding even-root theorem.

## 5. The robust interval has greater unit density

The long-orbit proof uses the even-phase class-A interval

    I=[2m+6+ceil(21m/32), 2m+6+floor(43m/64)].

Its integer size ell is at least (N-265)/256. Inclusion-exclusion gives
`|U-ell*phi(N)/N|<=2^omega(N)`. For p>=13 and every e>=1,

    phi(p^e)>=2*p^(e/2),

because (p-1)^2>4p already for p>=7 and higher powers only improve
the ratio. Multiplying over distinct primes yields

    phi(N)>=2^omega(N)*sqrt(N).

Consequently

    U/phi(N)>=1/256-265/(256N)-1/sqrt(N)>1/257,    (16)

for N>=2^52. The final strict comparison holds exactly at 2^52,
and both error terms decrease thereafter. This improvement retains the
prime-factor contribution instead of separately weakening its numerator
and denominator. It is not an assumed equidistribution of the subgroup.

## 6. Either root parity from N>=2^52 and L>=N/16

Throughout the usable half-arc, (13) gives `|s_t^0|<N/4096+3`.
Use K=43 in (10) and n<P<N/6. Then every actual history satisfies

    |s_t|<N/4096+7+4U_43+N/66<m/16.               (17)

For the last inequality the exact coefficient difference is

    1/64-1/4096-1/66=31/135168>0.

Multiplying it by 2^52 already exceeds the constant
`7+4U_43+9/64=14586066889/64`; the coefficient is positive, so it
continues to do so. The comparison retains every possible earlier switch.

Now sample the even reference phases 2,4,...,P-6. Their number is
`n=L/4-3`; their coordinates are `-3*4^j modulo N`. By (6) and
(16), the count in I is greater than or equal to

    n/257-D(N).                                   (18)

Positivity of (18) is the general sufficient condition (2). Under
L>=N/16, at N>=2^52 the monotonic bound from Section 3 gives

    n/257-D(N)
      >=[1/(64*257)-3280/2^26]*N-3/257
       =(12851/1077936128)*N-3/257>0.             (19)

Thus at least one sampled even reference lies in I. There, (17) allows
the frozen raw three-column extinction lemma to kill every history.
The last sampled phase is P-6, so extinction is by P-3=J-1.
The compulsory signed root may have either parity.

The reset and avoiding-chain deductions follow as before. The theorem
does not order this forced interval relative to any particular local
root window, and hence does not imply that an earlier window itself
is unreachable.

## 7. Consequences and limits of the improvement

The odd-root family N=6661^k has L/N=2220/6661>1/16. Every qualifying
exponent k=1 modulo four with k>=5 has N>2^60>2^52, so the new theorem
covers all such exponents, including five and nine. The separately
archived exact seed-superset extinction at k=1 can close that remaining
member; its evidence and composition are audited separately in the
refined-family package. No new raw replay is implied by (1)-(19).

The improvement from N^(3/4) to sqrt(N) also changes the general
orbit-length threshold, not only the sufficient cutoff. Nevertheless
it still does not force a robust-interval visit for arbitrarily short
qualifying orbits. The remaining finite even-root range N<2^28 is not
claimed exhaustively checked. The local-window obstruction still rules
out replacing a global reachability argument by exact formal memory
alone. An ordinary Lychrel existence claim remains outside this result.

The companion checks the conductor absorption inequality on explicit
factorizations, local-order certificates and the exact gcd identity,
both finite gap sums, the rational logarithm bound, and every cutoff
comparison. These are controls of the analytic proof, not its premise.
The constant calculations and gap identities use integer or rational
arithmetic only.

```sh
python3 -B scripts/validate_odd_pulse_conductor_refinement.py
```

The report records its source bindings and evidence scope. The final
integration checkpoint will separately record independent proof review.
