# A character bound for formal pulse memory

**English** · [简体中文](odd-pulse-character-bound.zh-CN.md) · [Topic index](topics.md)

## Result and scope

Assume the stationary-positive, two-critical, valuation-two pulse setting:
b=2m+1, m>=27, m=3 modulo four, N=4m+9, g=-2, and
L=ord_N(g). Put P=L/2. The critical and root coordinates belong to the
same unit orbit, g^P=-1, and P=2 modulo four. Let s_t^0 denote the
formal memory started at s_2^0=1 with every exceptional switch set to zero.

For every phase in the usable first critical half-arc,

    |s_t^0| <= 16*N^(3/4)*(1+log N)*(2+log N)+3.      (1)

All logarithms in this note are natural. In particular, for N>=2^96,

    |s_t^0| < N/72+3.                               (2)

Combining (2), the frozen all-history correction bound, and the
two-column even-root obstruction proves pulse extinction for **every
qualifying even-root instance with N>=2^96**. This is not restricted
to a selected factorization family. It does not settle the odd-root
instances or every smaller even-root modulus. The cutoff is a sufficient
explicit constant, not an optimized threshold.

The argument below supplies the finite-group and character-sum details.
The unbounded estimate is proved analytically; no finite orbit search is
used to infer it. The [earlier speculative route](odd-pulse-unfinished-arithmetic-routes.md)
is retained as historical reasoning. Its previously unresolved
normalization, conductor, and constant issues are addressed here.

## 1. Arithmetic size bounds in the qualifying class

First gcd(N,15)=1. The root coordinate 5/2 and critical coordinate -3/4
have equal gcd with N along a multiplicative unit orbit. Their possible
gcds divide 5 and 3, respectively, and hence must both be one.

Every prime divisor p of N is one modulo four. Indeed g^P=-1 modulo p
and P=2 modulo four. If d=ord_p(g), then d divides 2P but not P.
Consequently v2(d)=2, so four divides p-1. The same argument works
modulo p^a for every exact prime-power factor of N and gives

    v2(ord_(p^a)(g))=2.                             (3)

Write r=omega(N), the number of distinct prime divisors. The primes
are all at least 13: 2 and 3 are absent, primes 3 modulo four are
excluded, and 5 is absent. Apart from a possible factor 13, all distinct
prime divisors are at least 17. Since 2<=p^(1/4) for p>=17,

    2^omega(N) <= 2*N^(1/4).                        (4)

Repeated prime factors only increase the right-hand side. This deliberately
loose elementary bound avoids any asymptotic divisor estimate.

There is also a uniform order bound

    L<N/3.                                         (5)

If N=p^a has only one prime divisor, N=5 modulo eight forces p=5
modulo eight and a odd. Thus v2(phi(N))=2. By (3), the index of
$H=\langle g\rangle$ in the unit group is odd. Positivity and -1 in H imply 5 is
absent from H: H equals the group of signed powers of two, because
g=-2 and -1 both belong to it. Therefore H is a proper subgroup,
its odd index is at least three, and L<=phi(N)/3<N/3.

If N has r>=2 distinct prime divisors, CRT gives L as the least common
multiple of their local orders. Each local order has 2-adic valuation
two by (3), so

    L <= product_(p^a || N) ord_(p^a)(g) / 4^(r-1)
      <= phi(N)/4^(r-1) < N/4.

This implies (5). No assertion that every modulus satisfying these
necessary arithmetic inequalities is a qualifying base is made.

## 2. An elementary primitive character estimate

Extend every Dirichlet character by zero on nonunits. Let psi be a
primitive odd character of odd conductor q. It is nonprincipal, so its
sum over a full period is zero. For every integer M>=0,

    |sum_(a=1)^M psi(a)| <= sqrt(q)*(1+log q).        (6)

Here is a proof with the constants used below. Let e_q(x)=exp(2*pi*i*x/q)
and G(h)=sum_(a mod q) psi(a)*e_q(ha). For a unit h, substitution gives
G(h)=conjugate(psi(h))*G(1). For a nonunit h, put d=gcd(h,q)>1.
The additive character depends only on a modulo q/d. Primitivity ensures
some unit v=1 modulo q/d has psi(v)!=1; otherwise psi would factor
through the unit group modulo q/d. Multiplication by v preserves the
additive term and changes the multiplicative term by psi(v), forcing
G(h)=0. Reduction of unit groups onto a divisor modulus is surjective;
this follows prime by prime and then by CRT, so the factorization test
just used is valid.

Finite Fourier orthogonality now gives

    sum_(h mod q) |G(h)|^2 = q*sum_(a mod q)|psi(a)|^2
                           =q*phi(q).

There are phi(q) nonzero Fourier terms, all with magnitude |G(1)|,
so |G(1)|=sqrt(q). Fourier inversion expresses each psi(a) using
coefficients of magnitude 1/sqrt(q) at the unit frequencies and zero
elsewhere.

Reduce M modulo q, using the zero full-period sum. The geometric sum
at a nonzero frequency h has magnitude at most 1/|sin(pi*h/q)|.
For 1<=h<q/2, concavity of sine gives sin(pi*h/q)>=2h/q.
Pair h with q-h to obtain

    |sum_(a=1)^M psi(a)|
      <= (1/sqrt(q))*sum_(h=1)^(q-1) 1/|sin(pi*h/q)|
      <= sqrt(q)*sum_(h=1)^((q-1)/2) 1/h
      <= sqrt(q)*(1+log q).

This proves (6), including intervals longer than one period. In fact the
last logarithm can be reduced, but the displayed constant is sufficient.

## 3. Imprimitive characters and the parity function

For a canonical residue x in {0,...,N-1}, let

    f_N(x)=2*(x modulo two)-1.

On unit residues, f_N(N-x)=-f_N(x). Thus the complete sum

    C_N(chi)=sum_(x mod N) f_N(x)*chi(x)

vanishes when chi(-1)=1. For an odd character, chi is nonprincipal,
and the complete character sum is zero. Separating even residues gives

    C_N(chi)=-2*chi(2)*sum_(a=1)^((N-1)/2) chi(a).   (7)

Let psi be the primitive character inducing chi, of conductor q dividing
N. It is odd as well. Let R be the product of the distinct primes
dividing N but not q. Inclusion-exclusion gives the exact identity

    sum_(a=1)^M chi(a)
      =sum_(d | R) mu(d)*psi(d)*sum_(v=1)^floor(M/d) psi(v).

Primes dividing q need no exclusion because psi is already zero on their
multiples. Each d is coprime to q, so the multiplicative factor psi(d)
is legitimate. By (6), each inner partial sum has magnitude at most
sqrt(q)*(1+log q), regardless of its length. There are at most
2^omega(N) divisors of R. Equations (6)-(7) therefore prove, for every
character chi modulo N,

    |C_N(chi)| <= 2*2^omega(N)*sqrt(N)*(1+log N).     (8)

Even characters contribute zero, and the estimate covers every remaining
character, including imprimitive ones. No primitive-modulus assumption
on N has been introduced.

## 4. Complete twisted sums over the powers of four

Let K=<4> in G=(Z/NZ)^*, with |K|=P and index d=|G|/P. Fix a character
chi of K and a unit c modulo N. We need to bound

    A(chi,c)=sum_(h in K) f_N(c*h)*chi(h).           (9)

Every character of a subgroup of a finite abelian group extends to the
whole group. One elementary construction adjoins a generator v, lets a
be the least positive exponent with v^a in the current subgroup, chooses
an a-th complex root of the already defined value at v^a, and extends by
multiplicativity. Iterating this construction reaches G. Choose one
extension chi_tilde.

There are d characters psi of G trivial on K, and their orthogonality
gives

    1_K(x)=d^(-1)*sum_(psi trivial on K) psi(x).

Substitute x=c*h in (9). The resulting sum is

    A(chi,c)=chi_tilde(c)^(-1)*d^(-1)
      *sum_(psi trivial on K) psi(c)^(-1)*C_N(chi_tilde*psi).

Every coefficient outside C_N has modulus one, except the common 1/d.
The d terms are therefore averaged, not summed without normalization.
Using (8) proves

    |A(chi,c)| <= 2*2^omega(N)*sqrt(N)*(1+log N).     (10)

One can also see the parity cancellation directly on K because -1
belongs to K. The extension argument proves (10) without requiring K
to have small index or G to be cyclic.

## 5. Prefix Fourier norm and formal memory

For 0<=n<=P, expand the indicator I_n of {0,...,n-1} on Z/PZ in
normalized Fourier coefficients

    I_hat(l)=P^(-1)*sum_(j=0)^(n-1) exp(-2*pi*i*l*j/P).

The zero coefficient has magnitude at most one. For a nonzero frequency,

    |I_hat(l)| <= 1/(P*|sin(pi*l/P)|).

Pair frequencies l and P-l and apply the same sine bound. The unpaired
frequency P/2, when P is even, also satisfies the resulting harmonic
upper bound. Hence

    sum_(l=0)^(P-1)|I_hat(l)| <= 2+log P.            (11)

Multiplication by 4 identifies Z/PZ with K. Combining (10)-(11) bounds
every prefix, and in fact every consecutive interval of length at most P:

    |sum_(j=0)^(n-1) f_N(c*4^j)|
      <=2*2^omega(N)*sqrt(N)*(1+log N)*(2+log P).     (12)

The shift of the initial unit c only changes phase factors of modulus one.
This is an incomplete-orbit estimate, not just full-period cancellation.

To apply it to the pulse, write x_j for the canonical representative
of 3*4^j modulo N and a_j=floor(4*x_j/N). The identity
x_(j+1)=4*x_j-a_j*N and oddness of N imply

    a_j modulo two = x_(j+1) modulo two.

Thus the signed parity count of the first n base-four digits of 3/N
is an interval sum of f_N on the coset 3K, up to an overall sign.
The critical-reference coordinate N-3 gives the digitwise complements.
By the [exact cocycle formulas](odd-pulse-critical-root-cocycle.md),
even-phase formal memory is four times such a sum plus a term of
absolute value one; one further column changes this constant bound
to three. Therefore, throughout the relevant half-arc,

    |s_t^0|
      <=8*2^omega(N)*sqrt(N)*(1+log N)*(2+log P)+3.

The number of base-four steps used here is at most P. Finally use (4)
and P<=N to obtain (1). All coordinates in (12) are units because
gcd(N,3)=1. There is no unproved distribution assumption about digits.

## 6. An explicit large-modulus cutoff

Put B(x)=x^(-1/4)*(1+log x)*(2+log x). Its logarithmic derivative with
respect to log x is

    -1/4 + 1/(1+log x) + 1/(2+log x).

This is negative for log x>=8. For x>=2^96, log x>=48 since log 2>1/2.
Consequently B(x)<=B(2^96). The elementary inequality log 2<1 gives

    16*B(2^96) < 16*97*98/2^24 =152096/16777216 <1/72.

The last comparison is the exact integer inequality
72*152096=10950912<16777216. Substitution into (1) proves (2).
This calculation is intentionally conservative, with ample strict margin.

## 7. Extinction for all sufficiently large qualifying even-root instances

Let t be the compulsory signed-root visit in the first critical half-arc,
and assume t is even. The frozen phase bound is 7<=t<=P-4. Every actual
raw history from the pulse seed satisfies

    s_t=s_t^0+4Z_t, |Z_t|<=floor((t-2)/3).

Using (5),

    4*floor((t-2)/3) <=4*(P-6)/3
                     =2L/3-8 <2N/9-8.

If N>=2^96, equation (2) now implies

    |s_t| < N/72+3+2N/9-8 =17N/72-5.

The [centered even-root barrier](odd-pulse-centered-root-criterion.md)
requires every actual survivor through the preceding and root columns
to have |s_t|>=m-4=(N-25)/4. Their difference is

    (m-4)-(17N/72-5)=N/72-5/4>0,

since N>90. The contradictory bounds prove emptiness by
t+1<=P-3=J-1, including all earlier ordinary and exceptional histories.

The same frozen history reduction and 4096-triple local exclusion used
in the [family theorem](odd-pulse-family-extinction.md) then give the
third normalized reset at absolute i2-2 and exclusion of fourth avoiding
chains in the complete necessary L-pair inverse-prefix relation.
They do not supply an unrestricted all-width entry bound or an ordinary
Lychrel seed.

The large-modulus argument actually has enough numerical margin for the
older m-6 barrier as well. The stronger m-4 version makes its relation
to the existing centered criterion explicit.

## 8. What remains unresolved

The set N<2^96 is finite but far too large to describe as exhaustively
checked by the existing controls. Particular arithmetic families and
the archived even examples already have separate certificates; those
do not fill this entire finite gap. Optimizing constants, using actual
conductors or subgroup indices, or adding more structural arguments may
reduce it. No census is asserted here.

Odd-phase signed roots have different local alphabets. Small formal memory
does not invoke the even-root lower bound at those visits, so (1)-(2)
alone give no corresponding odd-phase extinction theorem. The odd local
constructions make this limitation substantive. The global odd-base
problem and ordinary Lychrel existence remain open.

The estimate itself applies to formal memory in both phase parities;
only the preceding local extinction deduction is restricted to even visits.

## 9. Odd local windows can match the exact formal memory

The same estimate strengthens the odd local obstruction. For every
radius W>=2, infinitely many qualifying N=6661^k admit a complete
interior raw window around their compulsory odd signed root with

    s_(t+j)=s_(t+j)^0, Z_(t+j)=0, -W<=j<=W.          (13)

These are local paths; no path from the critical seed to their left
endpoint is asserted. In particular (13) is stronger than merely fitting
inside a centered correction interval, and is compatible with every
upper bound on the number or magnitude of exceptional switches.

To prove it, use the positive-root local path of the
[root-window construction](odd-pulse-root-window.md), with root memory
-1, and orient the true signed root by its sign epsilon. Let
S_0^0=epsilon*s_t^0 and set delta=S_0^0+1. The odd-root phase formula
gives S_0^0=3 modulo four, so delta is divisible by four. Translate
the frozen local memory by (-1)^j*delta and its normalized value by
(-1)^j*delta/2. The neighboring scalar sums and switch-free memory
updates are unchanged, exactly as in the
[centered-compatibility construction](odd-root-centered-compatibility.md).
The root memory now equals S_0^0, and hence every local memory equals
the oriented true formal memory by forward and backward recurrence.

Take k in the dyadic exponent class for which
N=21 modulo 2^(W+2), and sufficiently large that

    m>=20*2^W+64W+256,
    N>=2^96,
    8N>=144W+1017,
    N>10*2^(2W+3)+3.                                (14)

Each condition holds eventually in that infinite class. The last
places the whole window strictly inside the usable critical half-arc.
By (2), the scalar translation has size

    E=|delta|/2 < N/144+2.

The exact available clearance calculation is

    m/4-W-9/2 - (N/144+2)
      =N/18-W-113/16
      =(8N-144W-1017)/144 >=0.

Thus the geometric margins proved in the centered-compatibility note
keep every translated value in [1,2m-1]. The interior-fiber lemma
supplies a complete raw lift. It has no exceptional switches inside
the window, and the equality (13) holds throughout it. Undo orientation
to get the asserted path on the actual signed-root reference.

The memory also satisfies |s_(t+j)|<=2(t+j)-3, because it is exactly
the formal memory there. Stronger exceptional-switch counting bounds
cannot by themselves reject a zero-correction local witness. Actual
pre-window reachability is a separate constraint, and remains the
unresolved part of any attempt to turn (13) into a pulse survivor.

## 10. Verification and evidence boundary

The companion checks the exact rational cutoff and the last clearance
identity. Bounded complex-arithmetic controls check the primitive Gauss
identities, imprimitive inclusion-exclusion, and the normalized subgroup
character expansion. Those numerical controls are explicitly separated
from the all-parameter proof above. They do not certify inequalities by
rounding or establish the infinite statement by sampling.

    python3 -B scripts/validate_odd_pulse_character_bound.py

The source-bound report records the finite control sizes and mathematical
scope. The [analytic review](odd-pulse-character-bound-review.md) verifies
Sections 1-8, and the [local-window review](odd-root-exact-memory-review.md)
verifies Section 9 and its geometric prerequisites. Both found no blocking
mathematical error. Their final source bindings and the integration
checkpoint distinguish independent proof review from numerical controls.
