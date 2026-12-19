# Independent review of the analytic formal-memory estimate

## Verdict and exact scope

Sections 1-8 of [the character-bound proof](odd-pulse-character-bound.md)
are mathematically sound as written. No blocking error was found in
the conductor reduction, character-extension normalization, Fourier
completion, or explicit cutoff. The argument proves

    |s_t^0|<=16*N^(3/4)*(1+log N)*(2+log N)+3

throughout the usable first critical half-arc of every qualifying
stationary-positive, two-critical, valuation-two instance. It then
proves pulse extinction for every such instance whose compulsory
signed-root visit is even and whose modulus satisfies N>=2^96.
The frozen history reduction yields the stated third normalized reset
and fourth avoiding-prefix exclusion on that same domain.

This is an analytic proof, not an extrapolation of the numerical
controls. It does not cover all smaller even-root moduli, prove
odd-root extinction by the same local barrier, establish arbitrary
auxiliary-map termination, or establish ordinary Lychrel existence.
The formal-memory estimate itself applies to both phase parities.

Section 9 uses the analytic estimate to construct exact-formal-memory
odd local windows. Its full geometric and raw-lifting review is
recorded separately in [the local-window review](odd-root-exact-memory-review.md).
The clearance identity used there was also checked independently
during this review. This document does not substitute a centered
annotation for reachability from the actual critical seed.

## 1. Qualifying arithmetic and the factor-count bound

The orbit preserves the gcd of each coordinate with N. The root
coordinate 5/2 and critical coordinate -3/4 therefore have the same
gcd, which must divide both 5 and 3. Hence gcd(N,15)=1.

At every prime-power factor p^a of N, the local order d of g=-2
divides 2P but not P, since g^P=-1 there. Because P=2 modulo four,
this forces v2(d)=2. In particular p=1 modulo four. The only possible
prime below 17 is 13; powers and repetitions of prime factors only
increase N^(1/4). Thus the deliberately loose estimate
2^omega(N)<=2*N^(1/4) is valid uniformly.

The order bound L<N/3 also holds without a lifting-coefficient
assumption. For N=p^a, N=5 modulo eight implies p=5 modulo eight
and a odd, so v2(phi(N))=2. The index phi(N)/L is odd. Since -1
belongs to <-2>, this subgroup is the group of signed powers of
two. Positivity excludes the unit 5, making the subgroup proper and
the odd index at least three. For at least two distinct prime
divisors, dividing the product of local orders by the shared factor
4 at each CRT join gives L<=phi(N)/4^(omega(N)-1)<N/4.

## 2. Primitive characters, including nonunit frequencies

For a primitive odd character psi modulo its odd conductor q, the
character is nonprincipal and has zero complete sum. Its Fourier
transform G(h) satisfies G(h)=conjugate(psi(h))*G(1) at unit h.

The nonunit argument is essential and is valid. If d=gcd(h,q)>1,
the additive term depends only on the residue modulo q/d. A primitive
character cannot be trivial on every unit congruent to one modulo
q/d: the reduction map of unit groups onto that divisor is surjective,
and triviality on its kernel would factor the character through a
proper divisor. A unit in the kernel with nontrivial character value
therefore forces G(h)=0 by multiplication. This also treats h=0.
Oddness excludes the degenerate conductor-one principal character.

Parseval gives sum_h |G(h)|^2=q*phi(q). The phi(q) remaining terms
have a common magnitude, giving |G(1)|=sqrt(q). Fourier inversion
therefore has coefficient magnitude 1/sqrt(q), not sqrt(q), at the
unit frequencies. Pairing h and q-h after the geometric-sum estimate
and sin(pi*h/q)>=2h/q gives

    |sum_(a=1)^M psi(a)|<=sqrt(q)*H_((q-1)/2)
                         <=sqrt(q)*(1+log q).

The reduction of M modulo q is justified by the zero full-period
sum, so this remains valid when the original interval exceeds q.

## 3. Imprimitive inclusion-exclusion and parity

The parity function f_N(x)=2*(x modulo two)-1 is evaluated on the
canonical residue. On unit residues it is odd under x -> N-x.
Consequently its complete product sum with an even character vanishes.
For an odd character chi, the complete character sum vanishes and
separating the even representatives gives exactly

    C_N(chi)=-2*chi(2)*sum_(a=1)^((N-1)/2) chi(a).

If chi is induced by primitive psi of conductor q, only primes
dividing N but not q require additional exclusions. For their
squarefree product R, ordinary inclusion-exclusion gives the written
sum over d|R with factor mu(d)*psi(d). Every such d is coprime to q.
Primes already in q need no further factor even when their exponents
in N exceed their conductor exponents: psi already vanishes on their
multiples. This verifies the reduction for arbitrary repeated factors.

Applying the primitive partial-sum estimate to each term proves

    |C_N(chi)|<=2*2^omega(N)*sqrt(N)*(1+log N).

This bound is uniform in the character and its conductor. There is
no hidden assumption that N is prime or squarefree.

## 4. Character extension and the missing-factor risk

A character on K=<4> extends to the full finite abelian unit group
G. The proof's generator-adjoining construction is consistent: if a
is the least positive exponent with v^a in the current subgroup,
choosing an a-th root of the assigned value at v^a defines the
extension on all products h*v^j independently of representation.

There are d=|G|/|K| characters trivial on K. The indicator of cK
has the exact normalization

    1_(cK)(x)=d^(-1)*sum_psi psi(x)*psi(c)^(-1).

Substituting x=c*h gives the proof's formula for A(chi,c), including
both the factor chi_tilde(c)^(-1) and the factors psi(c)^(-1).
All are unit-modulus factors. The d complete sums are averaged with
1/d; there is no residual subgroup-index loss. Conversely no factor
1/d is gained beyond that averaging. Cyclicity of G is unnecessary.

## 5. Finite Fourier completion and the cocycle coefficient

Since ord(g)=L and g^2=4, the order of 4 is P=L/2. Thus the cyclic
index group for the multiplicative progression has exactly P elements.
The normalized interval Fourier coefficients have zero coefficient
at most one and nonzero magnitudes at most
1/(P*|sin(pi*l/P)|).

For even P=2r, the paired frequencies contribute at most H_(r-1),
and the unpaired midpoint contributes at most 1/(2r). With the zero
coefficient this is at most 1+H_r<=2+log P. The odd-P pairing gives
the same bound. This explicitly checks that the midpoint frequency
does not invalidate the stated constant. Fourier inversion then
multiplies the complete twisted-sum bound by at most 2+log P.

For canonical x_j=3*4^j modulo N, the identity
x_(j+1)=4x_j-a_j*N implies a_j=x_(j+1) modulo two. The digit parity
sum is therefore a consecutive multiplicative-orbit sum of f_N,
with only a harmless initial shift and overall sign. The critical
reference starts at N-3 and uses digitwise complements. Its even
formal memory is four times this sum plus 2d-1, whose magnitude is
one. One further memory update adds at most two, giving the constant
three for odd phases.

The complete constants are consequently 2 for the parity sum,
4 for the memory recurrence, and at most 2*N^(1/4) for the number
of conductor-exclusion terms. Their product is 16*N^(3/4), as in
the main estimate. All multiplicative coset coordinates are units
because gcd(N,3)=1.

## 6. Cutoff and extinction margin

The logarithmic derivative of
x^(-1/4)*(1+log x)*(2+log x) is negative for log x>=8: at eight
the positive terms are 1/9+1/10<1/4, and thereafter they decrease.
At x=2^96, log x>48. Using log 2<1 gives the strict rational bound

    16*97*98/2^24<1/72,
    72*152096=10950912<16777216.

This proves |s_t^0|<N/72+3 for every qualifying N>=2^96, not only
at sampled moduli. With t<=P-4 and L<N/3, the complete pathwise
correction is strictly less than 2N/9-8. Hence

    |s_t|<17N/72-5,
    (m-4)-(17N/72-5)=N/72-5/4>0.

The even-root two-column barrier then contradicts continuation
through the root column. Both columns are inside the valid tail,
and extinction occurs by t+1<=J-1. The existing reset and local
triple-exclusion theorems apply without any new seed-equality or
terminal-carry assumption.

For the separately reviewed odd-window consequence, the scalar shift
bound is |S_0^0+1|/2<N/144+2. The clearance difference is exactly
(8N-144W-1017)/144, confirming the constants used by that argument.

## 7. Implementation and evidence boundary

The validator correctly separates rational coefficient checks from
bounded floating-point checks. The latter check 46 primitive odd
characters, four imprimitive cases, 84 twisted subgroup sums and 43
interval lengths. For prime powers, omitting character indices divisible
by the prime is the correct primitive-character condition in the
listed controls. The subgroup example has order 42 and exactly eight
extensions per restricted character, agreeing with its unit-group
index. The normalization being tested is the one in Section 4 above.

The report's numerical tolerances guard finite implementation identities;
they are not used to prove the unbounded inequalities. The independent
review checked the written analytic proof and exact rational constants,
and checked the report's current source bindings. No old suite, raw
tail replay, broad modulus scan, or redundant rerun of the producer
was performed. A review-status boolean in the report records this
external review; it is not a programmatic proof of the theorem.

The final reviewed source snapshot is:

| File | SHA-256 |
| --- | --- |
| `docs/odd-pulse-character-bound.md` | `a616cfca59772f58a2d5581cbceb61db031e3ee0db7f1cee6862e0e260c31f8b` |
| `scripts/validate_odd_pulse_character_bound.py` | `480e9ce8739154b06a33a21b3e4a530b92506ddd182338a458d10e6ec62cfbe3` |
| `results/odd_pulse_character_bound.json` | `64adee339d051898c42948621794bf35d05be9b5ce70fdad5cac6eee263b1e67` |

The earlier arithmetic-extension review is preserved separately in
[its durable review record](odd-even-root-arithmetic-extension-review.md).
Only new review documents were written; the reviewed proof, validator,
report, and inherited checkpoint files were not edited by this reviewer.
