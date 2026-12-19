# Eventual extinction on fixed prime support and on high prime powers

## Results and scope

The [reviewed antipodal theorem](odd-pulse-antipodal-cutoff.md) excludes
the complete incoming first-site pulse, with either root parity and every
earlier boundary history, when

    N>=2^44,
    L>(200/3)sqrt(N)(1+ln N)+50/3.                 (1)

Here and throughout, references are in the qualifying stationary-positive,
two-critical, valuation-two class, with b=(N-7)/2, L=ord_N(-2), and
J=L/2-2. The conclusion is extinction by J-1 and the inherited third
normalized reset and fourth avoiding-chain exclusion in the necessary
L-pair inverse-prefix relation. Ordinary Lychrel existence, unrestricted
auxiliary termination, and earlier-window unreachability are not claimed.

This note derives three structural consequences of (1):

1. For every fixed finite set of odd primes S, only finitely many qualifying
   moduli supported on S can remain outside the proved extinction range.
   An explicit cutoff is given below. No non-Wieferich assumption is needed.
2. Every qualifying N>=2^44 whose prime exponents satisfy e_p>=5w_p
   is extinct, where w_p=v_p(2^(p-1)-1).
3. Every qualifying N>=2^72 whose prime exponents satisfy e_p>=3w_p
   is extinct. In particular, when all prime factors are non-Wieferich,
   all sufficiently large qualifying cubeful moduli are covered.

These are unbounded sufficient theorems, not finite scans. They do not
assert that all powers of a qualifying modulus remain qualifying. The
statements apply to those powers or products that satisfy the original
reference hypotheses. The fixed-support result also permits independently
varying exponents and inactive primes in S.

## 1. Exact order growth without a nonzero first lift assumption

For an odd prime p put

    d_p=ord_p(-2),
    w_p=v_p((-2)^d_p-1)=v_p(2^(p-1)-1).           (2)

The valuation is a finite positive integer. The two expressions agree:
d_p divides p-1, p does not divide (p-1)/d_p, and the odd-prime lifting
identity applied to a=(-2)^d_p gives

    v_p(a^q-1)=v_p(a-1)+v_p(q).                   (3)

For completeness, if p does not divide q, the first nonconstant binomial
term in (1+p^w u)^q is q p^w u and all later terms have valuation at
least w+1. Raising to p instead increases valuation by exactly one,
because p is odd. Factoring q as a unit times a power of p proves (3),
including negative integer a with a=1 modulo p.

Any exponent giving one modulo p^e is a multiple d_p q. By (3), it
does so exactly when w_p+v_p(q)>=e. Therefore

    ord_(p^e)(-2)=d_p p^max(e-w_p,0).             (4)

The usual nonzero first lifting coefficient is only the special case
w_p=1. If w_p>1, the initial levels have unchanged order; the growth
starts afterwards. Neither (2) nor (4) requires excluding such primes.

## 2. A lower bound using the truncated lifting weight

Factor an odd modulus as N=product_p p^e_p. Define

    W(N)=product_(p|N) p^min(e_p,w_p).             (5)

By CRT, L is the least common multiple of the orders in (4). Each
p^max(e_p-w_p,0) divides its own local order, hence divides L. These
factors involve distinct primes and are pairwise coprime. Their product
therefore divides L, giving the integer divisibility and bound

    N/W(N) divides L,
    L>=N/W(N).                                   (6)

Cross-divisibility between a prime p and another prime's d_q cannot
invalidate this argument: it only adds possible factors to the lcm.
It would be incorrect to multiply all d_p without accounting for their
common factors. No such multiplication is used in (6).

For a fixed finite prime set S define the fixed integer

    C_S=product_(p in S) p^w_p.

Any N with prime divisors in S has W(N)<=C_S, even if some primes of
S are absent or occur with exponent below w_p. Thus

    L>=N/C_S.                                    (7)

This order bound is purely arithmetic and does not require root membership.
Qualification is needed only when importing the pulse theorem (1).

## 3. A concrete extinction criterion from W(N)

For x>=2^44, the function (1+ln x)/x^(1/4) is decreasing: its logarithmic
derivative is 1/(1+ln x)-1/4<0 once ln x>3. The earlier exact certificate
ln2<7/10 gives, at the cutoff,

    (1+ln(2^44))/(2^44)^(1/4)
      <(159/5)/2^11=159/10240<1/64.              (8)

The last margin is exactly 1/10240. Hence the length threshold in (1)
is strictly below

    (25/24)N^(3/4)+50/3.                         (9)

If additionally N>=16W(N)^4, then N^(1/4)>=2W(N), and (6) gives
L>=2N^(3/4). The difference from (9) is at least

    (23/24)N^(3/4)-50/3>0,                       (10)

already positive at N=2^44, where it equals 8232020634. This proves
the useful sufficient criterion

    N>=2^44 and N>=16W(N)^4.                     (11)

Every inequality used to obtain the rational cutoff is strict in the
required direction, so equality in either hypothesis of (11) is allowed.
There is no numerical logarithm or finite-orbit distribution assumption.

## 4. Finiteness on every fixed prime support

Since W(N)<=C_S, (11) proves extinction for every qualifying N supported
on S once

    N>=B_S=max(2^44,16C_S^4).                     (12)

Every potentially exceptional qualifying modulus on S is therefore less
than the explicit finite integer B_S. This does not assert that those
remaining moduli were checked. Their exact status can be decided only
with further proof or complete finite validation.

In particular fix any odd N0>1 and let S be its prime support. Every
qualifying power N0^k with N0^k>=B_S is extinct. A finite threshold k0
can be computed entirely by integer multiplication until N0^k0>=B_S;
no assumption about root lifting or a non-Wieferich first coefficient
is needed. If qualification fails at high powers, the conditional
statement is simply empty there, not an assertion of new references.

An immediate contrapositive is that an unbounded sequence of qualifying
moduli with actual first-pulse survival through J must have unbounded
largest prime factors. A fixed finite set of primes cannot support such
an unbounded sequence. The same statement holds for an unbounded sequence
outside all the sufficient ranges (12). This is a restriction on possible
counterexample families, not a proof that any counterexample exists.

## 5. Uniform high-exponent classes with varying prime support

Suppose e_p>=5w_p for every prime divisor. Then W(N)=product p^w_p
and N>=W(N)^5. If W(N)>=16, it follows that N>=16W(N)^4. If W(N)<=16,
then 16W(N)^4<=16^5=2^20<2^44, so the same conclusion follows from
N>=2^44. Therefore

    N>=2^44 and every e_p>=5w_p                   (13)

imply (11) and extinction. Unlike Section 4, the prime support in (13)
may vary without bound.

A weaker multiplicity condition can be used at a larger uniform cutoff.
If e_p>=3w_p for every p, then N>=W(N)^3 and L>=N^(2/3) by (6).
For x>=2^72, the function (1+ln x)/x^(1/6) is decreasing, because its
logarithmic derivative is 1/(1+ln x)-1/6<0 when ln x>5. At the cutoff,

    (1+ln(2^72))/(2^72)^(1/6)<(257/5)/2^12.

Thus the threshold in (1) is strictly below

    (1285/1536)N^(2/3)+50/3.

The difference below the order lower bound is at least

    (251/1536)N^(2/3)-50/3>0                      (14)

at and above 2^72. This proves

    N>=2^72 and every e_p>=3w_p                   (15)

as another uniform sufficient class. At primes with w_p=1, condition
(15) simply says that every prime exponent is at least three. At a
Wieferich prime with w_p=2 it requires exponent at least six instead.
No general assertion that w_p=1 is made.

More generally, for any fixed alpha<1/2, (6) implies eventual extinction
on the qualifying class W(N)<=N^alpha. Indeed L>=N^(1-alpha), and
N^(1/2-alpha)/(1+ln N) tends to infinity. The elementary monotonicity
above makes this effective for a chosen alpha; (13) and (15) give two
fully rational explicit versions. This asymptotic statement does not
provide a uniform threshold as alpha approaches one half.

## 6. Why replacing W by the radical is unsafe

For non-Wieferich primes, W(N)=rad(N), the product of distinct prime
factors. That simplification fails in general. The exact small control
p=1093 has d_p=364 and w_p=2. At N=1093^2,

    ord_N(-2)=364 < 1093 = N/rad(N).

Thus the tempting universal bound L>=N/rad(N) is false. Formula (6)
correctly gives N/W(N)=1 at this level, and 1093 at the next level.
This is an arithmetic counterexample to the discarded bound. It is
not asserted to be a qualifying pulse or a survival counterexample.

The additional p=3511 control has d_p=3510 and w_p=2, which also tests
delayed order growth. Its local order has the wrong two-adic valuation
for the target reference class; the script uses it solely to check the
general odd-prime order formula.

## 7. Reproduction and remaining gap

```sh
python3 -B scripts/validate_odd_pulse_fixed_support.py
```

The companion checks small exact prime/order/valuation certificates,
selected lifted orders and mixed supports, the divisibility in (6),
all rational cutoff constants, and the false radical-bound control.
No broad base scan, new raw pulse replay, or inherited suite is run.
The proofs for arbitrary exponents and finite supports are the arguments
above, not extrapolations from selected powers.

Squarefree or low-multiplicity moduli with growing prime support remain
outside these new criteria in general. Their actual root membership,
period parity, and seed-global reachability are still needed to resolve
short odd-root extinction. The [current checkpoint](../results/conductor_pulse_checkpoint_verification.json)
and its bound non-overview files remain unchanged; this note and its
companion form a new proof package for independent review.
