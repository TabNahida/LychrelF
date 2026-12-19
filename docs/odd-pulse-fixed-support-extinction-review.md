# Independent review of fixed-support and weighted-power extinction

## Verdict and independent verification

Review date: 2026-10-20. The
[fixed-support extinction proof](odd-pulse-fixed-support-extinction.md)
passes independent mathematical review at the hashes recorded below.
The exact prime-power order formula, the divisibility of the truncated
lifting contribution, all sufficient thresholds, and the stated
quantifiers are correct. No source correction is requested.

The author's saved validation reports ten prime certificates, 42
prime-power controls, eight mixed-support controls, two delayed-lifting
primes, and a counterexample to the naive radical lower bound. This
review independently reconstructed those certificates and all fifty
order controls from the JSON data using separate arithmetic code; it
did not call the author's checking functions or report-writing entry
point. The independent checks also covered all rational constants and
eight additional lifted orders at p=3 and p=11, where the intermediate
integer (-2)^d is negative.

All nine source hashes in the saved report match their files. The
frozen conductor-pulse checkpoint retains 2140 direct non-overview
bindings and 2125 distinct paths. No historical suite, base scan,
reference orbit, or raw pulse replay was run. Only this review document
was written; the three examined package files were preserved.

## 1. The lifting identity includes delayed growth and negative bases

Let d=ord_p(-2) for an odd prime p, and put a=(-2)^d. Then a=1
modulo p, and a-1 is a nonzero integer, so w=v_p(a-1) is finite
and positive. Write a=1+p^w u with p not dividing u. For a positive
integer q coprime to p, the first nonconstant binomial term in a^q-1
has valuation w; every later term has valuation at least w+1. Raising
a to p increases the valuation by exactly one: the first term has
valuation w+1, and every later term has strictly larger valuation
because p is odd. Iteration proves

    v_p(a^q-1)=w+v_p(q)

for all positive q. The argument uses integral binomial coefficients
and also applies when u and a are negative. There is no missing sign
condition on the base.

Since d divides p-1, the quotient (p-1)/d is coprime to p, and
a^((p-1)/d)=(-2)^(p-1)=2^(p-1). The two definitions
v_p((-2)^d-1) and v_p(2^(p-1)-1) are therefore equal. Every exponent
giving one modulo p^e is a multiple dq; minimizing its admissible
positive q gives exactly

    ord_(p^e)(-2)=d*p^max(e-w,0).

In particular the order stays constant for all e<=w and then grows
by one factor p at each higher level. The proof does not assume w=1.
The report's 1093 and 3511 controls both have w=2 and correctly test
that delay. The independent p=3,d=1 and p=11,d=5 controls confirm
the negative-a edge of the general argument at exponents one through
four; their arithmetic role does not assert pulse qualification.

## 2. The lower bound uses a product of coprime divisors of the lcm

For N=product p^e, CRT gives L as the least common multiple of the
local orders. The factor p^max(e-w_p,0) divides the local order at p
and hence divides L. These selected factors are powers of different
primes, so their product divides L. With

    W(N)=product p^min(e,w_p),

their product is N/W(N). This proves the stronger integer assertion
N/W(N) divides L and then its numerical lower bound. It does not
multiply the full local orders. Shared factors in the d_p, including
cross-divisibility by a different support prime, cannot invalidate the
argument; such factors can only increase the lcm relative to the chosen
prime-power contributions.

For a fixed finite set S, each active p contributes at most p^w_p to
W(N). Thus W(N)<=C_S=product_(p in S) p^w_p even when some primes
are inactive or their exponents are below the lifting depth. The order
bound L>=N/C_S is uniform over independently varying exponents. No
assumption that the support is exactly S or that all local orders lift
at the first level has entered.

## 3. The weighted threshold has the required strictness

The imported antipodal theorem requires N>=2^44 and the strict
length inequality

    L>(200/3)sqrt(N)(1+ln N)+50/3.

For x>=2^44, (1+ln x)/x^(1/4) decreases because its logarithmic
derivative is 1/(1+ln x)-1/4<0. The inherited rational bound
ln 2<7/10 yields

    (1+ln x)/x^(1/4)<159/10240<1/64.

The exact margin in the last comparison is 1/10240. Consequently the
required length is strictly less than (25/24)N^(3/4)+50/3.
If N>=16W(N)^4, then N^(1/4)>=2W(N), and therefore

    L>=N/W(N)>=2N^(3/4).

The difference from the enlarged required threshold is
(23/24)N^(3/4)-50/3. At N=2^44 it equals the positive integer
8232020634 and increases thereafter. Thus equality in either input
condition N>=2^44 or N>=16W(N)^4 is harmless: the final length
inequality is still strict in the direction needed by the imported
extinction theorem.

## 4. The fixed-support quantifiers are valid

For every fixed finite S, the integer

    B_S=max(2^44,16C_S^4)

is finite and explicit. Every qualifying modulus with prime divisors
contained in S and N>=B_S satisfies the weighted criterion. Hence
only finitely many moduli on that support can remain outside the
proved extinction range. The argument does not claim that those
remaining finitely many moduli have been checked or that any survives.

For a fixed odd seed N0>1, its prime support is fixed and N0^k tends
to infinity. The result therefore covers every qualifying power above
the computable cutoff. It does not assert that qualification is
preserved by powering; the source correctly keeps that hypothesis
conditional. Inactive primes and independently changing exponents
cause no quantifier problem because the same C_S covers them all.

The contrapositive about possible counterexample sequences is also
sound. If their largest prime factors were bounded, all their prime
divisors would lie in one fixed finite S, contradicting the finite
bound just proved for an unbounded sequence of surviving moduli.
This restricts potential counterexample families without establishing
that such a family exists.

## 5. The uniform high-exponent classes allow varying support

If every e_p>=5w_p, then W(N)=product p^w_p and N>=W(N)^5.
For W(N)>=16 this directly gives N>=16W(N)^4. For W(N)<=16,
the right side is at most 16^5=2^20, below the separate N>=2^44
hypothesis. These two cases are exhaustive and prove the claimed
uniform fifth-weighted-exponent class. The support need not be fixed.

If every e_p>=3w_p, then W(N)<=N^(1/3) and L>=N^(2/3).
At x>=2^72 the function (1+ln x)/x^(1/6) decreases. Its exact
cutoff upper bound is 257/20480, so multiplying by 200/3 gives
1285/1536<1. The remaining length margin at the cutoff is

    (251/1536)*2^48-50/3=137988709285838/3>0.

It increases thereafter. This proves the second uniform class with
N>=2^72. The statement about cubeful moduli explicitly assumes w_p=1
at every prime factor; at w_p=2 the criterion requires exponent at
least six. No general absence of Wieferich primes is used.

For each fixed alpha<1/2, W(N)<=N^alpha gives
L>=N^(1-alpha), and the ratio N^(1/2-alpha)/(1+ln N) tends to
infinity. This justifies the more general eventual statement. The
threshold depends on alpha, and the source correctly avoids claiming
uniformity as alpha approaches one half.

## 6. Controls and boundaries of the conclusion

The independent check verified exact primality, full prime factorization
of each proposed order, and every proper-prime-quotient witness in the
ten prime certificates. The lifting depths were also recomputed by
direct integer valuation of both (-2)^d-1 and 2^(p-1)-1, separately
from the author's modular-coefficient method.

For all fifty recorded lifted and mixed moduli, the independent check
reconstructed N, W(N), the local-order lcm, and C_S. It then checked
that the supplied prime factors exhaust the proposed order and that
each quotient exponent fails to give one, so the controls certify exact
orders rather than only upper bounds. The divisibility N/W(N) divides
L holds in every case. The controls are explicitly arithmetic examples;
no pulse qualification is inferred for mixed supports or the 3511 cases.

The radical counterexample is correct: at N=1093^2 the exact order
is 364, smaller than N/rad(N)=1093. Retaining the truncated lifting
weight gives the valid divisor one instead. This demonstrates a real
failure of the discarded universal radical bound without claiming a
surviving pulse.

All extinction conclusions preserve arbitrary earlier boundary histories
through the imported theorem. Their reset and fourth-chain consequences
remain confined to the necessary L-pair inverse-prefix relation. The
review finds no extension to unrestricted auxiliary termination,
ordinary Lychrel existence, or the unreachability of every earlier local
window. Growing-support, low-multiplicity short odd-root moduli remain
outside the general results proved here.

## 7. Exact reviewed hashes

| Source | SHA-256 |
| --- | --- |
| docs/odd-pulse-fixed-support-extinction.md | 6e1cf4d053e23bd743acbe45701f74bda3a24cec2dc1614456d26ef79d98421f |
| scripts/validate_odd_pulse_fixed_support.py | ad5644df1cbd1b07774b954a6501d82475d87836a6b14bb109c8453f4edcf4be |
| results/odd_pulse_fixed_support.json | a4744b3469580736af9c44ac287cb847d6f727a81db314999e7249a40bd83270 |
| docs/odd-pulse-antipodal-cutoff.md | 3350792910ea56f51c7011e1732e4f3a541a335582f162435fd35f75d43a1547 |
| docs/odd-pulse-antipodal-cutoff-review.md | faa399c7cb3358878770f0eda86fc312c0fbfb9c9a5c0d736e9e52665adfbab7 |
| results/odd_pulse_antipodal_cutoff.json | 3ab80139d8e104e7eabd5006d544e82683e499efb662582c2c13c923a647eb26 |
| results/conductor_pulse_checkpoint_verification.json | 69ebc8ef9fbbc81bdea6cc2e8d95a8b7d7d2835eb2a73ff9a286c8b88e5c3bc6 |

The author's report additionally binds three inherited arithmetic/reset
proofs; those hashes were checked as part of its complete nine-source
binding set. The frozen checkpoint and all its bound non-overview files
were verified unchanged at the end of the audit.
