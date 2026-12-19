# Second independent review of long-orbit pulse extinction

## Mathematical verdict

The written proof in [the long-orbit theorem](odd-pulse-long-orbit-extinction.md)
is valid. It proves extinction by J-1 in every qualifying
stationary-positive, two-critical, valuation-two instance with
N>=2^128 and L>=N/16, without a restriction on the compulsory root's
phase parity. At the same modulus cutoff, the more general sufficient
length condition

    L>8192*N^(3/4)*(1+log N)*(2+log N)+12

is also correct. The stated inverse-prefix reset and fourth avoiding
exclusion follow on that domain from the frozen reductions.

This is a second mathematical review, separate from
[the endpoint review](odd-pulse-long-orbit-review.md). It imports the
proved exceptional-gap count and the separately reviewed analytic
formal-memory estimate. It independently checks their composition,
the new interval character completion, and all cutoff constants.
The completed validator was subsequently inspected, including its
integer cyclotomic implementation and final source-bound report.

## 1. The global memory estimate keeps every exceptional history

The formal bound gives |s_t^0|<N/1024+3 at the large cutoff. The
exception count applies to a seed history with n=t-2 columns because
the seed is ordinary and the reference coordinates do not repeat
before the critical half-period ends. Ordinary boundary visits
between exceptions are retained in that theorem.

Taking the gap parameter 64 gives

    |Z_t|<=1+1813*2^65+floor((t-2)/65).

Since t-2<P<N/6, the actual memory is strictly less than
N/1024+7+7252*2^65+2N/195. Independent rational calculation verifies

    1/64-1/1024-2/195=877/199680>1/256.

The additive term after comparison with (N-9)/64 is less than 2^79,
whereas the coefficient times N exceeds 2^120 at N>=2^128.
Thus every actual memory on the usable half-arc is less than m/16.
This is a uniform bound on all surviving raw histories, not a bound
on a selected formal or switch-free path.

## 2. Unit density and the interval main term

The robust A interval has coordinate width m/64 and contains at
least (N-265)/256 integers after endpoint rounding. Inclusion-exclusion
over the distinct prime divisors gives the unit-count error at most
2^omega(N). The inequality phi(N)>=sqrt(N) holds factor by factor
for every odd prime power. Consequently its relative density among
units is greater than 1/512 at the stated cutoff.

The interval character estimate correctly includes primitive even
characters. The primitive Gauss proof requires primitivity and
nonprincipality, rather than oddness, for the nonunit-frequency
vanishing and sqrt(q) magnitude. A nonprincipal character modulo N
cannot be induced by the principal conductor-one character. The
imprimitive inclusion-exclusion and the difference of two prefixes
therefore give the stated interval bound with factor two.

For a restricted character on K=<4>, averaging its d extensions to
the full unit group retains the normalization 1/d. Only the trivial
restricted character has a principal extension; that extension is
unique and its coset coefficient is one. Its contribution is exactly
U/d=P*U/phi(N). The other contributions have the claimed uniform
error. In normalized time Fourier inversion, the coefficient n/P
therefore gives main term n*U/phi(N), with error at most

    D(N)=4*N^(3/4)*(1+log N)*(2+log N).

This checks the two places where a subgroup-index factor or omission
of the principal term could invalidate the proposed density argument.
The estimate applies to the particular coset -3K, not merely to an
average over cosets or a full-period sum.

## 3. The forced visit has the required remaining columns

The selected even phases are 2,4,...,P-6, and their count is
n=(P-6)/2=L/4-3. Their coordinates are exactly -3*4^j. The last
permitted hit leaves three columns ending at P-3=J-1, inside the
valid pulse tail. Positivity of n/512-D(N) is equivalent to the
general length condition in the verdict.

When L>=N/16, the coefficient in the simpler estimate is

    1/32768-4*129*130/2^32=63992/2^32>0.

At N=2^128 the coefficient times N already exceeds 3/512, and
thereafter the same bound improves. The visit count is therefore
positive. At its corresponding A state, the global memory bound
applies to every actual path. The robust raw three-column lemma
empties their union, giving the claimed terminal conclusion.

Independent exact rational substitutions checked the formal cutoff,
memory comparison, unit-density bound and positive count bound. No
raw replay, broad scan or inherited validation suite was run for
this review.

## 4. Scope of the odd-root consequence

The ratio 2220/6661 is greater than 1/16. Since 6661>2^12, every
k>=13 satisfies 6661^k>2^128. Restricting to k=1 modulo four gives
the claimed infinite odd-root extinction family. This does not
certify the missing exponents five or nine.

Extinction by J-1 does not determine when the forced interval occurs
relative to a particular local root window. A seed history might
reach that earlier window and die later. The theorem therefore
excludes survival through the terminal boundary, not automatically
reachability of every earlier window. The dedicated theorem states
this distinction correctly. The separate base-3327 example has an
archived extinction time earlier than its window and remains a
valid particular unreachability example.

The theorem does not prove arbitrary auxiliary-map termination,
unrestricted all-width first entry, or ordinary Lychrel existence.

## 5. Exact finite implementation controls

The validator constructs cyclotomic polynomials by exact monic division
of x^n-1 by the polynomials for its proper divisors. Reducing integer
polynomials modulo the resulting cyclotomic polynomial correctly tests
the required root-of-unity identities, without floating-point tolerance.
The order-156 representation uses exponents 13 times the multiplicative
character index and 12 times the additive argument, correctly combining
twelfth and thirteenth roots of unity in its Gauss checks.

For the subgroup example modulo 377, character values use eighty-fourth
roots with multipliers seven and three for the factors 13 and 29.
Restriction to powers of four has frequency 7*j13+3*j29 modulo 42.
The computed eight-extension fibers, principal-term subtraction, and
unnormalized time-Fourier numerator all match the written normalization:
the final prefix identity divides by 42, not by 84 or by eight.

The final report records five primitive even characters, 65 Gauss
identities, 252 extension-average identities, 42 time-orthogonality
identities and 24 prefix identities. Its source hashes matched the
live files when checked. The finite checks verify algebra and selected
interval counts; the unbounded estimates and theorem still rest on
the reviewed mathematical proof. This reviewer did not rerun the
validator or any inherited suite.

## Reviewed source snapshot

| File | SHA-256 |
| --- | --- |
| `docs/odd-pulse-long-orbit-extinction.md` | `69cd68dfbd8e36532105de333816d2d9e8a8e64607cddcfbd1e9ccc7a23c6e7b` |
| `scripts/validate_odd_pulse_long_orbit_extinction.py` | `b840bac66c7ea6402b9ca64e9129976a91267f76c9e145a83a5466ac00fe58c0` |
| `results/odd_pulse_long_orbit_extinction.json` | `321681080f716ff90c563011bb05ed057d68a3c9f963fd32f521575a634bd6d0` |
| `docs/odd-pulse-character-bound.md` | `a616cfca59772f58a2d5581cbceb61db031e3ee0db7f1cee6862e0e260c31f8b` |

This second review leaves all theorem, implementation and report sources
unchanged. It is a mathematical and code review, not a proof-assistant
formalization or a claim of novelty.
