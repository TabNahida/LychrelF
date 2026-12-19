# Independent review of the even-root arithmetic extensions

## Verdict

The [arithmetic-extension proof](odd-even-root-arithmetic-extension.md)
and its certificate producer passed independent mathematical review.
No blocking error was found. This note preserves the review previously
delivered in the collaboration history; it does not introduce a new
scan or rerun of the controls.

The exact endpoint criterion is

    N>4L+16*floor(L/6)-51.

It proves the asserted extinction, third normalized reset and fourth
avoiding-prefix exclusion for the stated independent-exponent product
family and the prime-power family N=12037^k, k=1 modulo four. The
proof does not claim unrestricted auxiliary-map termination or ordinary
Lychrel existence, and does not infer a universal digit-memory bound
from the finite examples.

## Arithmetic checks

Starting from F(t)=2t-3+4*floor((t-2)/3), direct substitution gives
F(P-4)=2P-19+4*floor(P/3). Since P=L/2 and m-4=(N-25)/4, the
displayed criterion is exactly equivalent to F(P-4)<m-4. The
coefficient margin for N=N0*U and L=L0*U is

    ((3N0-20L0)*U+153+16r)/12,
    r=(L0*U/2) modulo three.

This checks both the strict inequality and the retained rounding term.

For the active factors 13,29,137, the lifted orders have pairwise
gcd four at every exponent: their odd prime sets are disjoint.
The lifted logarithms of 3/5 remain one modulo four, which is exactly
the generalized CRT compatibility requirement. Omitting a zero-exponent
13 or 29 factor causes no difficulty. The mandatory 137 factor supplies
the positivity obstruction, and the congruence a+c+2*bexp=3 modulo
four gives N=5 modulo 16. The three order ratios and their positive
margin coefficients 1263,2399,126387 are correct.

For p=12037, the order 708, logarithm 415, lifting coefficient 8978
and positivity value 5^708=1582 modulo p satisfy the claimed roles.
The logarithm is three modulo four, but only its oddness is required
for an even relative root visit. The exact family margin is
(7317U+51)/4>=1842. The final general-prime recipe includes p>=117,
which ensures its minimum m meets the root-window size assumption.

The universal order restriction L<N/3 is also sound. A prime-power
modulus has unit-group order with 2-adic valuation two and a proper
generated subgroup of odd index, necessarily at least three. For
multiple distinct prime factors, every local order has 2-adic valuation
two, so the common factor four in the least common multiple improves
the bound to L<N/4. Positivity is applied to the group of signed
powers of two, which equals <-2> because -1 belongs to it.

Subtracting the all-history correction bounds from m-4 gives the
sufficient remaining targets |s_t^0|<m/9+2 and, with multiple prime
factors, |s_t^0|<m/3+5/2. The note explicitly leaves those targets
unproved in that package. The later character-bound theorem is a
separate analytic development, not a premise silently supplied by
these arithmetic controls.

## Finite evidence and source snapshot

During the original review, read-only independent arithmetic checked
the four local prime/order/logarithm premises and all sixteen archived
modulus, order, lifted-logarithm, root-phase and margin records. The
current source-binding tables were checked against the live files.
The final wording clarifications do not change the reviewed arithmetic.
No raw replay, broad search or inherited suite was run.

| File | SHA-256 |
| --- | --- |
| `docs/odd-even-root-arithmetic-extension.md` | `9f7d0b7dd45a99740549d609849fe75239b7a5c2fe01f338eb57f277219b359f` |
| `scripts/certify_odd_even_root_arithmetic_extension.py` | `e7f57fab44853ec89718484c1c3f3243421903ce456cd48ed935325dfd60c3c4` |
| `results/odd_even_root_arithmetic_extension.json` | `c0f05b8f35f5cd44b777fbcfa2ecf07e087e41c926e70d08600ba210d587ed2b` |

This document records a proof review and bounded implementation checks;
it is not a proof-assistant formalization or a claim of novelty.
