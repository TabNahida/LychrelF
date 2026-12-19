# Independent review of the bounded order classification and mixed family

## Verdict and independent computation

The [residual arithmetic proof](odd-pulse-residual-arithmetic.md) passes
independent review. Its signed-gcd generator is exhaustive at the stated
order bound, its nine finite fatal windows are valid, and its two-parameter
family has the required global membership, positivity, valuation, and
extinction properties. No blocking finding was identified.

The [independent checker](../scripts/review_odd_pulse_residual_arithmetic.py)
does not import the authored classifier. It generates the three integer
powers by recurrences in h, verifies every saved factorization by primality
and multiplication, enumerates all divisors, and measures each candidate's
order by direct cyclic iteration. This last method is distinct from the
author's prime-divisor order test. It reconstructs every one of the 335
candidate dispositions and all nine accepted rows. The
[report](../results/odd_pulse_residual_arithmetic_independent_review.json)
binds the author package, this review, the checker, and all imported sources.

## Exhaustiveness and stationary qualification

If L=4h with h odd and 3/5 belongs to K=<4>, write 3/5=4^j.
Since 4^h=-1, raising to h gives a single sign (-1)^j simultaneously
at every prime-power factor. Thus N divides the corresponding signed
gcd. A bounded h range therefore generates every possible N, even
though it imposes no explicit upper bound on N. The two signed gcds
are coprime, and their prime factors exclude 2,3,5.

Checking exact order is essential because divisors generated at h may
have a smaller period. Checking the full logarithm is also essential:
its parity and the absence of 5 are tested on the entire cyclic group.
The frozen modular stationary classification identifies these conditions
with the positive reference orbit and its two critical coordinates.
The independent raw bridge separately reconstructs all nine stationary
roots, supporting this arithmetic-to-reference interface without relying
on the candidate labels alone.

The minimum L=1284 follows globally: any smaller qualifying odd-root
order would be in the completely checked range L<=8004. The sole
accepted row at that order is N=57781. This argument does not extend
the complete list to all moduli below a size cutoff or to all larger L.

## Independent local window verification

The reviewer reconstructs the all-history memory budget as
S=1+2(t-2)+4 floor((t-2)/3). It then uses the radial integer interval

    ceil((7m+S-6)/16)<=r<=floor((23m-S-12)/32),

its shifts by 2 and 2m+6 in the modular coordinate, and their antipodes.
This avoids accepting the author's denominator-128 endpoint table as
input. All nine selected coordinates lie in exactly one component,
satisfy m>=9S+24, and start by P-8. Therefore their extinction
bounds follow from the frozen four-column theorem with all earlier
boundary histories included.

The same independent check verifies both finite family exceptions,
including the phase-42 witness at N=9547041655189. These bounds are
sufficient extinction times; the separate raw bridge's earlier exact
empty phases are consistent with them.

## Mixed prime powers and the CRT obstruction

For p=109 and 4441, the nonzero first lift coefficients force the
orders to grow by p at every subsequent exponent. The generated
subgroup at p^a contains the full principal-unit kernel: its reduction
has the original order d, while the lifted subgroup has order d*p^(a-1).
Thus the local ratio logarithm lifts for every exponent.

The two local lifted orders have gcd exactly 12. Neither lifting prime
divides either base order, so no new common factor appears as a or b
grows. Both logarithms are 4 modulo 12, and their lifts preserve that
residue. Generalized CRT supplies a global even logarithm. Reduction
modulo 109 excludes 5 at every exponent pair, and the half-order
powers are both -1 because the relevant quotient orders are odd.

The valuation condition a+2b=3 modulo four follows from residues
13 and 9 modulo sixteen. It forces a=1 modulo four for odd b and
a=3 modulo four for even b. Monotonicity and the three displayed
integer lower bounds leave exactly (1,1) and (1,3) below 2^44.
Their local windows complete the infinite extinction proof independently
of the new lower uniform cutoff being developed in parallel.

Finally, the N=3597109 counterexample really passes the local signs,
positivity, half-period, and exact-order tests while lacking global
ratio membership. The local exponents 44 modulo 60 and 28 modulo
36 disagree modulo 12. Thus the common-sign filter is a necessary
candidate generator, not a sufficient qualification test.

No old test suite, historical raw replay, or broad modulus scan is
repeated. The new bounded-order certificate is checked in full because
its exhaustive finite arithmetic is part of the new theorem.
