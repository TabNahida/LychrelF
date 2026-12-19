# Independent review of even-root bounded orders and either-parity closure

## Verdict and evidence boundary

The [even-root arithmetic package](odd-pulse-finite-arithmetic-even-orders.md)
passes independent review. There are exactly 27 qualifying even-root
moduli with order L<=8004. Twenty-six have valid four-column witnesses;
the one remaining modulus, N=1781, has a valid centered-root witness.
All 17 failures of the independently reconstructed finite cover are
nonqualifying. No blocking finding was identified.

Together with the frozen nine odd-root cases, the finite cover, and the
reviewed analytic theorem for N>=2^28, these results prove complete
first-site pulse extinction by J-1 for either relative root parity in
the stationary-positive, two-critical, valuation-two class. Arbitrary
earlier ordinary and exceptional boundary histories remain included.
The conclusion retains the inherited necessary auxiliary L-pair
inverse-prefix scope. This review does not establish all-width entry,
unrestricted auxiliary termination, or ordinary Lychrel existence.

The [reviewer checker](../scripts/review_odd_pulse_finite_arithmetic_even_orders.py)
imports no authored implementation and performs no historical test suite
or raw frontier replay. Its [report](../results/odd_pulse_finite_arithmetic_even_orders_independent_review.json)
binds all dependencies and records the independently measured orders,
all 1001 gcd values, the radial witnesses, and a reconstruction of the
centered-root residue barrier.

## 1. Why the generator is exhaustive

Put g=-2, L=4h with h odd, and r=3/5 modulo N. The qualifying
conditions include g^(2h)=-1, r=g^e, N=5 modulo sixteen, and
gcd(N,30)=1. Relative root parity is 1-e modulo two. Therefore
an even root has e odd and

    r^(2h)=(g^(2h))^e=-1.

Clearing the unit denominator gives the necessary divisor relation

    N | gcd(4^h+1, 3^(2h)+5^(2h)).

This bounds the candidate set for each h without imposing a bound on
N. It is only a generator: exact order, a common global ratio logarithm,
and exclusion of 5 from the generated subgroup still must be checked.
The common logarithm is especially necessary for composite moduli;
separate local membership tests could lose CRT phase compatibility.

The even generator is coprime to each odd generator
gcd(4^h+1,3^h-5^h) and gcd(4^h+1,3^h+5^h). A common odd unit
prime would give both 3^(2h)=5^(2h) and 3^(2h)=-5^(2h), which
would force that prime to divide 2 or 5. The generators exclude
2,3,5 directly. This argument explains why the parity branches are
separate; it does not replace the qualification tests.

## 2. Independent complete bounded reconstruction

The reviewer generates 4^h,9^h,25^h,3^h,5^h by multiplication
recurrences as h increases by two. It computes each gcd independently.
An Eratosthenes sieve supplies proved primes through 250000. Dividing
each gcd by those primes reduces the remainder to one; multiplying
the resulting factors recovers the full gcd. Thus the sieve ceiling
does not hide a possible leftover factor or a probable-prime test.

Divisors are generated recursively. For every N>9 with N=5 modulo
sixteen, the reviewer measures the actual order by iterating g until
the first return to one, including candidates the author rejects for
proper divisor order. This differs from the author's prime-quotient
order test. Rejected quotient labels are then derived from the measured
order. For exact-order cases the full cycle supplies the unique ratio
logarithm and decides whether 5 occurs.

The complete reconstructed objects equal the author's 626 factored
gcd rows, all 1052 candidate dispositions including rejection details,
and all 27 accepted factorizations and logarithms. Counts are:

| Stage | Independently reconstructed count |
| --- | ---: |
| Odd h in 1 through 2001 | 1001 |
| Nontrivial gcds | 626 |
| Divisor incidences of nontrivial gcds | 5037 |
| Congruence candidates | 1052 |
| Exact-order candidates | 431 |
| Odd global ratio logarithms | 83 |
| Positive qualifying even-root moduli | 27 |

The complete factorizations contain 202 distinct primes, with maximum
205081. The largest accepted modulus is 887653; this is an output
of the bounded-order classification, not an input modulus cutoff.

## 3. Independent four-column certificates

The reviewer reconstructs the all-history budget from the seed:

    S=1+2(t-2)+4 floor((t-2)/3).

Starting with w_2=N-3, it iterates w_(t+2)=4w_t modulo N. For each
even usable t it checks the exact radial interval

    ceil((7m+S-6)/16) <= r <= floor((23m-S-12)/32),
    m=(N-9)/4,

after the two shifts 2 and 2m+6 and both signs. It uses rational
endpoints and integer ceiling/floor arithmetic, independently of the
author's denominator-128 modular interval table. Radial distances to
the endpoints reconstruct every reported modular margin; reflection
reverses their order.

For 26 accepted moduli this search independently obtains exactly the
author's first sufficient radial window, including its phase, coordinate,
component label, both margins, local-size margin, and usable-time margin.
All satisfy m>=9S+24 and t<=P-8. Consequently t+4<=P-4<J-1=P-3.
These are sufficient extinction bounds, not first-empty raw frontier
measurements. The largest selected start is t=38 at N=65557.

No F4 witness under this budget is found for N=1781 before the
local-size guard fails. This is not a surviving pulse: the following
different sufficient criterion resolves it.

## 4. The single centered-root certificate at N=1781

Here m=443, L=204, and P=102. Independently walking the reference
coordinate from w_0=-3/4 through the first half-period finds exactly
one signed root, at t=90 with w=888=-5/2 modulo 1781. It is even
and satisfies 7<=90<=98=P-4.

The inherited two-column root theorem already includes the preceding
column and permits arbitrary earlier boundary contacts. In positive
root orientation its necessary normalized values are

    rho in {m-2,m-1,m,m+1,2m+1},
    s=2rho-2-hm, h odd, s=3 modulo four.

For each rho the reviewer independently selects the allowable odd
height class modulo four and reconstructs the table:

| rho | h modulo four | s modulo 4m | Minimum absolute representative |
| ---: | ---: | ---: | ---: |
| 441 | 3 | 1323 | 449 |
| 442 | 1 | 439 | 439 |
| 443 | 3 | 1327 | 445 |
| 444 | 1 | 443 | 443 |
| 887 | 3 | 443 | 443 |

Thus every seed-history survivor of both columns would require
|s_90|>=439=m-4. The all-history upper bound is

    F(90)=1+176+4*29=293<439,

with strict margin 146. Extinction follows by phase 91, before
J-1=99. The threshold is m-4, not the older m-6 threshold that
ignored the seed's precise modulo-four class.

As an additional check, the exact base-four quotient digit formula
gives formal memory 9 and oriented center -9. The allowed correction
residues have nearest circular distance 109, while the history correction
budget is 29. The stronger centered test therefore also passes with
margin 80. Neither calculation assumes reachability of every necessary
root value or starts an arbitrary fiber at the root itself.

## 5. Independent exclusion of all finite-cover failures

The failure list is read from the frozen independent full-cover review,
then compared exactly with the arithmetic author's list. Sixteen of the
17 failures have gcd(N,30)>1. The remaining one is

    617093=43*113*127.

The reviewer independently factors this integer and measures the short
cycles. Modulo 43, g has order 7, so -1 is absent. Globally g has
order 28 but g^14=16384 differs from 617092=-1. The prime-quotient
residues reconstructed from this direct cycle are 16384 at exponent 14
and 16 at exponent 4. Modulo 113, the ratio is 91; it is absent from
the g-cycle and its 28th power is 112, whereas g^28=1.

The local odd order, global failure of the antipodal identity, and
ratio nonmembership are independent obstructions. Any one excludes
617093. All 17 failures are therefore outside the qualifying class.
This arithmetic check does not itself establish that the finite-cover
failure list is exhaustive; that obligation belongs to the separately
reconstructed full phase stream.

## 6. Root parity and exhaustive composition

The raw F4 proof assumes an even starting phase, the seed congruence
s-2d=3 modulo four, an incoming memory bound, and the local-size
condition. Its local height inequalities and endpoint-exchange handling
use no assumption on the parity of the later root visit. Exceptional
memory corrections are multiples of four and preserve the congruence.
The identity w_t=-3*4^((t-2)/2) at even t and the all-history bound
also hold for both root parities. The extra identity 3K=5K belongs
to the odd-root balanced encounter theorem; it is unnecessary when a
window is directly exhibited. The finite cover therefore applies to
either parity wherever its phases are usable.

The complete argument partitions the qualifying class as follows.

1. If L<=8004, the nine frozen odd-root moduli and 27 reconstructed
   even-root moduli give exactly 36 cases, each with extinction by J-1.
2. Every qualifying N<24037 belongs to that range: L<N/3<=8012
   and L=4 modulo eight imply L<=8004. Exactly 21 of the 36
   classified moduli have N<24037. No broad small-modulus scan is
   inferred or needed.
3. For 24037<=N<2^28 with L>8004, one has L>=8012 and
   P>=4006. Every even start t<=3998 has t+4<=P-4<J-1.
   The independent full cover tests every N=5 modulo sixteen in
   this size interval. Each qualifying N has a hit because all 17
   failures are excluded above.
4. For N>=2^28, the reviewed analytic memory theorem proves
   extinction for either parity, with the odd balanced encounter and
   the even centered-root barrier as its two final cases.

The two size endpoints leave no gap: 24037=3*8012+1 and the finite
cover has a strict upper limit 2^28, where the analytic theorem starts.
The order partition is likewise exhaustive because L=4 modulo eight.
This composition closes the qualifying first-pulse problem. It does
not by itself replace the separate entry and prefix-to-global bridges.

## 7. Reproduction and preservation

```sh
python3 -B scripts/review_odd_pulse_finite_arithmetic_even_orders.py
```

The checker verifies the author report's source hashes and the frozen
cover review's source hashes. It checks all 2216 direct bindings across
2201 distinct inherited non-overview paths before and after its work.
Only this new note, checker, and report are created. The baseline remains
`results/residual_pulse_checkpoint_verification.json`, SHA-256
`b035d91c37a3b8cd2e457e98cc16d70472c735df47beb8e5c591257bc2c0df84`.
The review is a mathematical and exact computational audit, not a
proof-assistant formalization.
