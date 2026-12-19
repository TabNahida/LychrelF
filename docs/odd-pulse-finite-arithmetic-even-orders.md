# Complete small even-root orders and arithmetic exclusions for the finite cover

## Results and scope

Every qualifying stationary-positive, two-critical, valuation-two reference
with an even relative root and `L=ord_N(-2)<=8004` has one of exactly
27 moduli listed below. Every one has complete first-site pulse extinction
by `J-1`. Twenty-six use short exact four-column windows. The remaining
modulus, N=1781, uses the centered even-root barrier with the all-history
memory bound.

Together with the frozen nine-member odd-root classification, this closes
all 36 qualifying moduli with `L<=8004`, without any ceiling on N. It
also closes every qualifying N<24037, since `L<N/3` and `L=4 modulo
eight` force `L<=8004` there. Exactly 21 of the 36 classified moduli
lie below 24037.

This note also excludes all 17 failed moduli supplied by the independent
finite four-column cover. Sixteen fail the necessary coprimality with 30.
The sole unit modulus, 617093, has explicit short order and root-membership
obstructions. This is an arithmetic audit of the failure list; the separate
cover packages establish that the list is exhaustive.

All extinction conclusions retain arbitrary earlier boundary histories and
the inherited necessary auxiliary `L`-pair inverse-prefix scope. They do
not assert an ordinary Lychrel number, all-width entry, or unrestricted
auxiliary termination. The separate global finite cover is not inferred
from the bounded-order controls in this note.

## 1. The raw local theorem does not require odd root parity

Write

    b=2m+1, N=4m+9, L=ord_N(-2), P=L/2, J=P-2.

Normalize phase zero to critical A, complementing the first critical site
when necessary. At every even phase t>=2 the coordinate and all-history
memory bound are

    w_t=-3*4^((t-2)/2) modulo N,
    |s_t|<=F(t)=2t-3+4 floor((t-2)/3).                 (1)

The seed congruence is `s_t-2d_t=3 modulo four`, where d_t is the high
first carry of the stationary reference. These identities depend on the
critical pulse seed and relative phase, not on the parity of a later root
visit. Exceptional switches preserve that congruence and are included in
F(t).

The [raw four-column theorem](odd-pulse-short-memory-fatal-words.md)
assumes an even start, this seed congruence, an incoming absolute memory
bound S>=1, and `m>=9S+24`. Its modular C and A intervals are

    C=[(7N+4S+41)/64, (23N-4S+1)/128],
    A=[(39N+4S+9)/64, (87N-4S-63)/128],              (2)

together with their antipodes. Membership is interpreted with the exact
integer ceiling/floor endpoints. It kills every incoming history within
four columns. No root parity or equality `3K=5K` occurs in the local proof.
Those extra conditions belong to the separate balanced *encounter*
theorem, which is one way to force a suitable window without enumeration.

Thus a directly verified hit in (2), with S=F(t), `N>=36S+105`, and
`t<=P-8`, is a sufficient extinction certificate for either relative root
parity. It ends by `t+4<=P-4<J-1`. In particular, any qualifying
`L>8004` has `L>=8012`, `P>=4006`, so all verified even starts
`t<=3998` have enough room. The full finite cover can therefore serve
both root parities; it does not need to be restricted to odd roots.

## 2. A different signed-gcd generator for even roots

Let g=-2 and r=3/5 modulo N. The frozen arithmetic hypotheses give

    N=5 modulo sixteen, gcd(N,30)=1,
    L=4h with h odd, g^(2h)=-1,
    r=g^e, 5 outside H=<g>.

The signed-root visit has relative parity `1-e modulo two`. An even
root therefore has an odd logarithm e. Raising r to 2h gives

    r^(2h)=-1.

Consequently every qualifying even-root modulus at this exact h divides

    G_even(h)=gcd(4^h+1,3^(2h)+5^(2h)).               (3)

This differs from the two odd-root gcds `gcd(4^h+1,3^h-5^h)` and
`gcd(4^h+1,3^h+5^h)`. The three gcds are pairwise coprime: a common
odd prime of the even and either odd branch would force both
`3^(2h)=5^(2h)` and `3^(2h)=-5^(2h)`, impossible for a unit prime.
All three are coprime to 30. The odd-branch mutual coprimality was
proved in the preceding arithmetic package.

Divisibility by (3) is a complete finite candidate generator when h is
bounded; it is not by itself a qualification test. Each candidate still
needs exact order 4h, actual global root membership, and exclusion of 5.
For composite N, local signs alone do not supply the required common
logarithm. The companion enumerates the entire cyclic group of the bounded
order, so it retains the complete global CRT constraint.

## 3. Complete enumeration for L<=8004

For each odd `1<=h<=2001`, compute (3), factor it completely by trial
division, and enumerate every positive divisor. Retain only N>9 with
`N=5 modulo sixteen`. Because N divides `4^h+1`, its g-order divides
4h; exact order is certified by testing `g^(4h/q)!=1` for every prime
q dividing 4h. The full cyclic list then decides whether r occurs at an
odd exponent and whether 5 occurs at all.

Every qualifying modulus in the stated order range enters this procedure
by (3), irrespective of its size. Conversely every accepted candidate has
the positive stationary root orbit, opposite critical coordinates, and
even relative root parity from the frozen modular classification.

| Stage | Count |
| --- | ---: |
| Gcd calculations | 1001 |
| Nontrivial gcds | 626 |
| Divisor incidences from nontrivial gcds | 5037 |
| Modulus-congruence candidates | 1052 |
| Exact-order candidates | 431 |
| Odd ratio logarithms | 83 |
| Positive qualifying even-root moduli | 27 |

There are 202 distinct factor primes, the largest 205081. The verifier
checks every factor's primality by trial division through its square root,
multiplies every factorization back to the independently computed gcd,
and saves every candidate disposition. No probable-prime predicate,
numerical logarithm, modulus ceiling, or unbounded-order assertion enters
the final certificate.

## 4. Exact finite extinction witnesses

Here e is the actual exponent `(-2)^e=3/5`, and t is the certified
window start. Except for the first row, use S=F(t), the four intervals
in (2), and the exact local-size and usable-phase checks. The report
records both endpoint margins multiplied by 128, without floating-point
arithmetic. These are sufficient extinction times, not claims of the
first empty raw frontier.

| N | L | e | t | Method | Extinction by |
| ---: | ---: | ---: | ---: | :--- | ---: |
| 1781 | 204 | 13 | 90 | Centered even root | 91 |
| 2917 | 972 | 311 | 16 | Four columns | 20 |
| 3973 | 476 | 81 | 16 | Four columns | 20 |
| 4597 | 1532 | 787 | 10 | Four columns | 14 |
| 4901 | 1092 | 193 | 10 | Four columns | 14 |
| 5413 | 1804 | 1249 | 10 | Four columns | 14 |
| 5653 | 1884 | 651 | 10 | Four columns | 14 |
| 6997 | 2332 | 2159 | 10 | Four columns | 14 |
| 8501 | 1700 | 497 | 12 | Four columns | 16 |
| 9461 | 1892 | 679 | 12 | Four columns | 16 |
| 10933 | 2436 | 1453 | 14 | Four columns | 18 |
| 11861 | 1428 | 53 | 16 | Four columns | 20 |
| 12037 | 708 | 415 | 18 | Four columns | 22 |
| 15493 | 5164 | 4135 | 16 | Four columns | 20 |
| 22453 | 7484 | 3067 | 12 | Four columns | 16 |
| 34229 | 3948 | 3157 | 14 | Four columns | 18 |
| 35381 | 7076 | 155 | 14 | Four columns | 18 |
| 36389 | 3308 | 2531 | 14 | Four columns | 18 |
| 50261 | 7180 | 4005 | 20 | Four columns | 24 |
| 52949 | 6108 | 2701 | 20 | Four columns | 24 |
| 63157 | 7820 | 4433 | 18 | Four columns | 22 |
| 65557 | 7284 | 4771 | 38 | Four columns | 42 |
| 117637 | 4524 | 1417 | 18 | Four columns | 22 |
| 139477 | 5364 | 1573 | 16 | Four columns | 20 |
| 167557 | 6444 | 3313 | 18 | Four columns | 22 |
| 819397 | 7820 | 1237 | 22 | Four columns | 26 |
| 887653 | 6828 | 1465 | 20 | Four columns | 24 |

For N=1781, m=443 and P=102. At t=90 the coordinate is 888,
which is the complemented root `-5/2 modulo1781`. Its memory satisfies

    |s_90|<=F(90)=293<439=m-4.

The [centered even-root criterion](odd-pulse-centered-root-criterion.md)
requires every survivor of the preceding and root columns to have
`|s_90|>=m-4`, including all earlier boundary histories. This contradiction
gives extinction by 91, earlier than `J-1=P-3=99`. A failed search for
a four-column window under the simple linear budget is therefore not
an obstruction to proving this remaining case.

## 5. Complete arithmetic exclusion of the finite-cover failures

The separately reconstructed finite cover supplied the following list:

    28197, 41605, 125829, 153957, 163845, 267813,
    449829, 617093, 652805, 791845, 2621445,
    3406053, 10496005, 41893605, 41943045,
    115050789, 167731205.

Every listed modulus except 617093 has gcd(N,30)>1. These are
arithmetically excluded from the qualifying class, not unresolved pulse
survivors. The report records the exact gcd for each.

The remaining modulus has the exact factorization

    617093=43*113*127.

There are three independent short obstructions.

* Modulo43, `(-2)^7=1` and `-2!=1`. Since7 is prime, the local order
  is exactly7 and cannot contain -1. A qualifying two-critical orbit
  must contain -1 at every prime factor.
* Globally `(-2)^28=1`, while `(-2)^14=16384` and `(-2)^4=16`.
  The latter two residues certify exact order28. Its half-order power
  16384 differs from 617092, so the required antipodal identity fails.
* Modulo113, `r=3/5=91` and `r^28=112!=1`, while `(-2)^28=1`.
  Hence r is absent from the subgroup, independently excluding critical
  root membership.

Any one of these suffices. No large discrete-log search or complete
large-modulus orbit is needed. The fact that the local prime43 is three
modulo four also conflicts with the frozen local-order restriction.

This package proves the arithmetic nonqualification of precisely the
supplied list. It does not certify the finite cover's range, number of
tested moduli, or completeness; the independent full-cover packages carry
those obligations and must bind the identical failure list.

## 6. Composition with the frozen odd-root classification

The [frozen odd-root package](odd-pulse-residual-arithmetic.md) gives nine
moduli at `L<=8004`, all extinct. They are disjoint from the 27 even-root
moduli because a unique exponent in a cyclic group cannot have both
parities. Thus there are exactly 36 qualifying moduli of either parity
in this order range.

For N<24037, the inherited strict bound `L<N/3` gives L<8012.
Since `L=4 modulo eight`, this forces `L<=8004`. The sorted combined
list contains exactly 21 such moduli, all covered by the finite proofs.
This deduction uses an order theorem; it is not a scan of all smaller N.

For `24037<=N<2^28` and `L>8004`, any verified even-phase four-column
hit with `t<=3998` is usable by Section1. The failure exclusions above
can therefore be composed with an independently proved exhaustive finite
cover to close the remaining size range. For `N>=2^28`, the frozen
uniform theorem already supplies extinction. The global cover's proof
remains a separate dependency rather than an assumption hidden in the
bounded-order classification.

## 7. Reproduction and preservation

```sh
python3 -B scripts/validate_odd_pulse_finite_arithmetic_even_orders.py
```

The final verifier uses standard Python only. A short initial discovery
used SymPy factorization; the final report recomputes all gcds and complete
factorizations using elementary exact arithmetic. The companion verifies
the 26 sufficient local windows, the centered-root inequality, all17
failure exclusions, and the frozen odd-classification source hash. No
historical raw frontier, test suite, or broad modulus scan is rerun by
this package.

The predecessor is `results/residual_pulse_checkpoint_verification.json`,
SHA256 `b035d91c37a3b8cd2e457e98cc16d70472c735df47beb8e5c591257bc2c0df84`.
The package creates only new files. The inherited 2216 direct bindings
across 2201 distinct non-overview paths remain frozen for the integration
audit.
