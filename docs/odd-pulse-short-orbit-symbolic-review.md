# Independent review of short-orbit symbolic obstructions and packing

## Verdict and evidence

The [symbolic note](odd-pulse-short-orbit-symbolic-obstructions.md) passes
independent mathematical review at the hashes below. Its two full return
branches, periodic denominator formula, antipodal counterexample, and
signed-coset packing bound are correct with the stated scope. None proves
a finite-base pulse path from the critical seed, and none contradicts the
uniform extinction conjecture.

The reviewer read the full proof and companion. The companion's read-only
functions were then evaluated and compared exactly with the saved report:
two full affine branches, seven selected periodic words, twelve columns
of the antipodal cycle, and twenty-eight signed residues. All seven source
bindings match. This recomputation did not invoke the report-writing
entry point, a base scan, a finite-base tail replay, or an old test suite.
The inherited checkpoint still has all 2,111 non-overview direct bindings.

## 1. Full branches, not just sample cycles

On an open cell the map is affine with slope -2. Starting with
`u=(v+80)/64` or `u=(v+64)/64`, substitution through six columns gives
`u_6=v`, for every `1<v<3/2`. Each affine range lies in the listed
open cell; equality of an endpoint with a cell boundary causes no issue
because the range endpoints are excluded. The occupancy update includes
both values of beta before intersecting with the target legal heights.
The listed nonempty occupancy sets return to `{-1,1}` at even phase.

The inverse branch images are disjoint and lie inside their common
domain. Both preserve `[64/63,80/63]`. Consequently their contractions
define a point for every infinite branch word, and every finite prefix
follows the prescribed six-column itinerary. The exponential word count
is a statement about this formal language. It does not assert that a
positive proportion of arithmetic reference cycles have these words.

For q periodically repeated branches, composing the inverses in temporal
order gives `(u+16V)/64^q`, with the first branch the most significant
base-64 digit. Thus `u=16V/(64^q-1)`. Since the return is class D and the
limiting modular coordinate is `x=u/4`, the reduced denominator is
`(64^q-1)/gcd(V,64^q-1)`. The odd denominator justifies dropping the
factor four from the gcd. The report correctly records a period divisor,
rather than asserting least period for repeated words such as ABAB.

Every return visits cell 2, and no branch visits cell 1. Complementation
exchanges these cells. A complete antipodal orbit therefore cannot be
one of these periodic orbits. The same argument does not exclude a
finite shadowing block, or survival on just the critical half-arc; this
limitation is explicit and essential.

## 2. The antipodal example has the intended limited role

The twelve values with denominator thirteen are distinct, their values
six steps apart sum to two, and every formal occupancy transition closes.
Thus antipodality and coprimality of the denominator to fifteen alone do
not eliminate all formal survivors.

This example cannot supply the missing arithmetic counterexample. Its
modulus is thirteen rather than five modulo sixteen; its group contains
five, violating positivity; and `3/5=11` is outside
`<4>={1,3,4,9,10,12}` modulo thirteen. The reference period is twelve
but the initial odd symbolic phase is not an actual odd-root certificate.
The source makes all these distinctions correctly.

## 3. Packing is an unbounded necessary restriction

For an actual qualifying odd root, both `-1` and `3/5` lie in K. For
fixed B, the integers `4^a*3^b*5^(B-b)` all represent residues in
`5^B K`. Their prime exponents make the positive integers distinct.
Restricting each to less than N/2 prevents collisions of either equal
or opposite signs modulo N. Every signed representative therefore
occupies a different position in the coset of size P. This proves the
weighted bound `P>=2|S_B(N)|` without primality or factorization of N.
The rectangular version follows by bounding every integer by `4^A5^B`.

For `R=floor(sqrt(P/2))`, the assumption `N>2*20^R` permits A=B=R
and implies `P>=2(R+1)^2>P`. Negating that assumption proves the stated
upper bound on N in terms of P. Equality at the cutoff is retained
correctly. The whole-group analogue uses 2 in H and has L in place of P;
it does not transfer an odd-root assertion to the other parity.

Finally, raising `3*4^j=epsilon*5 modN` to the odd exponent h=P/2,
using `4^h=-1`, gives the recorded gcd divisibility. The note does not
claim a useful growth bound for that gcd without proof. The gap between
the logarithmic-squared necessary order and the analytic extinction
range remains open.

## 4. Exact source bindings

| Source | SHA-256 |
| --- | --- |
| docs/odd-pulse-short-orbit-symbolic-obstructions.md | f4db66412274b9b72c1d357e26050aa36fc68fd9f1a5035d97e3b84addb94cd0 |
| scripts/odd-pulse-short-orbit-symbolic-controls.py | f1eebe071b5bab7709415dfb41fd5d38981775e36c2be1e0531d1b23fa31d862 |
| results/odd-pulse-short-orbit-symbolic-controls.json | d01b97a4ae9f91f6ff90a4c9edb5c410d8f8b861a9b2baab50947aa92a65e9c8 |
| results/character_pulse_checkpoint_verification.json | 967fba9402a0fd7a2e5f1845a8cd446596677dd1ca221d0acce9765ab70f94a7 |

This new review changes no reviewed source. It is an audit of the
arguments and finite controls, not a formal proof-assistant certificate.
