# Independent review of conductor absorption and valuation-filtered gaps

## Verdict

The [conductor refinement](odd-pulse-conductor-refinement.md) is correct
at the source hashes recorded below. Its stronger formal-memory estimate,
local-order gcd identity, finite gap bounds, and both uniform cutoff
theorems pass independent mathematical review. The conclusions retain
all earlier raw boundary histories and the necessary fixed-prefix scope.
No correction to the source argument is requested.

The companion was invoked through its read-only checking functions,
without calling its report-writing entry point. Its 66 conductor cases,
640 gcd identities on five moduli, two negative controls, 42 mass terms,
and exact cutoff constants agree with the saved report. All twelve
report source bindings match their files. No old suite or tail scan
was rerun.

## 1. The conductor compensation is valid for every induced character

For a nonprincipal character induced from conductor q>1, let R be
the product of primes dividing N but absent from q. The conductor
divides N, and q is coprime to R. Hence qR divides N, even when q
uses smaller positive prime exponents than N. Each prime in R is at
least thirteen, so 4^omega(R)<=R. Therefore

    2^omega(R)*sqrt(q)<=sqrt(qR)<=sqrt(N).

This is exactly the factor produced by inclusion-exclusion over the
missing primes, before the square-root conductor is replaced. There
is no multiplication by 2^omega(N) left over. Primes already dividing
q require no exclusion because the primitive character vanishes on
their multiples. A nonprincipal character cannot be induced by the
primitive principal character of conductor one.

The inherited primitive prefix estimate needs nonprincipality and
primitivity, not odd parity. It therefore applies to the even characters
needed for interval indicators. The parity-function identity adds a
factor two, the exact memory cocycle a factor four, and the normalized
time Fourier norm at most 2+ln P. The claimed formal estimate
8sqrt(N)(1+ln N)(2+ln N)+3 and interval discrepancy
2sqrt(N)(1+ln N)(2+ln N) have the correct constants. The normalized
subgroup average and its principal term remain those already reviewed.

## 2. Equality of gcds includes repeated prime factors

At every exact divisor p^e of a qualifying modulus, ord(-2) has
two-adic valuation two. The proof that ord(2) is equal is sound:
ord(2) divides the even order of -2; if it were odd, that latter
order would divide twice an odd number, which is impossible. For
an even order of 2, the converse divisibility is immediate.

Write ord_(p^e)(2)=4u with u odd. Then p^e divides 2^k-1 only if
four divides k. If k=4*2^a*h with h odd, divisibility is equivalent
to u dividing h. The latter is equivalent to 2^(2h)=-1 modulo p^e:
the unique element of order two in the odd prime-power unit group
is -1, and the quotient h/u is odd. Conversely this equality forces
the order to divide 4h. Applying the equivalence at every exponent e
in N proves equality of the full gcds, not just equality of their
prime supports.

Since 5 divides 2^(2h)+1 and gcd(N,5)=1, the common divisor also
divides (2^(2h)+1)/5. Removing one factor of five is always safe;
removing additional ones could sharpen the bound but is unnecessary.
The two negative controls correctly show why both the order-valuation
and the exclusion of five are needed.

The weighted sums U_23=130970 and U_43=56976822 have been recomputed
term by term. The original gap theorem counts actual histories on a
nonrepeating half-arc, so these substitutions do not reintroduce an
unsupported scalar existence quotient after boundary contacts.

## 3. Exact cutoff arithmetic

The finite Taylor sum used for exp(7/10) is 482921/240000>2, proving
ln2<7/10. The function x^(-1/2)(1+ln x)(2+ln x) is decreasing
once ln x>=8; both cutoffs lie in that range by ln2>1/2.

At N=2^28 the formal coefficient is below 2781/12800. Adding the
exceptional correction with K=23 leaves the survival-threshold margin

    (571/115200)*N-2095573/4.

Its coefficient is greater than 1/256, and its constant is less than
2^20. Thus it is strictly positive at 2^28 and thereafter. The use
of n<P<N/6 retains arbitrary prior switches, and the contradiction
uses the independently proved even-root threshold m-4.

At N=2^52 the formal coefficient is below 1/4096. With K=43, the
margin below m/16 is

    (31/135168)*N-14586066889/64>0.

The strengthened unit-density estimate is also valid: each prime-power
factor satisfies phi(p^e)>=2sqrt(p^e), so multiplying gives
phi(N)>=2^omega(N)sqrt(N). The resulting unit fraction exceeds 1/257
at the cutoff, with decreasing error thereafter. Finally the encounter
margin is

    (12851/1077936128)*N-3/257>0.

These exact rational comparisons prove both stated cutoffs. The more
general length coefficient is 4*257*2=2056. The last usable even
phase is P-6, so the three-column conclusion occurs by J-1 as stated.

## 4. Scope

The even-root theorem covers every qualifying N>=2^28, and the
either-parity theorem covers N>=2^52 under its explicit length
condition. It does not constitute a census below the cutoffs. The
6661-family deduction for exponents k>=5, k=1 modulo four, follows
from N>2^60 and L/N=2220/6661. The separate k=1 archived evidence
is not silently reproduced by this argument.

Extinction by J-1 excludes survival to that endpoint. It does not
prove that a particular earlier local window is unreachable; the
source explicitly retains that distinction. Ordinary reverse-and-add
and unrestricted auxiliary termination remain outside the conclusion.

## 5. Exact bindings

| Source | SHA-256 |
| --- | --- |
| docs/odd-pulse-conductor-refinement.md | b9143f0c4abe35102df9bc31ead7d0b7ea0841a0738b1d13a0a566580b7e504b |
| scripts/validate_odd_pulse_conductor_refinement.py | e280fcf81f6ec5c7f20aae34a914efc30918b5abc86150612dc85982d96a6da1 |
| results/odd_pulse_conductor_refinement.json | 005666ee534a74b6930c5c395db92cfa42d7f20877123e0674d82c3de706dfa9 |
| results/character_pulse_checkpoint_verification.json | 967fba9402a0fd7a2e5f1845a8cd446596677dd1ca221d0acce9765ab70f94a7 |

The report binds twelve prerequisite sources at their exact hashes;
every one was checked. Only this new review was written for this
audit, and the preceding checkpoint remained unchanged.
