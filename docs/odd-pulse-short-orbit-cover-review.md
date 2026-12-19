# Independent review of the short-orbit cover obstructions

## Verdict

The [cover-attempt note](odd-pulse-short-orbit-cover-attempt.md) correctly
identifies two obstructions to weakened encounter arguments. Its exact
finite-region containment, modulus-seventeen coset, arbitrary-length
avoiding prefixes, and Jacobi exclusion pass independent mathematical
review. They neither prove nor disprove the qualifying extinction claim.

The reviewer read the note and companion, checked every algebraic
endpoint conversion and the uniform shadowing estimate, then compared
the companion's read-only outputs with the saved four-point coset and
150 designated numerator residues at q=2,3,5,10,20. All four source
bindings match. No report was rewritten, no broad scan was performed,
and no raw pulse or historical suite was replayed.

## 1. The finite and limiting regions are distinguished correctly

Substituting m=(N-9)/4 in the C endpoints gives lower numerator
113N+647 and upper numerator 175N-39 over 1024. The A endpoints
are 625N+135 and 687N-551. Subtracting the reversed endpoints from
N gives the two antipodal intervals with their stated ceil and floor
rounding. Every finite lower correction is positive and every upper
correction negative. Thus the finite region divided by N is contained
in the specified closed limiting union; avoiding that larger union is
sufficient for finite avoidance.

Modulo seventeen, <4>={1,4,13,16}, -1 belongs to it, and 3/5=4.
Consequently -3K=3K=5K={3,5,12,14}. Direct rational comparison places
all four normalized values outside the limiting union, with smallest
distance 97/17408. This is a valid obstruction to a claim about all
abstract invariant cosets. The source correctly excludes it from the
actual theorem: P is four rather than two modulo four, N is one rather
than five modulo sixteen, and m is too small for the local theorem.

## 2. The avoiding-prefix family is genuinely unbounded

For N_q=17*4^q+5, q>=2, the first q indices satisfy
`0<a*4^j/N_q<5/68<113/1024` for a=3 or 5. They require no modular
reduction. For j=q+r, 0<=r<=q-2, the exact identity is

    a*4^j/N_q=a*4^r/17-5a*4^r/(17N_q).

The fractional part of the first term is one of the four coset points.
The subtracted error is below 25/4624, which is below 97/17408 because
435200<448528. It is also less than 3/17, so taking fractional parts
does not cross zero. This proves avoidance for every index through
2q-2, uniformly in q, rather than by extrapolating the five controls.
Antipodal symmetry also covers the negative numerator -3. The length
2q-1 is unbounded, although it is not asserted to be an entire period.

## 3. The root membership fails for every family member

The congruences N_q=1 modulo twelve and N_q=2 or 3 modulo five give
Jacobi symbols (3/N_q)=1 and (5/N_q)=-1. These character formulae
hold for composite odd denominators as well. Since 5 is invertible,
the symbol of 3/5 is -1. Every element of <4> is a unit square and
has symbol +1, so 3/5 is absent from <4> for every q>=2.

This proves that the two long avoiding numerator prefixes belong to
different cosets. The family has the desired modulus congruence and
local size, but lacks actual odd-root membership. Conversely the small
limiting coset has membership and lacks the required period parity.
Neither example combines all target hypotheses. The review therefore
approves the stated failed-route conclusions without extending them
to qualifying pulse survival or to ordinary Lychrel existence.

## 4. Exact reviewed bindings

| Source | SHA-256 |
| --- | --- |
| docs/odd-pulse-short-orbit-cover-attempt.md | 13eb16fdbfe7c353e750083e04c2762707764ba445c5eb5e21f6421b31ae76c9 |
| scripts/odd-pulse-short-orbit-cover-controls.py | 33a6e5c7cf616fbc8273e93f586426187d3b724d08eab8c23985394e665feeab |
| results/odd-pulse-short-orbit-cover-controls.json | b20eda368dc85f104517846c3ad5d467c57e9dabac0780cbfb5abcaaa0db05b2 |
| results/character_pulse_checkpoint_verification.json | 967fba9402a0fd7a2e5f1845a8cd446596677dd1ca221d0acce9765ab70f94a7 |

The examined proof, script, report, and all inherited sources remain
unchanged. Only this new review is written by the reviewer.
