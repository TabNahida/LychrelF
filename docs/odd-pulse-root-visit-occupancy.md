# What the mandatory root visit does to pulse occupancy

This short lemma combines the root-arithmetic orbit condition with the exact
[boundary-free occupancy atlas](odd-pulse-extinction-atlas.md). It identifies an obstruction to turning root
membership alone into a one-column extinction argument. It does not assert
that an arbitrary occupancy is reachable from the critical pulse seed.

Use the [root-arithmetic cocycle](odd-pulse-root-arithmetic-cocycle.md) notation.
Let b=2m+1, N=4m+9, and g=-2 in the qualifying positive two-critical
valuation-two setting. In particular N>=117, L=ord_N(g)=4 modulo eight,
P=L/2 is even, g^P=-1, and J=P-2. Critical A has coordinate -3/4 and the
Q root has coordinate R=5/2. All fractions here are modular fractions;
their power-of-two denominators are units modulo N. If relative phase t
is a root visit, then

    3*g^t = -10 modulo N.

For odd t=2j+1 this is 3*4^j=5. For even t=2j it is 3*4^j=-10; because
-1 belongs to K=<4>, this is the alternative that the K orbit of 3 contains
10. Thus the two mutually exclusive small-numerator alternatives determine
the parity of a root visit:

    5 in 3K  => every root visit has odd relative phase;
    10 in 3K => every root visit has even relative phase.

## A signed root visit is guaranteed inside the usable interval

Root membership puts both R and -R on the critical reference orbit. Each
occurs exactly once per length-L cycle, because the critical coordinate is
a unit and has orbit length L. Their phases differ by P. Neither coordinate
is the critical starting coordinate or its antipode: equality would require
N to divide 7 or 13. Consequently exactly one of the two signed root visits
has a representative phase strictly between zero and P.

That representative cannot be in the first two or last two positions of
this open half-cycle. The following table gives the reference coordinate
and the possible nonzero integers that N would have to divide if the
coordinate equalled R or -R. Clearing the displayed power-of-two
denominator gives each entry directly.

| Relative phase | Reference coordinate | Possible divisibility obstructions |
| --- | --- | --- |
| 0 | -3/4 | 7, 13 |
| 1 | 3/2 | 2, 8 |
| 2 | -3 | 1, 11 |
| P-2 | 3/16 | 37, 43 |
| P-1 | -3/8 | 17, 23 |
| P | 3/4 | 7, 13 |

For the last three coordinates use g^P=-1. Every obstruction is at most
43 and nonzero, whereas N>=117. None is divisible by N. Therefore exactly
one signed root visit occurs in the guaranteed usable interval

    3 <= t <= P-3 = J-1.

Since P is even, R and -R have the same relative phase parity. The 5 versus
10 alternative above thus determines the parity of this guaranteed signed
visit as well. This removes the location issue for a signed-root argument;
it does not determine the outer pulse occupancy at the visit.

## Exact occupancy at the root

At the Q root the ordinary reference is (c,d,r)=(0,0,1). Its successor is
(0,1,2m-3), by the exact reference recurrence. Substitution in the two
phase-dependent output formulas gives

    C=3m-1 at an even root visit,
    C=m-2  at an odd root visit.

Let q be the common scalar residue, 1<=q<=m-1, while the tail remains
nonempty and boundary-free. For 1<=q<=m-3, the atlas label is d in the
even case and b in the odd case. Indeed C-q>=2m+2 in the first case,
and C-q>=1 in the second. Therefore the exact one-column occupancies are

| Root-visit phase | L | U | F |
| --- | --- | --- | --- |
| even | empty | U | U |
| odd | F | L | F |

For q=m-2 or m-1 a first boundary is reached for every source occupancy.
The shared differences and target boundary values are

| Parity | q | C-q | Boundary target |
| --- | ---: | ---: | ---: |
| even | m-2 | 2m+1 | -1 |
| even | m-1 | 2m | 2m |
| odd | m-2 | 0 | 0 |
| odd | m-1 | -1 | b |

These tables cover every nonzero residue. In particular an odd-phase root
visit cannot itself force empty occupancy in one column; an even-phase
root visit does so only when the incoming occupancy is L and q<=m-3.
This remains a conditional statement about the incoming exact frontier:
the arithmetic membership condition supplies the reference visit, but
it does not yet select the incoming occupancy or control q.

## Exact occupancy at the complemented root

The reference at -R is (c,d,r)=(1,1,2m-1), with successor (1,0,3).
Its constants are C=1 at an even phase and C=2m+2 at an odd phase.
Equivalently complementation sends C to 3m-C, q to m-q, L to U, and
U to L, while fixing F and empty. For 3<=q<=m-1 the complemented labels
are a at an even visit and c at an odd visit. The exact table is

| Complemented-root phase | L | U | F |
| --- | --- | --- | --- |
| even | L | empty | L |
| odd | U | F | F |

The remaining residues q=1,2 cause a first boundary for every occupancy:

| Parity | q | C-q | Boundary target |
| --- | ---: | ---: | ---: |
| even | 1 | 0 | 0 |
| even | 2 | -1 | b |
| odd | 1 | 2m+1 | -1 |
| odd | 2 | 2m | 2m |

Thus the guaranteed visit is not automatically a fatal column. In the
odd-parity alternative neither sign can kill any incoming nonempty
occupancy in one column. In the even-parity alternative the Q sign kills
L, while the complemented sign kills U, subject to their displayed
non-boundary residue ranges. These are exact conditional transition
statements, not claims that every listed incoming state is reachable.

The remaining gap is the correlation between the guaranteed visit's sign,
phase, residue, and occupied levels accumulated from the critical seed.
Root membership and antipodal symmetry provide a signed visit before J;
they do not yet supply that correlation. Furthermore these occupancy
tables assume no earlier outer boundary contact. A uniform argument must
either control such contacts or use the complete raw relation after one.
A longer-window argument may still force extinction; it is not excluded
by these one-column tables.

The original uncomplemented-root formulas were checked against the exact four-label classifier for
odd m from 27 through 999 and every nonzero residue (498,688 parity/residue
cases). This bounded check is a regression control; the all-m argument is
the direct inequalities and atlas transition table above. The complemented
formulas follow algebraically by the exact complement symmetry; the signed
visit location follows from the six displayed modular comparisons. Neither
extension requires a new scan.

The bounded check can be reproduced from the repository root:

```sh
python3 -B - <<'PY'
from lychrelf.odd_pulse_extinction_atlas import classify_constant
count = 0
for m in range(27, 1000, 2):
    for q in range(1, m):
        for parity in (0, 1):
            constant = 3*m-1 if parity == 0 else m-2
            expected = ('d' if parity == 0 else 'b') if q <= m-3 else 'B'
            assert classify_constant(m, q, constant) == expected
            count += 1
assert count == 498688
print(count)
PY
```
