# Independent review of the dyadic returning-core sieve

No conceptual defect was found in the exact singleton evaluation,
closed-graph argument, or density quantifiers of
[the dyadic sieve](dyadic-core-base-sieve.md). The owner sources and
artifacts remain unchanged. The review report binds the reviewed bytes
and records separate numeric controls for all finite exceptional states.

## 1. Singleton evaluation is an exact state quotient

Each base domain denotes an arithmetic progression intersected with
an integer interval. Its bounds are tightened to actual members of
the progression; equality of those bounds therefore denotes precisely
one base beta. Replacing an affine coordinate by its value at beta
preserves every digit value, every integrality predicate, every carry
equation, and both center conditions at that base. The replacement
retains the entire domain `{beta}` and all carry bits.

This equivalence persists under every subsequent edge because the
column equations use only the current coordinates, the base, and
the carry bits. Equal evaluated states with equal singleton domains
have equal future behavior. No symbolic formula outside beta needs
to agree. Conversely, states at different singleton bases cannot merge
because their domains remain part of the key. Nonsingleton domains
are never subjected to this replacement, including finite domains
containing more than one admissible base.

The scalar controls independently enumerate all 256 next-carry choices
at every saved singleton state, without importing either symbolic
engine or the existing Fraction validator. They reconstruct the exact
numeric digits, successor states, odd centers, and even centers. They
also evaluate every incoming edge to a singleton target at its base,
including edges from nonsingleton sources. Thus the exceptional
branches are checked directly, not merely retained in aggregate counts.

## 2. Graph closure supplies the unbounded-width quantifier

All four complete boundary states are included throughout each initial
progression, beginning at its least valid positive base. Every edge
narrows the source domain by exact digit bounds and integrality; it
does not enlarge it. Retaining the domain in the node key prevents an
incompatible prefix from being joined to a suffix at a different base.
In particular, canonicalization at a singleton cannot make that domain
infinite again.

Induction on inward depth maps every actual path to a saved state.
Exhausting the queue after complete source expansions proves closure
under all future steps. The number of states is not a maximum depth:
cycles are allowed and account for arbitrarily long words. Conversely,
all saved nodes are reachable from the boundary states, as checked by
the independent full-graph validator. Odd acceptance is tested at every
state and even acceptance on every appropriate edge, so neither parity
is omitted at any depth.

The state and time thresholds cause an explicit incomplete status,
which the validator rejects. They are not pruning rules used inside
a claimed complete graph. The nine certified graphs have no pending
sources. Their only accepted base is 26; its explicit integer core
also proves existence. This is a classification of the specified core
equation on those nine progressions, not of every possible Lychrel
construction.

## 3. The density statement is an upper bound only

The nine disjoint progressions occupy 30 of the 64 residues congruent
to two modulo four, when all are lifted modulo 256. Removing them
leaves 34 classes and the single base-26 exception. Coprimality with
three gives exactly two lifts of each remaining class satisfying
`b != 1 mod 3`, hence 68 classes modulo 768.

Therefore the set of accepting bases is contained in those 68
progressions together with `{26}`. For every real X >= 0, the simple
explicit estimate `C(X) <= 68*floor(X/768)+69` is valid; the stated
`C(X) <= (17/192)X+O(1)` and upper asymptotic density bound follow.
The finite exception has no effect on the density. No reverse inclusion,
natural-density existence, attainment, or zero-density conclusion follows
from this containment, and none is claimed in the owner document.

## 4. Review controls and their limits

```bash
python3 scripts/review_dyadic_core_sieve.py
```

The companion checks all 227 singleton states across bases
`10,14,22,26,38,70,102`, enumerating 58,112 numeric carry assignments.
It also checks every edge entering those states, the original base-26
return, progression disjointness, and all 68 surviving modulo-768
classes. These focused independent numeric controls supplement the
owner validator's complete 164,608 symbolic carry assignments; they
do not replace that all-base verification. The full owner validator
and its artifact writer are not rerun by this review.
