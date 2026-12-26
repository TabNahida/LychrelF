# A dyadic sieve for four-half-step returning-core bases

**English** · [简体中文](dyadic-core-base-sieve.zh-CN.md) · [Topic index](topics.md)

The [previous arithmetic progression proof](quotient-outer-family.md)
classifies `b=26 mod128`. This note extends the same exact method to
nine disjoint arithmetic progressions, with no core-width bound.

**Theorem.** The specified four-half-step returning core is impossible
in each of the following base classes:

```text
b = 10 or 14 (mod 32);
b = 22 or 38 (mod 64);
b = 30, 70, 194, or 218 (mod 256).
```

In the additional class `b=26 mod128`, it exists exactly at base 26.
All bases are positive integer bases at least two. In particular, small
members such as 14, 38, 70, and 102 are included in the exclusions;
they are not removed by an asymptotic lower-bound assumption.

Together these classes occupy 30 of the 64 residues `b=2 mod4` modulo
256, with just the positive exception 26. Every other residue remains
unclassified by this sieve. The theorem excludes this return equation,
not every possible Lychrel construction in these bases.

## 1. The equation and previous necessary constraints

Let the fixed-width core map be

```math
F_{b,\ell}(w)=z+R_{\ell+1}(z)+1,\qquad
z=w+bR_\ell(w)+(b-1)-b^\ell,
```

where every intermediate quantity has the required digit width and
`R_j` reverses exactly j digits, including zero padding. We study

```math
F_{b,\ell+1}(F_{b,\ell}(w))=(b-1)b^{\ell+1}+bw.\qquad\text{(1)}
```

The [universal base argument](core-base-arithmetic.md) proves that (1)
requires `b=2 mod4` and `b!=1 mod3`. The four complete initial folded
states are valid throughout `b=2 mod4`. In the order
`(p,t,c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R)`, their coordinate/carry pairs
are

| p | t | Carry bits |
| --- | --- | --- |
| 0 | b-1 | 01100110 |
| b/2 | b-1 | 11100110 |
| (b+2)/4 | (b-2)/2 | 10001110 |
| (b+2)/4 | b/2 | 10011110 |

The new graphs use those initial states over entire dyadic base
progressions, rather than selecting representative numerical bases.

## 2. The finite-domain obstacle and its exact resolution

A symbolic state has two rational affine coordinates and eight bits,
with a domain equal to an arithmetic progression intersected with an
integer interval. Exact transition elimination intersects every digit
inequality and integrality condition. A branch can reduce its domain
to a single base beta, while the two affine formulas continue to change
under further transitions. Different formulas may have exactly the
same values at beta. Treating their literal coefficient triples as
different states can obscure a finite numeric cycle.

On a singleton domain only, replace

```math
p(b),t(b)\quad\text{by}\quad p(\beta),t(\beta).\qquad\text{(2)}
```

These are stored as constant affine functions with the same domain
`{beta}` and the same carry bits. This is exact evaluation, not
rounding or an enlarged interval. All future transition columns and
center conditions are algebraic expressions in b,p,t and the carry
bits. Evaluating first or after a transition gives the same quantities
at beta. Every legal outgoing carry assignment, digit, and acceptance
therefore agrees. Equal evaluated states can be merged soundly.

No finite branch is dropped. Finite nonsingleton domains also remain
in the graph with their exact bounds. This distinction is essential:
merely dropping exceptional small bases would not prove the theorem
as stated.

## 3. Complete graphs and all-width coverage

For each base domain, start all four boundary states and expand all
exact successors until the queue is empty, applying (2) whenever a
target domain is a singleton. A 2,000-state threshold and ten-second
limit are checked between complete source expansions. All nine graphs
close below both limits; no partial frontier is accepted as a proof.

| Base domain | States | Edges | Accepted bases |
| --- | ---: | ---: | --- |
| 10 mod32 | 40 | 40 | none |
| 14 mod32 | 31 | 31 | none |
| 22 mod64 | 56 | 56 | none |
| 38 mod64 | 82 | 91 | none |
| 26 mod128 | 128 | 137 | 26 |
| 30 mod256 | 48 | 48 | none |
| 70 mod256 | 110 | 110 | none |
| 194 mod256 | 88 | 88 | none |
| 218 mod256 | 60 | 60 | none |
| Total | 643 | 661 | 26 |

The complete affine coordinates, exact domains, singleton constants,
all edges, and both center acceptance domains are saved in
`results/dyadic_core_sieve.json`. In particular, the base-26 graph
retains its entire reachable finite exceptional branch. It is larger
than the earlier 48-state graph that restricted the base to at least
154, and agrees with that earlier theorem.

For an odd center the necessary carry equalities are `c_L=c_R` and
`d_L=d_R`; the middle digit is `2t+e_L-b*e_R`, and the final center
equation is

```math
4t-p+2e_L+h_L-b(2e_R+h_R)=0.\qquad\text{(3)}
```

Even centers require the incoming/outgoing carry swaps, equal e and h
center carries, and equality of the low and high core digit on that
edge. All such tests use their exact domains. Every accepted domain
in the nine graphs is precisely `{26}`. The positive word `[6,14,7]`
passes the four original integer half-steps in base 26.

Induction on inward depth covers every actual fixed-base path: its
initial class is present, every carry choice has its exact feasible
domain, and its successor is present or evaluated by the exact identity
(2). Queue exhaustion gives a closed reachable graph. Arbitrarily many
padding steps and cycles are retained, so every core width is covered.
The observed finite graph sizes are not used as a depth-extrapolation
argument.

## 4. A quantitative upper-density consequence

The nine progressions are disjoint. Modulo 256 they occupy respectively
8,8,4,4,2,1,1,1,1 classes, totaling 30. Of the 64 classes allowed by
`b=2 mod4`, only 34 remain, plus the isolated exception base 26.

Combine this with `b!=1 mod3`. Each remaining class modulo 256 has
exactly two permitted lifts modulo 768, by coprimality of 3 and 256.
Thus, if C(X) counts bases at most X admitting (1),

```math
C(X)\le\frac{68}{768}X+O(1)=\frac{17}{192}X+O(1).\qquad\text{(4)}
```

In particular the upper asymptotic density is at most 17/192. No
existence of a natural density, attainment of this bound, or zero-density
claim is made. The previous elementary bound was 1/6; the new residue
theorem removes 30/64 of its compatible dyadic classes, up to finitely
many exceptions. This is a core-only constraint independent of the
separate, stronger density-zero result for the specific outer shells.

## 5. Discovery limits and independent verification

The exploratory finite-domain-cut scan first identified stable rejecting
regions. It stopped expansion at finite domains and saved them for
later analysis; its complete infinite-domain portions alone did not
classify those exceptional bases. The archived discovery source and
records preserve this limitation. A subsequent scan uses the full
singleton evaluation (2), with explicit thresholds. Capped residue
classes give no rejection or acceptance classification.

The certificate is separate from that discovery scan. Its validator
imports neither producer transition engine nor singleton canonicalizer.
A frozen independent Fraction column solver enumerates all 256 carry
assignments at every one of the 643 states: 164,608 assignments in
total. It independently intersects every digit's integrality and range,
evaluates singleton coordinates, reconstructs every full outgoing set,
tests both center parities, and checks reachability of all saved nodes.
It also verifies disjointness, all 68 surviving mod768 classes, and the
original base-26 integer witness. No finite base sample establishes the
unbounded-base theorem.

```bash
python3 scripts/certify_dyadic_core_sieve.py
python3 scripts/validate_dyadic_core_sieve.py
python3 scripts/probe_dyadic_core_sieve.py
python3 -m unittest tests.test_dyadic_core_sieve -v
```

The remaining classes include known accepting bases and many potentially
rejecting ones. The next question is whether a general radial or dyadic
induction explains further surviving classes. Increasing the modulus
alone cannot prove an infinite accepting family or a zero-density law.
