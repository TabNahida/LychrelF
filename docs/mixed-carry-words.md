# Mixed simple-cycle words in the frozen carry catalogue

**English** · [简体中文](mixed-carry-words.zh-CN.md) · [Topic index](topics.md)

## Result and limits

Fix one insertion position on one of the 180 accepted paths in the frozen
width-15 carry catalogue, retaining its original prefix, suffix, and
center parity. At that vertex, choose a word of two through seven simple
directed cycles from the catalogue. Traverse each chosen cycle once, in
the specified order. If the word uses at least two distinct cycles, it
does not produce an accepting core in any integer base.

The calculation keeps the base symbolic throughout. It uses the necessary
class `b = 2 mod 4` from the
[universal core restriction](parametric-core-base-classification.md), with
no upper base cutoff. Every complete layer is independently reconstructed
from exact rational arithmetic and interval/congruence constraints.

This changes the language beyond the
[completed single-cycle catalogue](complete-carry-pumping-catalogue.md):
arbitrary mixtures, returns to earlier cycle choices, and adjacent repeated
cycles are included, provided the total number of traversals is at most
seven and at least two different cycles occur. The result does not exclude
longer mixed words, closed excursions containing nested cycles at other
vertices, insertions at multiple vertices, different prefixes or suffixes,
or a different return architecture. It supplies no new accepting base and
no Lychrel existence theorem.

The maximum simple-cycle length is 32 carry edges. The theorem therefore
includes selected changed carry paths with potential core width up to
`15 + 2*7*32 = 463`. It is not a classification of all cores through that
width: only the explicitly defined insertion language is covered.

## Why this was the next experiment

The preceding theorem classifies every nonnegative repetition count for
245,322 templates formed by repeating one fixed simple cycle. It cannot
rule out a word such as `C_i C_j`, `C_i C_j C_i`, or `C_i^2 C_j^3` when
`i != j`. A carry graph can have distinct cycles through the same vertex,
and a general closed walk need not be a power of one of them.

The order matters even at the level of formal affine state maps. Let A
be the self-loop at `00110011` and B the six-edge cycle used in the
explicit example below. Applying A then B and B then A has the same
linear part in `(p,t)`, but their difference is the nonzero translation

```math
(p_{AB}-p_{BA},t_{AB}-t_{BA})=
\left(\frac{8924b-32339}{16384},
      \frac{1228b-27583}{8192}\right).
```

The two coordinates cannot vanish simultaneously for any real b because
`8924*27583-1228*32339 = 206438400 != 0`. This exact identity shows why
the former single-cycle result cannot be extended merely by counting
total inserted edges or ignoring cycle order. It concerns formal affine
maps; it does not assert that both orders are digit-feasible from a
common input. The certificate records all four maps, and the independent
validator reconstructs their free-coordinate coefficients separately.

The first reconnaissance found 1,116 distinct prefix/suffix/parity anchors,
441 distinct prefixes, 73 carry vertices, 132 graph edges, and 1,024 simple
cycles. At an anchor with k rooted cycles there are `k*(k-1)` ordered
two-distinct-cycle words. Summing over the anchors gives **151,060,016**
templates. The exact first-cycle constraints prune nearly all of them:
only 278 prefix/cycle pairs remain feasible, of which 200 have unbounded
base domains and 78 have finite domains. Only 158,741 second-cycle walk
queries remain before caching shared symbolic states and word prefixes.

All 127 feasible genuinely mixed two-cycle prefixes have unbounded base
progressions; each fails after imposing its frozen suffix and center
condition. This failed attempt is useful evidence about the precise mixed
language, but neither unbounded prefix domains nor their smallest members
are accepting bases. No finite base sampling is used to reject them.

## Exact transition and base-domain calculation

The symbolic state consists of two rational affine digits p and t,
together with eight carry bits

```math
(c_l,c_r,d_l,d_r,e_l,e_r,h_l,h_r).
```

For a specified next carry tuple
`(c'_l,c'_r,d'_l,d'_r,e'_l,e'_r,h'_l,h'_r)`, first compute

```math
s_y=p-h_l+bh'_l,\qquad v=s_y+h'_r-bh_r,
```

where v is the new high core digit. The new low core digit is

```math
u=\frac{s_y-4v-2t+
 b(2c'_l+2c_r+2d'_l+e'_l+e_r)
 -2c_l-2c'_r-2d_l-e_l-e'_r}{4}.
```

The intermediate digits are then

```math
\begin{aligned}
z_l&=u+v+c_l-bc'_l,&z_r&=u+v+c'_r-bc_r,\\
f_l&=z_l+z_r+d_l-bd'_l,&f_r&=z_l+z_r+d'_r-bd_r,\\
y_l&=f_l+t+e_l-be'_l,&y_r&=f_l+t+e'_r-be_r.
\end{aligned}
```

Every displayed digit must be integral and lie in `[0,b-1]`. The next
state is `(u,f_r,next carries)`. The independent checker also verifies
the defining identities `y_l+y_r+h_l-bh'_l=p` and
`y_l+y_r+h'_r-bh_r=v`.

Every maintained base domain is an integer interval intersected with an
arithmetic progression. An affine digit inequality gives an exact rational
bound, rounded in the necessary direction. Integrality gives a linear
congruence. Intersecting a progression `b=r mod M` with
`a*b+c=0 mod d` reduces to solving

```math
aM k\equiv-(ar+c)\pmod d.
```

If `gcd(aM,d)` does not divide the right side, the domain is empty.
Otherwise modular inversion gives the exact refined progression. Empty
domains cannot become nonempty after adding further constraints. This
justifies pruning an entire continuation subtree at its first failed
edge, irrespective of the later cycle choices or suffix.

Crucially, a frozen accepted path is used to choose the *carry prefix*,
not to constrain the new base to its original accepting base. Each prefix
is recomputed from the universal starting domain `b >= 2, b = 2 mod 4`.
Its original center constraint is postponed until after the mixed
insertion and unchanged suffix. Reusing the source path's singleton
accepted base at the prefix would incorrectly preclude new bases.

For an odd center the final carry state must have `c_l=c_r,d_l=d_r`.
The middle digit `2t+e_l-be_r` must be a digit and the exact equation is

```math
4t-p+2e_l+h_l-b(2e_r+h_r)=0.
```

For an even center, the final edge must meet the reversed boundary-carry
conditions and have equal low and high core digits. Accordingly, the
last edge is always retained inside the fixed suffix for even parity.
This avoids accidentally replacing an edge-dependent acceptance test
with a test on its final carry bits alone.

## Coverage of the finite mixed language

Each simple directed cycle is enumerated from its lexicographically least
vertex, with no repeated internal vertices. This lists each cycle once.
For an insertion vertex v on that cycle, rotate its edge sequence to
start at v and return to v. Thus every cycle symbol has an unambiguous
rooted traversal. Self-loops are allowed.

For a fixed prefix, layer zero contains its exact symbolic state/domain.
To form layer d, append every rooted simple cycle to every feasible word
in layer `d-1`, propagating the exact domain along all its edges. Retain
every nonempty result, including words that still use only one cycle:
those can acquire a different cycle in a later layer. Test the frozen
suffix for each resulting word with at least two distinct symbols.

Induction proves completeness. Every length-d word has a unique length-
`d-1` predecessor and last cycle. If its predecessor was pruned, its
domain was already empty and no continuation can accept. Otherwise every
edge of its last cycle is tested, and the full suffix is tested whenever
the word is mixed. The cycle-language frontier is not restricted to words
that were accepted at any earlier layer.

At an anchor with k cycles, exactly k of the `k^d` length-d words are pure
powers. The exact formal mixed-template count is therefore

```math
T_d=\sum_{\text{anchors}}(k^d-k).
```

These counts concern construction templates. They do not count distinct
integers, distinct accepting paths, or distinct base candidates.

The feasible prefix-word counts at successive depths are:

| Cycle traversals | All feasible prefix words | Feasible mixed prefix words |
| ---: | ---: | ---: |
| 1 | 278 | 0 |
| 2 | 244 | 127 |
| 3 | 284 | 180 |
| 4 | 423 | 342 |
| 5 | 654 | 573 |
| 6 | 1,108 | 1,027 |
| 7 | 2,187 | 2,106 |

No mixed word in any completed layer accepts. The surviving mixed
prefixes are recorded with their exact affine digits and unbounded or
finite domains, so the failure does not discard the unfinished research
frontier. The result is a finite-language all-base obstruction, not an
all-word theorem extrapolated from these counts.

Across the seven completed layers, the exact count of formal mixed
templates excluded is `40,964,258,975,581,556,308,482`. The compressed
calculation reconstructs only 5,178 feasible prefix-word records and
performs 4,592 mixed suffix checks, because failed prefixes remove whole
subtrees. All 44,927 distinct edge queries are independently recomputed:
28,174 have nonempty output domains and 16,753 have empty domains.

## A concrete mixed-prefix failure

One short example uses source row 121, insertion depth four, at vertex
`00110011`. Its fixed carry prefix is

```text
11100110, 11001000, 10010001, 00110011, 00110011.
```

Insert the self-loop `00110011`, then the distinct six-edge cycle whose
successive targets are

```text
00110110, 00111100, 00101101, 00011110, 00111001, 00110011.
```

The mixed prefix is legal exactly on the unbounded progression

```math
b\equiv7,848,530\pmod{8,388,608},\qquad b\ge7,848,530.
```

Its returned affine state is

```math
p=\frac{2,694,645b-4,342,394}{8,388,608},\qquad
t=\frac{1,209,513b-10,514,466}{4,194,304}.
```

The frozen suffix `00110110,00111101` reaches the odd center equation

```math
\frac{-40,183,421b-114,553,334}{134,217,728}=0.
```

Its left side is strictly negative for every positive base, so this
mixed prefix cannot accept. This gives an explicit example of why a
large unbounded legal-prefix progression is not an existence result.
Other saved words are rejected either earlier by a digit/carry constraint
or by their own exact center-domain intersection; the example is not
assumed representative enough to prove the whole catalogue.

## Resource boundary and independent checks

The declared search has a maximum of eight cycle traversals, a
2,000-feasible-word limit for starting a further layer, and a
50,000-distinct-edge-query limit for starting a further layer. Limits are
checked after each complete layer. The seventh layer completed with
2,187 feasible words, so the eighth layer was not started. No partial
eighth layer contributes to the result. The edge query count remains
below its separate limit.

The compressed audit saves every distinct symbolic edge query, every
complete feasible frontier, every mixed suffix outcome, and the
zero-insertion positive controls for all 1,116 anchors. The validator:

- Reconstructs the carry graph and all simple cycles using a separate
  iterative enumeration.
- Recomputes every edge with independent Fraction arithmetic and exact
  domain intersection, including failed domains.
- Reconstructs every feasible word in all completed layers, comparing
  full state/domain records rather than counts alone.
- Recomputes the odd/even center test for every tested mixed suffix.
- Verifies the exact stopping condition, all source hashes, and that
  every required edge query is present and every saved query is used.

The scalar arithmetic checker is reused from the earlier independent
base-2906 validation; no producer transition, production affine/domain
class, or producer cycle-enumeration routine is imported by the new
validator. Corruption controls reject changed output digits, changed
base domains, and a missing simple cycle.

```bash
python3 scripts/probe_mixed_carry_words.py
python3 scripts/validate_mixed_carry_words.py
python3 -m unittest tests.test_mixed_carry_words
```

The new artifacts are `results/mixed_carry_words.json`,
`results/mixed_carry_words_audit.json.gz`, and
`results/mixed_carry_words_validation.json`. All prior evidence remains
unchanged. A next argument would need to control arbitrary mixed-word
length, characterize the surviving progressions structurally, or change
the suffix/return architecture. The present failure does not justify
raising a repetition cap and claiming a universal exclusion.
