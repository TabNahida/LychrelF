# Exact recovery images and tighter consecutive-return bounds

**English** · [简体中文](binary-recovery-image.zh-CN.md) · [Topic index](topics.md)

## 1. Results and scope

Every completed visible binary return ends with the same four partial
middle operations

```text
S = L0 R1 Z0 F0.
```

The exact image `J = S(all finite fixed-width middles)` is a regular
language with a **448-state minimal partial DFA**. Its finite-center
conditions are included. A completed return output must belong to J,
regardless of how many finite waiting loops preceded recovery.

Combining J with the three zero guards proved in the
[backward-padding package](binary-backward-padding.md) gives:

* At most **seven consecutive visible returns with zero waiting loops**.
* At most **51 consecutive visible returns with each waiting count in
  `{0,1}`**.

These replace the safe upper bounds nine and 57 in the frozen
[guarded-return package](binary-guarded-return-bounds.md). Attainment is
not asserted. All compatible high carries remain allowed, and no
palindrome condition is assumed. Consequently every block of 52
completed visible returns contains a waiting count at least two.

The `{0,1,2}` and `{0,1,2,3}` graphs remain incomplete at the unchanged
1,000-admitted-candidate cap. No arbitrary-gap infinite-return exclusion
or new Lychrel orbit follows. The exact image language is a reusable
necessary condition for actual completed returns, not their complete
characterization.

## 2. Fixed-width recovery and the modular constraint

Let `R_n(x)` reverse exactly n digits, retaining leading zeroes, and
let `T_alpha(x) = x + R_n(x) + alpha`. Each row below uses its current
input width n:

| Row | Domain | Output value | Output width |
| --- | --- | --- | --- |
| L0 | `T_0 >= 2^n` | `T_0 - 2^n` | n |
| R1 | `T_1 >= 2^n` | `T_1 - 2^n` | n+1 |
| Z0 | `T_0 < 2^n` | `T_0` | n |
| F0 | All inputs | `T_0` | n+1 |

The new high digit of R1 is zero; the new high digit of F0 is the actual
carry. S increases recorded width by exactly two. Its domain may be
smaller than all finite words, and all domain tests are retained.

Every output of S is divisible by three. Since `2 = -1 (mod 3)`,

```math
R_n(x)\equiv(-1)^{n-1}x\pmod3. \qquad\text{(1)}
```

Write y for the output of L0, still at width n, and
`z = y + R_n(y) + 1 - 2^n` for the output of R1, now at width n+1.
If n is even, (1) gives `z = 0 (mod 3)`. At the odd width n+1, both
subsequent additions multiply its residue by two, so it remains zero.
If n is odd, n+1 is even, and the Z0 sum is divisible by three directly
by (1); the F0 sum at the same even input width is also divisible by
three. This proves the claim in both cases.

The independent validator also checks this for the entire regular
language, without a width cutoff. For a pair prefix of depth r, store
the hypothetical residues for an even and an odd final width:

```math
e=\sum_{i<r}(-1)^i(a_i-z_i),\qquad
o=\sum_{i<r}(-1)^i(a_i+z_i)\pmod3. \qquad\text{(2)}
```

An empty center accepts only when e is zero; an odd center bit c
accepts only when `o+(-1)^r c` is zero. Exhausting the product of these
residue states with J checks every possible finite center.

After any completed visible return, the three zero guards also imply
divisibility by eight, hence by 24. This modular condition does not
replace J. The width-ten word `0001001000` has value 72, three guards,
and is divisible by 24, but is not in J. More strongly, its outer
five-bit pair `(low,high)=(8,2)` has no finite central completion in J.
The validator checks this rejected pair prefix explicitly.

## 3. Exact finite output languages

Encode an n-bit middle from both ends inward. Each paired symbol is
`a + 2z`, where a is the low digit and z is the high digit. Finish with
symbol 4 for an empty center, 5 for a zero center, or 6 for a one
center. Thus leading zeroes, width parity, and the empty middle are
all represented explicitly. The universal language is
`{0,1,2,3}* {4,5,6}`.

To image a DFA under one reverse/add row, a transducer state stores
the input DFA state q, low incoming carry c, high outgoing carry d,
and one high output digit k when the operation grows the width.
For an input pair `(a,z)`, low arithmetic gives

```math
\ell=(a+z+c)\bmod2,\qquad c'=\lfloor(a+z+c)/2\rfloor. \qquad\text{(3)}
```

Choose the inward high carry `d'` in `{0,1}` and require

```math
h=a+z+d'-2d\in\{0,1\}. \qquad\text{(4)}
```

For a fixed-width row the emitted pair is `(ell,h)`. For a growing
row it is `(ell,k)`, and h becomes the next memory digit. Initially
`c=alpha`; the high carry is one for L/R, zero for Z/P, and either
value for F. The initial memory is zero for R, one for P, and the
selected actual high carry for F.

At a finite input center of width t in `{0,1}` and value x, require

```math
\lfloor(2x+c)/2^t\rfloor=d. \qquad\text{(5)}
```

The low t bits of this sum, followed by memory k for a growing row,
are the entire output center. For t=1 and a growing row this is a
pair followed by an explicit empty-center terminator. These center
checks are essential: a radial path with no compatible finite center
is not an accepted image word.

Starting with the universal finite language, the exact stage sizes are:

| Image row | NFA states | Nonempty subset states | Minimal DFA states |
| --- | ---: | ---: | ---: |
| L0 | 6 | 5 | 5 |
| R1 | 30 | 47 | 47 |
| Z0 | 142 | 1180 | 108 |
| F0 | 446 | 3323 | 448 |

The producer uses the frozen image construction. The independent
validator reconstructs each NFA by solving for inward carries from
output digits, then exhausts its subset/DFA equivalence product over
all seven symbols. It also verifies minimality, reachability, and
absence of an explicit dead state. Thus every nonrejecting DFA state
has a finite accepting continuation. The 100,000-state automaton cap
is unchanged and is not approached in these four images.

## 4. Why image-prefix pruning is sound

At inward radius r, retain a middle's low and high r-bit blocks `(u,v)`.
For an actual middle of width at least `2r`, the known radial symbols
are

```math
\sigma_i=((u\mathbin{\mathrm{div}}2^i)\bmod2)
 +2((v\mathbin{\mathrm{div}}2^{r-1-i})\bmod2),\quad 0\le i<r. \qquad\text{(6)}
```

Read (6) in J. If a transition rejects, no choice of the remaining
finite center can produce a word in J, so this boundary cannot follow
a completed return. If it does not reject, some finite completion
exists because the DFA is trimmed. That completion need not have the
width or interior needed by a particular return edge. Only the
necessary implication is used.

All boundaries after the first completed return lie in

```math
K=J\cap\{000\,V\,000:V\text{ is a finite binary word}\}. \qquad\text{(7)}
```

The first three inward layers therefore allow only `(0,0)`. Thereafter,
each retained parent boundary lifts to

```math
(u+a2^{r-1},2v+z),\qquad a,z\in\{0,1\}. \qquad\text{(8)}
```

Reject lifts that fail (6). Among the admitted vertices, retain exactly
the complete flexible-return edges whose parent projections are
internal edges of a cyclic parent component. All transient edges in
each admitted graph are retained for finite path accounting. Every
actual sufficiently wide path in K survives this construction.

The per-layer cap remains 1,000 **admitted** candidate states. The DFA
filter is applied before this cap; raw lifts and admitted counts are
recorded separately. More than 1,000 raw bit-pair combinations can be
inspected without constructing an over-budget return graph. This
distinction matters in the incomplete gap-two probe below.

For path bounds, use the frozen component-specific calculation. A
child component D has one parent p(D). Its parent's internal cost is
the maximum child distance among D with that parent, or zero if none
exist. Along the parent condensation DAG,

```math
d(C)=c(C)+\max\bigl(\{0\}\cup\{d(P)+1:P\to C\}\bigr). \qquad\text{(9)}
```

At the last layer the recurrent core is empty, so internal costs are
zero. Backward induction through (9) bounds all finite paths, including
transient transitions. No relaxed cycle is treated as an actual orbit.

## 5. Complete graphs and the constants seven and 51

The zero-gap graph closes at radius nine:

| r | Raw lifts | Admitted | Edges | Retained |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 | 1 |
| 2 | 1 | 1 | 1 | 1 |
| 3 | 1 | 1 | 1 | 1 |
| 4 | 4 | 4 | 12 | 3 |
| 5 | 12 | 6 | 18 | 3 |
| 6 | 12 | 6 | 36 | 6 |
| 7 | 24 | 12 | 78 | 9 |
| 8 | 36 | 20 | 60 | 5 |
| 9 | 20 | 6 | 0 | 0 |

Its supported path bound is six when the initial middle lies in K
and has width at least 18. The frozen exhaustive width-zero-through-ten
lemma shows that a zero-gap return must start at width at least 11.
Its output therefore has width at least 27 and lies in K. At most six
subsequent zero-gap returns remain, giving `1+6=7`.

The `{0,1}` graph closes at radius 21:

| r | Raw lifts | Admitted | Edges | Retained |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 | 1 |
| 2 | 1 | 1 | 1 | 1 |
| 3 | 1 | 1 | 1 | 1 |
| 4 | 4 | 4 | 16 | 4 |
| 5 | 16 | 9 | 54 | 6 |
| 6 | 24 | 12 | 72 | 6 |
| 7 | 24 | 12 | 132 | 11 |
| 8 | 44 | 23 | 440 | 20 |
| 9 | 80 | 46 | 1802 | 39 |
| 10 | 156 | 88 | 5529 | 77 |
| 11 | 308 | 177 | 10787 | 111 |
| 12 | 444 | 257 | 14432 | 127 |
| 13 | 508 | 299 | 11570 | 91 |
| 14 | 364 | 215 | 4592 | 61 |
| 15 | 244 | 138 | 2536 | 60 |
| 16 | 240 | 143 | 2420 | 64 |
| 17 | 256 | 158 | 2182 | 34 |
| 18 | 136 | 86 | 554 | 6 |
| 19 | 24 | 18 | 72 | 5 |
| 20 | 20 | 16 | 11 | 1 |
| 21 | 4 | 2 | 0 | 0 |

The supported path bound is 49 at initial middle width at least 42.
If an initial width is at least 11, two returns increase it to at
least 43. For smaller widths, the frozen lemma allows only initial
width nine and gap one, at middles 28, 52, 88, and 112; two returns
then give width at least `9+17+16=42`. After those two returns the
middle is in K. Thus `2+49=51` holds at every initial width.

The previous guarded graphs closed at the same radii. The new image
restriction supplies the improvement without extending either radius
budget. The complete certificate stores every candidate, image-DFA
state, edge, component, projection parent, cost, and distance.

## 6. Incomplete extensions and other attempted reductions

The broader gap sets are computed with the same requested 21-layer
limit and 1,000-admitted-candidate cap:

| Allowed gaps | Last radius | Admitted | Edges | Retained | Next raw lifts | Next admitted |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `{0,1,2}` | 13 | 801 | 110735 | 460 | 1840 | 1125 |
| `{0,1,2,3}` | 12 | 585 | 132830 | 410 | 1640 | 1004 |

All reached layers are complete and independently checked. The next
layer is not constructed, and no path bound is emitted. In particular,
being only four candidates above a budget is not a proof of closure.

A discovery variant additionally enforced the proved guarded-prefix
carry 17 equal to one. It left both successful bounds unchanged at
six and 49. Its broader frontiers remained incomplete: 1,114 admitted
states at radius 14 for `{0,1,2}`, and 1,004 at radius 13 for
`{0,1,2,3}`. This variant is not used in the certified graphs; the
final proof retains every compatible carry.

A second attempted strengthening computed the exact domain of the
entire twenty-row prefix by taking preimages of the universal finite
language in reverse operation order. The completed stages were:

| Backward stage | Inverted row | Product NFA | Subsets | Reduced DFA |
| ---: | --- | ---: | ---: | ---: |
| 0 | P1 | 9 | 6 | 3 |
| 1 | L1 | 9 | 9 | 8 |
| 2 | F0 | 23 | 15 | 12 |
| 3 | L1 | 33 | 46 | 41 |
| 4 | F1 | 190 | 140 | 114 |
| 5 | L1 | 273 | 455 | 423 |
| 6 | F1 | 1817 | 1371 | 1092 |
| 7 | L1 | 2931 | 5334 | 4893 |
| 8 | F1 | 18445 | 14247 | 11228 |
| 9 | F1 | 52704 | 44816 | 34874 |

Stage ten, another F1, exceeded the existing product-state cap at
100,001 states before determinization. This route remains incomplete;
no exact full-prefix domain was obtained or used. These two discovery
diagnostics are recorded to distinguish unsuccessful strengthening
attempts from the independently certified main result.

Large zero padding alone also does not force the next prefix to exit.
The frozen actual control `(middle,width)=(3423744,30)` has eight zero
guards yet completes another return after ten waits. Its output is
`(230879794281984,56)`. The reusable restriction is membership in the
exact recovery image, not an unproved monotonicity claim about guards.

## 7. Independent validation and preservation

The validator imports no new producer arithmetic. Beyond the exact
image-language equivalence, it reconstructs every graph edge by
ordinary addition on full exterior-plus-middle boundary blocks using
the frozen independent arithmetic checker. The gap-two and gap-three
exterior words are the verified twenty-step prefix, repeated verified
two-step waiting loop, and verified four-step recovery. All SCCs and
condensation ranks are checked with forward/reverse reachability.
Parent-specific path costs are independently recomputed with incoming
edges rather than the producer's outgoing-edge propagation.

Exhaustive finite controls compare the exact output set of S for every
source width zero through ten with all DFA words of the corresponding
output widths. These bounded controls supplement the all-width
language equivalence. The unchanged 4,094 full-integer initial-width
attempts are replayed for the all-width constants. Mutation tests reject
lost center acceptance, missing edges, wrong image-prefix states,
understated bounds, and invented bounds on incomplete gap sets.

```sh
python3 scripts/certify_binary_recovery_image.py
python3 scripts/validate_binary_recovery_image.py
python3 -m unittest tests.test_binary_recovery_image
```

Artifacts:

* [`binary_recovery_image_certificate.json.gz`](../results/binary_recovery_image_certificate.json.gz)
* [`binary_recovery_image_validation.json`](../results/binary_recovery_image_validation.json)

The frozen padding checkpoint remains at SHA-256
`17d01c35435141e04466e49ebf005b7ece1fbf76a2250e5f73ca05479b352091`.
All 934 non-overview bindings are checked unchanged. This package adds
new files only; it does not rewrite previous proofs or results.
