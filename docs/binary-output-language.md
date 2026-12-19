# Exact output languages and a counterexample to the four-phase closure

## The candidate closure fails

The preceding [short-wait note](binary-short-wait-padding.md) proposed a
regular-language route to arbitrary waiting counts. Let I be the image of
`L1 F0 L1 P1` on all finite fixed-width binary middles, W the partial waiting
map `L0 P1`, and E(M)=`1 M 0`. Using the known normalized two-cycle
K0={(5,3),(13,4)}, the candidate was

```text
L = E^*(I union W(I) union W^2(I) union W^3(I) union K0)
    union E^3(all finite waiting-state middles).
```

The exact inclusion `W^4(I) subset L` is **false**. A concrete witness is

```text
last-four input:       2068541 at width 21
image in I:           5029793 at width 23
after four waits:   120842372 at width 27.
```

The last word has exactly two E padding pairs. The three possible stripped
words are `(120842372,27)`, `(26866754,25)`, and `(5044769,23)`.
None belongs to any of I,W(I),W^2(I),W^3(I), and its normalized word is
not a member of K0. Thus it is in neither part of L.

This disproves the proposed invariant, not the arbitrary-gap zero-padding
conjecture. The witness waits forever: after five waits its normalized
orbit enters the two-cycle `(12448819,24),(5043233,23)`. In particular it
does not supply a finite reset with insufficient zero padding. It shows
that restricting the safe infinite-wait part to K0 misses other cycles
and their incoming paths. No claim is made that the initial 21-bit middle
is reached by the first sixteen original prefix phases.

## Paired-digit encoding with explicit termination

For a fixed-width word x of width n, read its outer pairs inward. Encode
each pair by `low + 2*high`, in the alphabet {0,1,2,3}. Append exactly one
termination symbol: 4 for an empty center, 5 for a central zero, or 6 for
a central one. This encoding is bijective, including empty words and
words with leading zeros. E padding prefixes symbol 2.

The initial language of all finite words has one state looping on the
four pair symbols and transitioning on each termination symbol to a
terminal accepting state. No accepting state has outgoing transitions.
Explicit termination matters: an infinite path in the pair graph does
not represent a finite binary integer.

## An exact single-operation image construction

Suppose an input language is recognized by a deterministic automaton.
For a middle operation, use the product state `(q,c,d,k)`, where q is
the input automaton state, c is the low incoming carry, d is the high
outgoing carry, and k is the buffered inserted high digit when width grows.
At the start, c is the specified low carry. The allowed d values are both
bits for F, one for L or R, and zero for Z or P. The initial inserted digit
is d for F, one for P, zero for R, and unused for nongrowing operations.

For an input pair (a,z), the input automaton advances on `a+2z`. Enumerate
the two possible inward high carries d'. Ordinary column addition gives

```text
c', low_output = divmod(a+z+c,2)
high_output = a+z+d'-2d, required to be zero or one.
```

For a nongrowing operation, emit `(low_output,high_output)` and store
`(c',d',0)`. For a growing operation, emit `(low_output,k)` and store
`(c',d',high_output)`. All possible input transitions and carries are
retained, so forgetting the input label gives a nondeterministic output
automaton. Its initial state is a set when the F high carry is free.

At an input termination, the input center is empty or one bit. If its value
and width are x,r, require

```text
floor((2x+c)/2^r) = d.
```

Keep the low r bits and append k if the operation grows. The output center
has zero, one, or two bits. Emit its literal paired-digit encoding: one
termination symbol for widths zero or one, or a pair followed by empty-center
symbol 4 for width two. The extra suffix state for the last case is essential.

Every actual operation supplies such a path and center by column addition.
Conversely, a path plus its terminating center fixes every addition column
and both carry interfaces. Reassembly gives the exact operation on a finite
input word recognized by the input automaton. Hence this construction gives
the exact image language, including partial-operation domains.

## Complete image automata for the last four phases

Determinization uses the ordinary subset construction. States unable to reach
an acceptance are removed. Repeated partition refinement groups states with
the same acceptance status and the same destination classes for all seven
symbols. At stability, the quotient has exactly the same language: related
states agree on every finite continuation by induction on its length.

The complete stage sizes are:

| Operation | Product NFA states | Reachable subsets | Reduced DFA states |
| --- | ---: | ---: | ---: |
| L1 | 6 | 5 | 5 |
| F0 | 30 | 47 | 47 |
| L1 | 142 | 1179 | 107 |
| P1 | 435 | 3293 | 429 |

The resulting 429-state automaton recognizes I at every width. It is not a
bounded enumeration of inputs. In particular it includes the source 1 at
width 1, whose image is 5 at width 3. Earlier experiments began their sampled
source widths at two; this small case is part of the known cycle K0 and is
explicitly retained here.

The independent validator reconstructs the single-operation products without
producer arithmetic. For each saved DFA it checks language equivalence with
the reconstructed NFA by complete exploration of a subset/DFA product. It
does not trust the producer's reduced state counts as evidence of equivalence.
Unit controls separately compare each stage's finite image with whole binary
integer reversal and addition using the original exterior blocks.

## Exact membership queries at a specified output

To test membership in W^j(I), use the complete temporal word
`L1 F0 L1 P1 (L0 P1)^j`. Its total width growth is 2+j, so an output
width n fixes the only possible initial width m=n-2-j. Two initial temporal
states cover the one free F overflow. The other highs are fixed by L and P.

The radial column equations are those of
[the short-wait proof](binary-short-wait-padding.md), but here the final
output pair at each row is required to equal the specified output's pair.
Every input pair remains possible. Keep all reached states through
`floor(m/2)` rows. At the end, evolve each possible empty or one-bit input
center through all phases and compare its **entire growing output center**
with the specified remaining output bits.

This is necessary and sufficient, by the same column/center reassembly
argument. It is a finite decision for the specified output, with no guessed
preimage-width cutoff. The certificate saves every layer, every compatible
input-pair-labelled transition, and every final center outcome. Positive
queries also save recovered input witnesses; these witness lists are not
claimed to enumerate every preimage.

For the twelve negative queries needed by the counterexample, most frontiers
become empty early. Two do not, and illustrate the importance of the center:

| E pairs removed | Tested image | Final frontier states | Center tests |
| ---: | --- | ---: | ---: |
| 1 | W^2(I) | 224 | 448 |
| 2 | I | 26 | 52 |

All 500 center tests reject the specified output. An open temporal path
without the center condition would therefore not suffice to prove the
nonmembership. The other ten query frontiers are empty by the required
depth. Positive controls include the actual 21-bit source and the one-bit
source of 5/width3.

## The real waiting trajectory and its infinite continuation

All values below are fixed-width middles. The unnormalized four-wait path is

| Waits | Value | Width | Normalized value | Normalized width |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 5029793 | 23 | 5029793 | 23 |
| 1 | 12451123 | 24 | 12451123 | 24 |
| 2 | 26868290 | 25 | 5045537 | 23 |
| 3 | 58455142 | 26 | 12450355 | 24 |
| 4 | 120842372 | 27 | 5044769 | 23 |
| 5 | 251121868 | 28 | 12448819 | 24 |
| 6 | 510107912 | 29 | 5043233 | 23 |
| 7 | 1039114648 | 30 | 12448819 | 24 |

The last repetition gives a two-wait cycle absorbing one E pair. The frozen
identity `W(E(M))=E(W(M))`, including equivalent domains, turns this exact
finite identity into indefinite waiting by induction. The independent checker
replays the operations on complete integers with the width-seven exteriors,
and checks the normalized two-cycle directly. Existing binary core results
already provide such cycle architectures; no literature novelty is claimed.

## Failed automaton routes and bounded discovery

The first attempted route was to determine every image after each additional
operation. After the first waiting L0, 1023 product states produce 85836
reachable subsets and a 6895-state reduced DFA. The following P1 has 17669
product states but reaches the declared 100000-subset cap before completing.
That incomplete computation gives no automaton for W(I), let alone W^4(I).
The certificate records this diagnostic as incomplete. The cap was not raised.

A separate nondeterministic composition experiment avoided subset expansion
and applied exact dead-language trimming and bisimulation reduction after
each phase. It reached 15714 states after two waits and 23358 after the next
L0, but the following P1 exceeded the same 100000 product-state cap. Filtering
away E^3 outputs at each completed wait is mathematically sound because W
preserves E^3 on its domain, yet the attempted representation still exceeded
the cap. These were failed representation strategies, not evidence that the
candidate inclusion held.

The successful search instead enumerated distinct words of I using the
complete 429-state automaton, advanced each through four actual waits, and
used the exact output queries for candidate membership. This enumerates
outputs instead of all 2^m possible inputs. The separate bounded probe now
covers I widths 3 through 26, corresponding to original input widths 1
through 24. It finds the displayed counterexample and another at image
source 20117921/width25, whose four-wait output is 483390596/width29.
Both recorded failures enter proved infinite waits. No claim about all
wider sources, minimal counterexamples, or a complete classification of
infinite waiting basins is inferred from this finite range.

The first candidate's failure changes the next question. A useful safe
language must include more than E-padded copies of K0, potentially whole
families of normalized cycles and their incoming paths. Adding finitely
many observed examples is not itself an invariant proof. Alternatively,
one can seek a direct regular language of finite-reset sources and prove
zero padding there. The arbitrary-gap padding problem remains open.

## Reproduction and preservation

```sh
python3 scripts/certify_binary_output_language.py
python3 scripts/validate_binary_output_language.py
python3 scripts/explore_binary_output_images.py
python3 -m unittest tests.test_binary_output_language
```

The exact automata, query closures, source witness, full waiting trace, and
incomplete diagnostic are stored in
`results/binary_output_language_certificate.json.gz`. Its independent replay
is `results/binary_output_language_validation.json`. The broader bounded
search is separately stored in `results/binary_output_image_probe.json`.
The previous guard checkpoint and its 864 non-overview bindings remain
unchanged; its conjecture and finite observations remain a historical record.
