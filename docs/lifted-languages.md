# Entire return languages and fifty binary orbit codes

This note classifies the normalized one-run returns for every
accepting base of the [lifted single-overflow census](lifted-one-overflow.md).
The classification covers arbitrary finite end lengths. It is useful
to distinguish trajectories that never meet from many starting
integers that eventually merge into one trajectory.

| Period | Bases through | Finite | Linear | Quadratic | Exponential |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 1,000,000,000 | 86 | 14 | 1 | 47 |
| 5 | 1,000,000,000 | 9 | 1 | 0 | 2 |
| 7 | 16,129,000,001 | 0 | 0 | 0 | 1 |

The columns count bases by **cumulative number of distinct forward
orbits as a function of common width**. Only the one-overflow
mechanism is counted. Every accepting path in all 161 graphs avoids
palindromes at every step. The 95 finite cases give 127 orbits in
total, taking each base separately. The quadratic case is 12,845,841.

## 1. A constructive binary choice

At each of the 50 exponential bases, including 18 odd bases, the
[generator](../scripts/lifted_orbit.py) accepts **any finite binary
string** s and initial run length k>=0. Each distinct s gives a
trajectory disjoint from all the others in that base, including at
later times. The following two examples use the shortened form.

| Base | Period p | Length of the starting word |
| ---: | ---: | --- |
| 608818487 | 5 | 36 + 66 count_0(s) + 68 count_1(s) + k |
| 5348360272 | 7 | 4708 + 14062 count_0(s) + 7696 count_1(s) + k |

For both examples and the other 48 codes,

    T^p W(s,k) = W(s,k+1).

For example, the next two commands generate **different disjoint
orbits of the same initial length**, 170 digits. Omitting the
base lists all choices. Use `--phase-zero` for the untrimmed
phase immediately after the overflow.

```sh
python3 -B scripts/lifted_orbit.py 608818487 01
python3 -B scripts/lifted_orbit.py 608818487 10
python3 -B scripts/lifted_orbit.py 5348360272 011 -k 5
```

The first example also has a simple exact count for its **full**
language. Its useful graph has 38 vertices and 40 edges. Read
the vertices in the [decoder's order](../scripts/lifted_languages.py),
exterior first, then the remaining packed keys in increasing order.
The unique first 18 steps reach vertex 36. From each of vertices
35 and 36 there are exactly two choices until the next visit to
either vertex,

* one step to 35, the terminal,
* 33 steps to 36, via 30 and then a forced path.

At 35 the one-step choice is the padding loop. Hence all accepting
paths have a forced prefix of length 18, an arbitrary sequence
of choices of lengths 1 and 33, then one last step to 35. Removing
trailing padding gives the ordinary generating function for
normalized paths by width,

    x^19 (1-x) / (1-x-x^33).

Indeed the number of unnormalized paths of width exactly w is
the number of normalized paths of width at most w, since the
only ambiguity is trailing padding. The binary code uses first
returns of widths 33 and 34 at vertex 36. It is an explicit
subfamily of the full language.

## 2. Completeness and edges

The [two searches](../scripts/lifted_useful_cuts.cpp) are based on
the independently implemented [integer coordinates](../scripts/lifted_one_overflow.cpp)
and [direct sums](../scripts/audit_lifted_one_overflow.cpp). The
[single-overflow theorem](one-overflow-congruence.md) excludes all
unequal-output carry events from accepting paths in these bases.
This permits retaining just the cut graph with equal outgoing
carries. Its useful part is the intersection of the vertices
reachable from the exterior and those that can reach the stable
cut. Intersecting the two full sets is sufficient even when a path
visits the terminal, leaves it, and returns later.

Grow both sets until one is exhausted. If the inward side finishes
first, there is no need to expand any outward vertex outside it.
A predecessor in the completed set would have put that vertex in
the set too. The same reasoning applies with the directions
reversed. Process the restricted side until exhaustion. In one
version choose sides by cumulative work, in the other by pending
queue sizes. The sets of resulting keys agree exactly at every base.

The [compact graphs](../results/lifted_languages.json) encode a
cut with ordinary low and high integers t,h and overflow C,Z by

    8192(Z+1) + 4096 C + 64 t + h.

Both ordinary fields fit in six bits. The exterior is 8192.
The [decoder](../scripts/lifted_languages.py) recovers all edges
by inverting an inner cut. At overflow start with sum Z+bC.
At a preceding ordinary step whose inner carries are T,H and
whose output sum is q, the outer low bit is c=(q-H) mod 2.
The low and high digits are (q-H+c)/2 and (q+H-c)/2, and
the preceding sum is the low digit plus bT-c. At the final
inversion split the phase-zero sum by trying Z and Z+1 for
the low digit. The high digit determines the exterior offset.
All digit and leading conditions must hold. Keep edges between
the saved vertices.

The [verifier](../scripts/certify_lifted_languages.py) checks
those labels in the forward direction, the common-cut distance,
the stable loop, the last two layers, all reachability and each
restriction to equal opposite digits at an individual phase.
No such restriction connects the root to the stable cut. In the
overlap with the unrestricted period-three computations it also
checks a label-preserving graph isomorphism.

| Period | Useful cuts | Edges |
| ---: | ---: | ---: |
| 3 | 159,028 | 159,579 |
| 5 | 4,072 | 4,083 |
| 7 | 22,832 | 22,853 |

## 3. Why this counts actual orbits

A path spells the high digits in traversal order, followed by the
variable middle and then low digits in reverse traversal order.
Deleting **trailing** padding loops preserves its orbit. The label
checks show that every outgoing choice at a vertex has a distinct
phase-zero digit pair. A meeting of trajectories synchronizes the
phases, because a length increase occurs once in exactly p steps.
Continue to a common phase zero. The phase-zero digits then force
the same edge sequence up to the shorter path. Any extra edges of
the longer path have two middle digits each and therefore must be
the terminal padding loop. Conversely, two starting lengths k on
one normalized path merge because the growth increment is one.

The [component argument](one-run-period-three.md#5-growth-by-width)
applies unchanged. In the exponential case pick a vertex with
two internal outgoing edges in its strongly connected component.
A shortest path back after each choice gives two first returns
with different first labels. Prepend a fixed entry and append a
fixed exit to the terminal. If the branching vertex is itself
the terminal, append a fixed nonpadding excursion before stopping.
Thus the resulting paths have no trailing padding. The first-return
words have unique parses and the common suffix can be cancelled.
This proves injectivity for arbitrary code lengths.

The [code checks](../scripts/verify_lifted_orbit.py) validate the
two first returns in each graph, ensure normalization, and replay
integer identities for five sample codes in each of the 50 bases.
The [report](../results/lifted_orbit_codes.json) gives entry,
return and exit lengths. The path argument handles all other codes.

```sh
python3 -B scripts/certify_lifted_languages.py --check
python3 -B scripts/certify_lifted_languages.py --threads 4
python3 -B scripts/verify_lifted_orbit.py
```
