# Exact matrix ranks for a marked closed walk

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

This appendix applies the project's arithmetic tensor geometry
approach to the [base-six exclusion](../appendix-frontier/README.md).
Here a tensor entry is indexed by an ordered choice of one arc
occurrence at each of twenty phases. The value is one precisely for
a closed walk containing at least one marked occurrence. Let the
first `j` occurrences index rows and the remaining `20−j` index
columns, for `1 ≤ j ≤ 19`. We study the resulting matrix over an
arbitrary field.

## Rank formula

Discard paths with an internal mismatch, which have only zero entries.
A left path from `u` to `v` can join only a right path from `v` to `u`.
Group by the ordered seam pair `(u,v)`. In each block a half-path
matters only through the bit indicating whether it contains a mark.
Ignoring duplicates, the block is a submatrix of

| | Right unmarked | Right marked |
|---|---:|---:|
| Left unmarked | 0 | 1 |
| Left marked | 1 | 1 |

A block contributes zero if it has no ones. Otherwise it contributes
one, with an additional one exactly when both flags occur on both
sides. The full block has determinant −1, including an invertible
determinant in characteristic two. Distinct seam pairs have disjoint
support. Add these contributions to obtain the rank.

[MarkedWalk.lean](MarkedWalk.lean) proves `Marked.formula`. The Lean
statement constructs a list of genuine rows, proves every nonzero
row is one of them up to equality, and proves that any vanishing
linear combination of them has zero coefficients. This supplies an
explicit basis certificate for every field. It assumes a duplicate-free
list covering the seams. The finite numeric tables are verified separately.

## Measured cuts and reproduction

C++ and independent Python code compute reachable seam pairs with and
without a mark using bit masks. The [rank table](../appendix-frontier/rings.json)
has 168 rows and nineteen cuts per row. Of 3,192 ranks the largest is
**122,402**, for digits 2 and 3 at depth 43, split after phase 12.
These are ranks of the stated matrices. They do not by themselves
give a time lower bound or a tensor rank in other formats.

~~~sh
python3 -I -B verify_marked.py --saved
python3 -I -B verify_marked.py
python3 -I -B ../appendix-frontier/verify_ring.py
~~~

Run from this directory. The first two commands replay the formal
export and its reconstruction. The last regenerates the graph and
all rank measurements. The [record tensor appendix](../appendix-paired/README.md)
uses a different tensor whose indices are starting digits.
