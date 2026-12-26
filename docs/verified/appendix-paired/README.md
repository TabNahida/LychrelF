# Digit order and the tensor of record inputs

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

Fix a width `N`. The entries of the two order-`N` tensors are zeros
and ones. An assignment is a string of decimal digits, most significant
digit first. Leading zeros give zero entries. Put a one at the assignments
for which $H(n,53)=12$ (positive time, **P**) or $H_0(n,52)=12$ (including
the start, **I**). For a given order and cut, form a matrix with the
earlier digits as row indices and the remaining digits as column indices.
All ranks below are ordinary matrix ranks, over **any** field. They
describe flattenings, with no claim about canonical polyadic rank.

This applies the project's ATG approach to the [complete record
criterion](../appendix-equality/README.md). The digit order alone
can change a bounded rank into an exponentially growing one.

| Order and cut | I | P |
|---|---:|---:|
| Outside in, between complete pairs | ≤26 | ≤26 |
| Outside in, through a pair | ≤26 | ≤28 |
| Usual order, middle, at width 256 | 14,350 | 120,828 |
| Usual order, middle, limit of the `N`th root | (1.04917, 1.04918) | (1.05213, 1.06180) |

The [decimal classification](../appendix-exact/README.md) now has
a Lean proof for both conventions. The bridge to the digit tensors
below is an explicit mathematical argument. The five Lean files here prove the half-word language,
the row bounds and the independent test rows for sufficiently large
paired cuts. The exact shorter thresholds and the usual-order estimates
have separate finite computations and arguments below.

## Outside-in order

Read the high digit, low digit, second high, second low, and so on.
Fix a lone middle digit at zero. Every other choice there gives a zero
column or a zero row. In I each pair must be `(0,0)` or `(1,1)`, and in
P each pair is `(0,0)`, `(1,0)` or `(0,1)`. The first pair is forced to be
`(1,1)` in I and `(1,0)` in P. Combine a pair into its logical OR. Both
values of a grouped bit are attainable at any later pair. Invalid
digits and duplicate choices add no rank. The result is the high half of
a symmetric placement. A central block, when present, contributes `10`
before the lone zero.

### Language and row basis

After the mandatory first one there are 26 live states and a rejecting
sink. States 22 through 25 mean that `1`, `10`, `100`, `1000` of a block
have been read. The next required digits are 0, 0, 0 and 1 respectively.
States 0 through 21 count zeros after a complete block, saturated at 21.
Only at count 19 or 21 may a new one start. For an even total width,
finish in a count at least 11. For an odd width, finish in a count at
least 9 or in state 23. Indeed, with `r` final zeros the reflected gap has
length `5+2r+(N mod 2)`. The partial state 23 permits a central block.
`RecordRank.placement` proves the resulting language equivalence.

After a cut between pairs the row depends only on the state. At a
split pair the pending high bit also matters. With `T0,T1` the two
successors of a given state, and `X` the sink, the two pending-bit rows
have the following successor pairs as the low bit varies.

| Mode | Pending 0 | Pending 1 | Distinct nonzero row types, at most |
|---|---|---|---:|
| I | `(T0,X)` | `(X,T1)` | 24 + 2 |
| P | `(T0,T1)` | `(T1,X)` | 26 + 2 |

The cut before completing the first pair has rank at most one, as do
the final one-digit and empty cuts. This proves the upper bounds at
every width.

`RecordAutomaton.lean` supplies words of length `52+l` reaching every
state. Twenty-six suffix tests of length `36+k` distinguish the needed
responses at either parity. They begin with an all-zero word, a full
block at offsets 0 through 20, or an isolated one at offsets 0 through 3.
Pad the rest with zeros. `RecordPivots.lean` proves the elementary
independence test. Choose two columns differing on only the first
remaining row, with entries 1 and 0 there. The equality of their tail
sums forces the coefficient of this row to vanish. Remove the row
and iterate. A zero test column is harmless. `RecordCuts.lean` checks
the ordered column pairs, the distinct row counts and coverage by
the selected rows or zero. `RecordFibres.lean` realizes these tests
as actual cuts of the grouped language. `RecordRank.at_cut` applies
to every `l,k≥0`, with only the two indicated cancellation identities
on the coefficient type. In particular the bounds are sharp over
the two-element field.

### All finite widths, including the first sharp cuts

Let `s≥1` full pairs precede the cut and `t≥0` follow it. For a cut
through a pair exclude the split pair from both counts. Put `o=N mod 2`.
The upper bounds are attained **exactly** under these conditions.

| Cut | Left | Right | First odd width | First even width |
|---|---:|---:|---:|---:|
| Between, either convention | `s≥51` | `t≥36−2o` | 171 | 174 |
| Split, I | `s≥50` | `t≥35−2o` | 169 | 172 |
| Split, P | `s≥51` | `t≥36−2o` | 173 | 176 |

For the proof by finite reduction, form the set of reachable states
after `s` complete pairs and the set of distinct columns on all states
for suffixes of exactly `t` pairs. Each new left set takes both forward
images. Each new right set takes both inverse images of every current
column. The left set is fixed at 51 and the right set at `36−2o`. Thus
`cuts.csv` needs only 3,672 different index triples. Cap each index at its
fixed point. The three matrices for each triple use the boundary state
or the pending-bit rules above. In all 11,016 cases integer elimination
terminates with only unit pivots. Invertible integer operations and unit
pivots preserve the answer in every characteristic. `cuts.cpp` uses
dense row elimination. `verify_cuts.py` uses a different state numbering
and sparse column elimination, and independently counts both languages
to width 256. The minimal thresholds here use this exhaustive check.
The Lean witnesses deliberately use the simpler lengths 52 and 36.

## Natural order

Cut after `floor(N/2)` high digits and permute the low-side indices by
reflection. A fixed zero in the middle has no effect on rank. For I the
matrix reduces to a diagonal with one entry per placement. Thus its rank
is exactly the inclusive coefficient in `../appendix-equality/counts.csv`.

For P the first pair is fixed. On the remaining positions a row and
column are sets of ones. An entry is one if the sets are disjoint and
their union is the required half-support. In particular a placement of
`r` blocks already gives rank at least `2^(r−1)`. Take all subsets of its
`r−1` free positions as row indices and their complements as column
indices. The diagonal is one, and an entry can be nonzero only when the
row set is contained in the set indexing the column. Order by size.

`natural.cpp` computes the middle ranks through width 256. It generates
only nonzero entries. For each allowed half-support, distribute every
one to either side, respecting the forced first pair. Each orientation
specifies a different entry. For widths above 5, the free bit of the
first block at offset four supplies a rank-two anti-diagonal factor.
The table records the total after restoring this factor. The second
calculation in `verify_natural.py` chooses the centre first, uses arbitrary
precision and a different pivot ordering. Both reductions demand pivots
of absolute value one, check duplicate entries, and verify the number
of placements and nonzero entries against the two counting sequences.

## Exponential growth of the natural middle ranks

The following argument works separately over every field. It gives
the same numerical bounds in all characteristics, without assuming
that ranks at untested widths are characteristic independent.

### Interval matrices

Let `D={24,26,27,…}`. Take two prescribed starts 0 and `d`. Keep as
free variables **only** the ones in any strictly intervening blocks.
As above a row and column must be disjoint, and their union must specify
an allowed intermediate placement. Write `R_d` for the rank, zero if no
such placement exists. In particular the empty interior gives one entry
when `d∈D`. For `d≥1` put `S_d=4R_d`, restoring the two free bits of
the block at `d`. Set `S_0=1`. The 154 interval matrices are the
`anchors` rows of `natural.csv`. At `d=154` there are 76,810 placements,
1,859,945 nonzero rows, 13,632,853 nonzero entries and rank 362,426.

For positive `u,v` with nonzero ranks,

```math
R_{u+v}\ge4R_uR_v,\qquad S_{u+v}\ge S_u S_v.
```

In the long interval prescribe a block at `u`. At its two bit positions
use all four row assignments, with complementary columns. In each of
the four diagonal blocks the fixed marker splits the remaining problem
into independent intervals. Take full rank minors of both factors and
their Kronecker product. Overlap at a marker bit forces every block
below the diagonal to vanish in subset order. Extra entries above the
diagonal are immaterial. Bits outside the two intervals and the marker
are zero. The free positions in the factors are far enough from the
marker that no alternative pairing can change the decomposition.

It follows that `S_d^(1/d)` tends to
`λ = sup_{d≥1} S_d^(1/d)`. To see this, fix `m` with `S_m>0`, write
`d=km+r` with `26≤r<26+m` and use `S_d≥S_m^k S_r`. The remaining
finitely many residues all have positive rank. The supremum is finite
by the number of row indices.

Let `p_N` be the P middle rank. For large `N` choose
`d=floor((N−31)/2)` and prescribe a last full block there. Its reflection
is separated by a gap at least 26. Fixing both anchor orientations and
setting later positions to zero exhibits `R_d` as a submatrix. Conversely
partition the half-supports by the last block start `d` on the high side,
including a possible half block at the centre. If `d>0` their rank
contribution is at most `8R_d`. There are two choices at the initial
block, and at most four at the last one, with independent interior.
The first block alone contributes at most two. Hence

```math
R_{\lfloor(N-31)/2\rfloor}\le p_N\le 2+8\sum_{1\le d\le N/2}R_d.
```

This proves `lim p_N^(1/N) = sqrt(λ)`.

### Upper estimate

For `n≥155` split a placement at the first start `j≥155`. If the
previous start is `i`, then `0≤i<155` and `j−i∈D`. The prefix through
`i` has rank `S_i`, the marker at `j` supplies a factor of four, and
the suffix contributes `S_(n−j)`. Padding between these factors fixes
bits to zero. Summing ranks over the split gives

```math
S_n\le\sum_{i=0}^{154}4S_i\sum_{\substack{155\le j\le n\\ j-i\in D}}S_{n-j}.
```

At `z=1/(1.06180)^2` the infinite version of the coefficient sum is

```math
4\sum_{i=0}^{154}S_i z^i\left([i+24\ge155]z^{24}+\frac{z^{\max(155-i,26)}}{1-z}\right)<1.
```

The check uses rational arithmetic. Induction bounds `S_n z^n` by the
maximum for the first 155 indices. Strictness and continuity allow a
slightly larger `z`, so `sqrt(λ)<1.06180`.

### Lower estimate with movable blocks

In the interval of length `143(k+1)` put a band at each `143h`,
`1≤h≤k`. On its 16 digit positions allow a marker starting between
offsets 0 and 11. Use 18 matched pairs of row and column masks.
The following list specifies them in triangular order. Each mask is
a set of offsets *within* the band.

| Order | Marker start `j` | Row | Column |
|---|---|---|---|
| First | 5 | empty | {5,9} |
| Next eight | 8,9,10,11,0,1,2,3 | {j} | {j+4} |
| Next eight | 0,1,2,3,8,9,10,11 | {j+4} | {j} |
| Last | 5 | {5,9} | empty |

For every pair of labels `a>b` the row of `a` and column of `b` either
overlap or have union neither empty nor a pair at distance four.
`roles()` checks all these entries. No bit from a neighbouring interval
can complete such a pair. Even allowing different labels on each side,
the last possible interior bit before a band is at offset `11−24+4=−9`,
and the first possible bit after it at offset 24. The band itself ends
at 15. In particular only zero or one whole marker can fit inside it.

Order the strings of labels lexicographically. On every diagonal block
the markers are prescribed and the inner intervals are independent.
Take a nonsingular minor for each interval and form their product.
Each entire row or column identifies its label string from its band
bits. At the first difference below the diagonal the band rule gives
zero. Thus the ranks of the diagonal minors add, even if the entries
above the diagonal are arbitrary.

If `a_i` is the offset of label `i`, the factor between two adjacent
labels is `K_ij=R_(143+a_j−a_i)`. All distances lie in 132 through 154.
The two end intervals have positive rank. Consequently
`R_(143(k+1)) ≥ 1ᵀ K^(k−1) 1` for `k≥1`. On the integer vector
`v=K² 1` the verifier checks every coordinate of

```math
v>0,\qquad Kv>(1.05213)^{286} v.
```

Iterating this strict inequality using the minimum coordinate ratio
gives `sqrt(λ)>1.05213`. This argument uses only the recorded interval
ranks and the mask table. It also proves that the two natural middle
rank growth factors are distinct.

For comparison, the I rank and the number of P starts are the two
counting series of the classification. Their growth factors are
`1/sqrt(x)` with `c² (x^24+x^26/(1−x))=1` for `c=1,2` respectively.
The denominator in the variable `x=z²` has a unique smallest-modulus
root, simple and positive. Equality in the triangle inequality forces
the phases at 24, 26 and 27 all to be one. Both parities of the numerator
contribute positive weight. Rational bounds on the two roots give
`(1.04917,1.04918)` and `(1.07150,1.07151)`. In particular, counting
the P assignments would overestimate the natural rank even at the
level of exponential growth.

## Reproduction

```sh
python3 -I -B verify_paired.py --saved
python3 -I -B verify_paired.py
python3 -I -B verify_cuts.py --saved
python3 -I -B verify_cuts.py
python3 -I -B verify_natural.py --saved
python3 -I -B verify_natural.py --parallel
```

The saved formal replay checks the exported terms in Lean and Nanoda,
and the source run recompiles with Lean 4.35.0 and compares all hashes.
The other saved replays recalculate the tables in Python. Dropping
`--saved` also rebuilds the C++20 searches with both GCC and Clang
(UBSan). The sparse matrices require more time and memory than the
paired-order checks. The upper and lower estimates are proved here
with exact finite checks. They are outside the Lean statements.
