# Exact affine suffix support with packed multiplicities

**English** · [简体中文](suffix-band-compression.zh-CN.md) · [Topic index](topics.md)

The five-edge forms with nonpositive leading norm coefficient can be
enumerated exactly without a Python dictionary entry for every form.
The resulting two complete tables are:

| Center | Boolean variables | d band | Distinct forms | Word multiplicity |
| --- | ---: | --- | ---: | ---: |
| Odd | 34 | -2506 through -1450 | 438106 | 1050956596 |
| Even | 30 | 346 through 874 | 99593 | 71774797 |

Every row stores `(d,e,count)` for the canonical center numerator
`(a*p+c*t+d*b+e)/4^5`. These are affine carry-word counts before digit
feasibility. This package classifies neither integer centers nor
Lychrel numbers. It supplies exact support to the separate arithmetic
classification. All intermediate derivations below concern finite
Boolean expressions and exact integers.

## 1. Affine inputs and the index-sixty lattice

Use the first-exit pattern `0 g 0 f 1 e 0 h` from the early hierarchy
state `00001100`. Subsequent carries are initially unrestricted.
The last c and d pairs are equal for odd centers. Even centers copy
those pairs in reverse from the preceding state and equate the last
e and h pairs. The independent raw-column reconstruction in
`scripts/validate_dyadic_four_suffixes.py` represents these constraints
with independent Boolean variables. Its formal linear expressions
prove, before any basis evaluation, that the pulled-back offsets are

```math
(d,e)=(d_0,e_0)+\sum_{i=1}^q\epsilon_i(u_i,v_i),
\qquad \epsilon_i\in\{0,1\}. \qquad\text{(1)}
```

This works because the edge's variable matrix is fixed and every
translation is linear in the old and new carry bits. There are no
products of free bits. For k>=2, q=8k-6 for odd centers and q=8k-10
for even centers. The five-edge rows are (a,c)=(1451,3346) and
(1673,-1562), respectively.

The following stronger lattice statement also holds at every finite
suffix length. For every genuine center suffix from `00001100`,

```math
d+e=0\pmod {15}. \qquad\text{(2)}
```

The modulo-three part was proved by the carry potential in
[the nondegeneracy theorem](dyadic-suffix-nondegeneracy.md). Here is an
independent modulo-five component. Write the edge as
`x'=(A*x+u*b+v)/4`, with `A=[[-3,-2],[2,-4]]`, and define

```math
R(s)=2c_l-2c_r+6d_l+4d_r+3e_l-3e_r-h_l-4h_r.
```

The original carry columns give the exact identity

```math
(1,1)(u+v)=R(s')-R(s). \qquad\text{(3)}
```

Modulo five, `(1,1)A=-(1,1)` and 4=-1. At the formal specialization
b=1, equation (3) therefore says that

```math
p+t+R(s)\pmod5
```

is preserved by every edge. This is algebraic substitution, not a
numeral system with base one. For an odd center, c_l=c_r and d_l=d_r
make its residual congruent to `-(p+t+R(s))`. For an even last edge,
write its canonical numerator as `-7p-2t+d_*b+e_*` and put
q=d_*+e_*. Under the genuine even carry equalities, substitution gives

```math
q-3R(s)=5(-2c_l+2c_r-4d_l-2d_r-2e_l+2e_r
             +2h_l+4h_r-3h'_l).
```

Thus that numerator is three times the same invariant modulo five.
The initial state has R=0. Pulling either residual to the start and
multiplying by its power-of-four denominator proves d+e=0 modulo
five. Together with the prior modulo-three result this proves (2).
No first-exit restriction was needed for (2).

For a nonempty suffix with the permitted first exit, its first-edge
b-translation numerator is always u=(2,4). The row before that edge
has odd first coordinate, so backward substitution gives d=2 modulo
four. The one-edge even case has the same residue directly from its
last-edge formula. Consequently every increment in (1) lies in

```math
L=\{(u,v):u=0\pmod4,\ u+v=0\pmod {15}\}.
```

This subgroup has index 60, with integral coordinates

```math
x=u/4,\qquad y=(u+v)/15,\qquad (u,v)=(4x,15y-4x). \qquad\text{(4)}
```

The support is contained in the indicated lattice coset; no claim
that every point of that coset occurs is made. The reusable routine
checks (4) for every supplied increment, including inputs unrelated
to carries.

## 2. Exact bands and lossless pruning

Let H=4a^2+2ac+4c^2 and s=2a+8c. The leading norm coefficient is
`8((15d+s)^2-H)`. Thus precisely the forms relevant here satisfy

```math
(15d+s)^2\le H.
```

With r=floor(sqrt(H)), their integer d band is

```math
\left\lceil\frac{-r-s}{15}\right\rceil\le d\le
\left\lfloor\frac{r-s}{15}\right\rfloor. \qquad\text{(5)}
```

The producer derives both displayed bands from (5), then retains
their 265 and 133 admissible d columns. It does not infer a band
from observed forms or discard any norm-unbounded form.

For an increment with u<0, replace epsilon by 1-epsilon. Add that
increment to the baseline and negate it in the list. This is a
bijection of Boolean assignments; it preserves multiplicities.
All resulting x increments are nonnegative. Reordering them also
preserves (1), since finite addition is commutative. Sorting larger
x increments first improves the computation but has no proof role.

Suppose the requested x band is [A,B] after shifting the baseline,
and the unprocessed increments have total x sum S. A partial x can
reach the band only if x<=B and x+S>=A. The algorithm discards only
states violating these necessary conditions. Induction shows that
every ultimately in-band assignment survives every stage. Values
outside this interval may also be unreachable; retaining them is
harmless. At the final stage S=0, the retained band is exact.

## 3. Packed polynomials preserve every multiplicity

For each current x, store a polynomial in the second lattice
coordinate. A row has an integer origin o and nonnegative
coefficients m_j for y=o+j. Encode it as

```math
P=\sum_j m_j B^j,\qquad B=2^w,
```

where w is the smallest positive multiple of eight strictly greater
than the total number q of Boolean variables. No coefficient at any
stage can exceed 2^q, and 2^q<B. Therefore ordinary integer addition
of aligned rows is exactly coefficientwise polynomial addition:
there is no carry between adjacent fields.

An increment (dx,dy) contributes one unchanged row and one row moved
to x+dx with its y origin increased by dy. To merge two rows, align
their origins by shifting the corresponding integer by an integer
multiple of w bits, then add. Negative y origins require no negative
bit shifts. The lower origin is chosen before alignment.

Zero increments, repeated increments and colliding subset sums are
included. A zero increment doubles every coefficient; it does not
produce a duplicate dictionary key that can be silently lost.
The bound by 2^q remains valid even when all increments are zero.
At the end each field is decoded to its exact integer count.

As a transcription check, B is one modulo B-1 and each row's total
count is at most 2^q<B-1. Hence `P modulo (B-1)` equals the row's
total count exactly. This check supplements the no-carry proof.

The five-edge odd calculation uses 40-bit fields; the even calculation
uses 32-bit fields. Peak packed coefficient storage in the exploratory
run was 9431435 and 1494269 bytes respectively. Keeping decoded rows
and JSON buffers costs additional memory; the observed odd process
peak was about 122 MiB. These are measured sizes for this input, not
general asymptotic bounds. The method can still grow exponentially
with suffix length, and an efficient representation does not prove
that future arithmetic target problems will be easy.

## 4. Independent evidence and its exact limits

The new validator does not import the producer or packing module.
It reconstructs affine inputs from separate integer carry-column
pullbacks and verifies all baseline and single-bit coefficients.
The mathematical affineness argument justifies this basis check.
It then computes the entire five-edge support using one-bit fields
and bitwise OR, processing the original signed increments in reverse
order. It uses remaining signed minimum/maximum bounds rather than
the producer's complemented positive increments. Every support row
is compared, not only hashes or sample points.

Multiplicities have different independent controls: all d-column
totals are rebuilt by a univariate count recurrence; seventeen
specified individual counts per parity are reconstructed by
meet-in-the-middle counting; and the entire older four-edge even
support, with all 115076 multiplicities, is rebuilt using ordinary
tuple-keyed count tables and compared with the frozen certificate.
The producer also compares its packed four-edge result with that
certificate. Independent five-edge support coverage is exhaustive;
independent five-edge individual multiplicity checks are sampled.
The exact packing proof establishes all multiplicities.

The modulo-five carry identity is separately checked on every one
of 65536 old/new carry pairs, all 64 odd-center states and all 1024
even-center pairs. These finite local controls supplement the
displayed identities and their all-length telescoping argument.

```sh
python3 scripts/certify_suffix_band_compression.py
python3 scripts/validate_suffix_band_compression.py
python3 -m unittest discover -s tests -p test_suffix_band_compression.py
```

The certificate is `results/suffix_band_compression.json.gz`.
Its top-level `batches` list contains two rows with `length`,
`parity`, `baseline`, `increments`, `band` and complete sorted
`rows: [d,e,count]`. Algebra inputs, packing metadata and source
hashes are retained. The separate validation report states the
support and multiplicity scopes explicitly. No frozen prerequisite
files are changed.
