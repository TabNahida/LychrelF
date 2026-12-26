# Exact column extrema and compact support for six suffix edges

**English** · [简体中文](suffix-six-support.zh-CN.md) · [Topic index](topics.md)

## 1. Results and scope

The fixed six-edge architecture has 4,672,924,418,048 independent
Boolean word/parity assignments. Its complete nonpositive-norm affine
support can nevertheless be saved as compact Boolean fibres:

| Center | Free bits | Canonical baseline (a,c,d,e) | Relevant d band | Supported forms | Word multiplicity |
| --- | ---: | --- | --- | ---: | ---: |
| Odd | 42 | (2339,-16286,16286,-1451) | 6262 through 10486, step 4 | 8752356 | 248073274489 |
| Even | 38 | (-8143,2902,-2902,-1673) | -1518 through 594, step 4 | 1966651 | 15914205417 |
| Total | | | 1586 columns | 10719007 | 263987479906 |

The numerator is `(a*p+c*t+d*b+e)/4^6`, with the permitted first-edge
and center constraints of the [five-edge theorem](dyadic-five-suffixes.md).
These are affine carry words before digit feasibility. Acceptance and
Lychrel existence are not asserted by this package. Individual `(d,e)`
word multiplicities are omitted; exact support suffices to cover every
affine candidate, and exact total counts are saved separately by d.

The additional pruning advance is the exact attainable minimum and
maximum e at every reachable d, including outside the conic bands:

| Center | Reachable d columns | Convex base bound | Exact-extrema bound | Worst column (d,min e,max e) |
| --- | ---: | ---: | ---: | --- |
| Odd | 74674 | 106009 | 96963 | (6258,-79218,68727) |
| Even | 33754 | 15348 | 14529 | (-1522,-33428,33667) |

Every saved support point, column word count, and extremum is checked
independently. The bounds remain necessary conditions, not attainable
valid-digit bases.

## 2. Affine inputs and exact band endpoints

The frozen raw-column derivation proves

```math
(d,e)=(d_0,e_0)+\sum_{i=1}^{q}\epsilon_i(u_i,v_i),\qquad
\epsilon_i\in\{0,1\}.
```

There are no products of free bits. The producer uses baseline and
single-bit evaluations; the validator independently propagates full
formal expressions through the original digit equations. Every
increment and its original bit order are retained.

Put `H=4a^2+2ac+4c^2`, `s=2a+8c`, `J=15d+s`, `K=15e-s`.
The necessary norm inequality is

```math
N(b)=8(Jb+K)^2-H(8b^2+29b+38)\le0.
```

The leading coefficient is nonpositive exactly when `J^2<=H`.
With `r=floor(sqrt(H))`, the entire integer band is

```math
\left\lceil\frac{-r-s}{15}\right\rceil\le d\le
\left\lfloor\frac{r-s}{15}\right\rfloor.
```

Odd: `H=1006632960`, `s=-125610`, raw band 6259 through 10489.
Even: `H=251658240`, `s=6930`, raw band -1519 through 595.
Intersecting with the proven `d=2 modulo 4` gives Section 1. The band
is derived arithmetically, not inferred from observed forms.

## 3. Exact extrema without a complete form table

Use the established integer increment coordinates `x=u/4`,
`y=(u+v)/15`. Complement bits with negative x, adding their original
increments to the baseline and negating their vectors. This is a
bijection of assignments. With shifted baseline `(d_*,e_*)`, a lattice
point maps back to `d=d_*+4x`, `e=e_*+15y-4x`.

After i bits, retain only the minimum and maximum y at each reachable
x, denoted `L_i(x),U_i(x)`. For a new increment `(dx,dy)`:

```math
\begin{aligned}
L_{i+1}(x)&=\min\{L_i(x),L_i(x-dx)+dy\},\\
U_{i+1}(x)&=\max\{U_i(x),U_i(x-dx)+dy\}.
\end{aligned}
```

Missing predecessors contribute no value. Initially both extrema at
x=0 are zero. Every subset skips or takes the new bit, and translation
commutes with min and max. Induction proves that no extreme is omitted
and that every reported extreme is attained. Two integers per x suffice,
independently of the number of interior supported values.

This does not assert that every y between the extrema occurs. Boolean
support still needs a separate calculation in the conic bands. The
validator reverses the original signed `(u,v)` order and works directly
in canonical `(d,e)` coordinates, independently updating exact counts,
minima, and maxima. All 108428 global extremal rows are compared.

## 4. Smaller positive-norm bounds

When `J^2>H`, choose the minimum attainable e for positive J and the
maximum for negative J, and put `K*=15e*-s`. Once
`J*(J*b+K*)>0`, every attainable K satisfies

```math
(Jb+K)^2\ge(Jb+K_*)^2.
```

For negative J both expressions are negative and the largest K is
closest to zero. The other terms of N do not depend on K. Each saved
integer B has q=B+1 satisfying the exact tests

```math
J(Jq+K_*)>0,\qquad N(q;K_*)>0,\qquad N'(q;K_*)>0.
```

The positive leading coefficient makes all three persist for larger b.
Thus no necessary norm solution in that column has b>B. Integer square
roots construct B; validation checks these inequalities directly.
There are 73617 odd and 33225 even positive reachable columns, giving
the maximum bounds 96963 and 14529.

The former convex envelopes remain saved as comparison evidence and
are independently checked by supporting halfplanes. They have 44 and
40 vertices, 81187 and 36633 positive lattice columns, and bounds
106009 and 15348. Exact reachability removes 7570 odd and 3408 even
columns from the convex relaxation; exact conditional extrema tighten
the remaining slices. Neither method treats an interval as exact support.

## 5. Boolean support and scalar counts

For exact support, each x row holds an origin o and a bitset: bit j
means y=o+j occurs. Taking a bit moves the row by `(dx,dy)`. Merging
aligns origins and uses bitwise OR. Skip/take induction proves exact
support; OR intentionally forgets multiplicities and cannot invent
points through the binary carries possible with integer addition.

All x increments are nonnegative after complementation. If the target
band is `[A,B]` and the remaining x sum is S, only partial x satisfying
`A-S<=x<=B` can reach it. Discarding other rows is lossless. At the last
stage the band is exact. An explicit 32 MiB cap limits one frontier's
packed payload; exhaustion raises an error, never incomplete success.
Python objects and two simultaneous frontiers consume additional memory.

Column word totals are computed by ignoring y and forming

```math
P=\prod_i(1+2^{w\,dx_i}),\qquad w=q+1.
```

Every formal coefficient is at most `2^q<2^w`, so adjacent fields cannot
carry. Field x is exactly its word count. Zero vectors double P, and
repeated vectors retain their full multiplicities. Decoding only the
band yields every d-column count. This gives no individual `(d,e)` count.

| Center | Peak support bytes | Final support bytes | Full scalar-count bytes |
| --- | ---: | ---: | ---: |
| Odd | 7724200 | 1275996 | 442057 |
| Even | 1434536 | 284633 | 181160 |

These are measured packed payloads, not process-memory bounds. Scalar
fields use 43 and 39 bits. Full two-dimensional multiplicity fields
would use 48 or 40 bits per position instead of one support bit; no
such six-edge multiplicity calculation was performed.

## 6. Independent complete verification by transposition

The validator imports neither the new support module nor its producer.
It uses original signed increments in reverse order and groups by y,
with x bits within each row. For remaining x minimum m and maximum M,
partial x outside `[A-M,B-m]` cannot reach the target. Bit masks clip
each row before merging. The same skip/take induction gives the entire
support in this transposed representation.

Every reconstructed point is checked against the saved x rows. Distinct
y rows and x bits describe distinct points. Their cardinality equals
the saved support cardinality, so containment proves equality of all
10,719,007 points. This is not a sampled support check. Transposed peak
payloads are 3936432 odd and 896841 even bytes.

An independent signed scalar count/min/max recurrence verifies all
1586 band word counts and all global extrema. Every norm-bound inequality
is checked with exact integers. Unit tests cover signed and repeated
vectors, vertical and zero increments, holes, empty bands, and cap failure.

## 7. Congruence probes and unsuccessful pruning routes

The gcd of all two-by-two increment determinants is exactly 60 in
canonical coordinates and one in `(x,y)`. For a full-rank integer matrix,
this gcd is its generated column-lattice index. The existing index-sixty
lattice is therefore the entire affine subgroup generated here: no
stronger unconditional affine lattice-coset constraint exists for these
inputs. Nonlinear residue restrictions are a separate possibility.

Exact Boolean probes fill every `(x,y)` residue class modulo
2,4,8,16,32,64,128 in both parities. These finite controls yield no
pruning at those moduli, and prove nothing about arbitrary moduli.
Original-bit tails do generate stronger lattices, with indices
4,64,1024,16384 and higher after deleting successive initial groups.
Their exact finite values are saved without claiming a new support theorem.

The bounded support probe completed well below its cap, so a more
elaborate tail-lattice representation was unnecessary at this length.
The useful advance was exact column extrema plus separating Boolean
support from scalar counts. These are finite algorithms; widths can
still grow with suffix length and no uniform all-length bound follows.

## 8. Reproduction and format

```sh
python3 scripts/certify_suffix_six_support.py
python3 scripts/validate_suffix_six_support.py
python3 -m unittest tests.test_suffix_bitset_support
```

In `results/suffix_six_support.json.gz`, each batch row is
`[d,minimum_e,support_bits_hex]`: bit j denotes `(d,minimum_e+15*j)`.
The reusable `iter_support` streams sorted pairs without allocating
millions of decoded rows. `column_word_counts` separately stores
`[d,count]`. Full affine inputs, global extrema, both norm bounds,
complete support, finite modular probes, caps, and source hashes are saved.
Independent validation is `results/suffix_six_support_validation.json`.

The frozen frontier checkpoint remains a prerequisite and its files
are not rewritten. Arithmetic divisor targets and six-edge accepting
words remain outside this package's scope.
