# Five-edge suffix classification over every base and hierarchy index

## 1. Exact statement and its relationship to the shorter theorem

Start at carry `00001100` after the boundary `10001110 -> 00001100`
and n additional early loops, as in the frozen
[four-edge classification](dyadic-four-suffixes.md). For every legal
hierarchy index n and every integer numeral base b, exactly the
following suffix occurrences accept at length five:

| n | Base | Center | Core width | Core value |
| ---: | ---: | --- | ---: | ---: |
| 0 | 2 | Odd | 13 | 593 |
| 0 | 2 | Odd | 13 | 1169 |
| 0 | 27026 | Odd | 13 | See the digit word below |
| 1 | 2 | Odd | 15 | 2225 |
| 1 | 2 | Even | 14 | 1201 |
| 1 | 2 | Odd | 15 | 2705 |

Their suffix words, in the same order, are

```text
00001100,01001100,10011101,00011001,00110110
00011100,00111101,00101110,00011100,00111101
01001001,11010010,10110001,00110111,00111111
01001100,10011101,10011001,00011001,00110110
01001100,10011101,10011001,01100001,10010011
01001100,10011101,00011001,00110111,00111111.
```

The base-27026 core, from most significant digit to least, is

```text
6756,1690,3799,25443,19240,1694,25089,
1694,19239,25443,3799,1689,6757.
```

The first binary row is the same fixed-width core already present
at n=1 with four suffix edges: moving its first repeated loop into
the hierarchy changes the decomposition, not the core. Thus, together
with the shorter theorem, there are **eight distinct binary cores
and one base-27026 core through five suffix edges**. The base-27026
core and its ordinary shell construction were already known in this
repository. The advance is an all-base, all-index classification of
this suffix length, not a new ordinary Lychrel family.

Leading zeros remain part of every fixed-width binary core. No core
word is itself asserted to be an ordinary Lychrel seed. There is no
numerical bound on the base or hierarchy index in the theorem; the
suffix length is fixed. Six-edge and longer suffixes remain open.

## 2. Splitting the symbolic search before enumeration

The affine carry proof gives a canonical center form
`(a*p+c*t+d*b+e)/4^k`. At length five the center rows and baseline
offsets are

```text
Odd:  (a,c,d0,e0)=(1451,3346,-3346,781).
Even: (a,c,d0,e0)=(1673,-1562,1562,223).
```

Every other offset is `(d0,e0)+sum_i epsilon_i*(u_i,v_i)`, where
each epsilon_i is zero or one. There are 34 odd bits and 30 even
bits, covering 18,253,611,008 word/parity assignments. Enumerating
them individually is unnecessary.

Put

```text
H=4a^2+2ac+4c^2, s=2a+8c,
J=15d+s, K=15e-s,
N(b)=8(J^2-H)b^2+(16JK-29H)b+8K^2-38H.
```

The fixed-point quadratic norm proves the necessary inequality
`N(b)<=0`. Split the problem by the sign of J squared minus H.
The positive region admits a common finite base bound from a convex
offset envelope. Only the nonpositive region needs exact subset-sum
support and conic divisor reduction.

This avoids building the full form table for five edges. It preserves
coverage because the two sign regions are complementary and the
convex envelope contains every actual offset. It never assumes that
every lattice point in that envelope is an actual carry word.

## 3. An exact convex envelope and a proved base bound

Start with the point `(d0,e0)`. For each increment v, replace the
current polygon P by `conv(P union (P+v))`. Convex hull commutes with
a linear translation and with taking the hull of a union, so induction
proves that the final polygon is exactly the convex hull of all Boolean
subset sums. The implementation uses integer cross products; no
floating-point geometry enters the proof.

The odd polygon has 36 vertices and the even polygon 32. Their full
vertices, every intermediate hull size, all increment vectors, and
all later column bounds are saved. The fixed-boundary carry bits
also imply that d lies in a single residue class modulo four, since
every d increment is divisible by four and their gcd is four.
The inherited carry potential supplies `d+e=0 modulo three`.

Intersect the polygon with each permitted integer d line. An edge
from `(x1,y1)` to `(x2,y2)` contributes the exact rational ordinate

```text
y1 + (d-x1)*(y2-y1)/(x2-x1),
```

with vertical edges handled by both endpoints. Round the minimum
up and maximum down to integers, then restrict to `e=-d modulo three`.
Call the resulting endpoints L_d and U_d. Every actual offset in
that column satisfies `L_d<=e<=U_d`.

For a column with J squared greater than H, choose e*=L_d when J>0
and e*=U_d when J<0, and put K*=15e*-s. For sufficiently large b,

```text
J*(J*b+K*)>0.
```

At such b, every admissible K has
`(J*b+K)^2 >= (J*b+K*)^2`: if J is positive, both expressions are
positive and K* is the smallest K; if J is negative, both are
negative and K* is the largest K. Therefore

```text
N(b;K) >= N(b;K*).
```

For each column, save an integer B_d whose next integer q=B_d+1
satisfies all three exact tests

```text
J*(J*q+K*)>0,
N(q;K*)>0,
dN/db(q;K*)>0.
```

The positive leading coefficient makes the last two inequalities
persist for all b>=q. The first also persists because its slope is
J squared. Thus no genuine center in that column has b>B_d.
An integer square-root bound on the quadratic's largest real root
constructs q; the three displayed integer tests certify it directly.
The proof does not rely on the quality of a floating-point root.

The maximum B_d is **5580 for odd centers** and **2127 for even
centers**, across 16,253 and 7,011 positive columns respectively.
These are conservative common bounds, not the exact largest bound
of an attainable form. The inherited chain theorem supplies every
legal base `b=2 modulo 16` below them and its exact maximum n.
All these finitely many pairs receive full digit checks in Section 6.

Two exploratory relaxations explain the eventual design. Bounding
J and K independently gave odd/even bounds 166496 and 25717. Using
the polygon but ignoring the d lattice gave 85825 and 12693.
Retaining the proven d residue reduces them to 5580 and 2127.
All three are safe upper bounds; the latter makes a much smaller
numeric proof certificate. The polygon alone is not an exact support
representation and is not used to certify multiplicities.

## 4. Exact support only in the remaining band

The remaining d columns are

```text
Odd:  -2506 <= d <= -1450, d=2 modulo four: 265 columns.
Even:    346 <= d <=   874, d=2 modulo four: 133 columns.
```

Their complete actual forms and multiplicities are produced by the
[packed band method](suffix-band-compression.md). Its integral
coordinates are `x=Delta d/4` and `y=(Delta d+Delta e)/15`.
Complementing negative-x variables makes x increments nonnegative.
A partial x column is discarded only when the sum of all remaining
increments cannot reach the required band. Each retained column's
y polynomial is stored in disjoint integer fields, with field width
strictly larger than the number of free bits. The coefficient of
any monomial is at most the total number of assignments, so fields
cannot carry into one another.

The final band contains

| Center | Distinct forms | Word/parity multiplicity |
| --- | ---: | ---: |
| Odd | 438106 | 1050956596 |
| Even | 99593 | 71774797 |
| Total | 537699 | 1122731393 |

The rest of the Boolean word space was covered by the norm envelope.
The packed representation is an exact compression of integer counts,
not machine floating-point arithmetic or a truncated convolution.
Its separate certificate and independent controls are prerequisites
of the present arithmetic classification.

## 5. Complete conic and recurrence elimination

For each of the 398 retained d columns, independently reconstruct
the first three canonical C values. Their gcd is one in every column.
Because C depends only on d, this proves that every pair normalization
factor is one, independently of e. This is a checked property of
these five-edge bands, not an assertion about arbitrary suffixes.

At every form, the primitive conic has nonzero constant by the frozen
all-length theorem. An integer center requires odd C_n to divide D_n,
so C_n must divide the odd part Z of that conic constant. The largest
absolute odd constant is 564668875 in the odd band and 99046375 in
the even band. Exact trial factorization therefore gives finite
signed divisor lists; every factorization stays within its declared
prime range.

First separate targets attained at exact signed anchors found between
-12 and 18. The [index-isometry theorem](dyadic-index-isometry.md)
proves uniqueness over all signed integer indices. A negative anchor
excludes every nonnegative index. A nonnegative anchor is the only
possible hit and still must give an integer base, a legal hierarchy
index, and valid digit columns. Auxiliary negative values are computed
as rational numbers; they are never interpreted as carry lengths.
The anchor search window is a finite source of exact witnesses, not
a cutoff on the theorem's indices.

For every unanchored target, complete modular recurrence orbits remove
residues that never appear. The recurrence is

```text
C_(n+3)=-3*C_(n+2)+12*C_(n+1)+64*C_n.
```

Each used orbit lists all states and closes at its initial state.
State equality, rather than a repeated first coordinate, determines
closure. No incomplete orbit contributes to an exclusion. Equivalent
orbits are shared only when both modulus and initial triple agree.

The complete reduction covers 16,627,930 signed divisor targets,
including 76,629 exact anchor hits. The anchors actually used range
from -6 through 6; the larger discovery window is not needed as a
theorem hypothesis. The saved excluding catalogue contains 1,014
closed orbits and 72,376 states in total.

The initial prime list through 139 left exactly one target:

```text
(a,c,d,e)=(1451,3346,-2494,11689),
(C0,C1,C2)=(-4993,-59561,1455),
Z=226646125, target=-45329225.
```

The full orbit modulo 149 has 1850 states and retains the target.
Modulo 151 the full orbit has 75 states and excludes it. Both the
retaining control and the excluding orbit are saved. This closes
the entire five-edge divisor reduction without increasing the
10,000-state orbit cap or leaving an unresolved target.

## 6. Full digit feasibility and complete accepted words

Every nonnegative anchor gives its only possible base `b=-D_n/C_n`.
Reject nonintegral bases, bases below two, and indices beyond the
exact early-chain limit. The conic branch has 1,154 surviving form
candidates and 898 distinct `(n,b)` pairs. The positive norm envelopes
supply 467 pairs; after deduplication their union has 1,241 pairs.

For every pair, explore exactly five suffix edges. The first layer
uses all 16 permitted carry choices, and every later layer all 256
choices. Check integrality and every original digit bound at each
edge, then the odd and even center equations. There is no frontier
cap. Across 6,205 layers, 24,671 states are retained.

Every layer has its edge count equal to its state count. Starting
from its single hierarchy state, induction therefore shows that
no two incoming histories merge. Storing one path per state loses
no accepted word in this enumeration. This is why the six-row table
is a complete word classification, not merely one representative
from each accepting final state. The certificate records every
layer's edge count, state count, and ordered-state digest.

All six accepting suffixes are replayed through both complete
fixed-width core maps. The four shorter cores remain certified by
the frozen prerequisite. The duplicate width-thirteen binary core
is explicitly identified before stating the nine distinct-core total.

## 7. Reproduction and evidence boundaries

```bash
python3 scripts/certify_suffix_band_compression.py
python3 scripts/validate_suffix_band_compression.py
python3 scripts/certify_dyadic_five_suffixes.py
python3 scripts/validate_dyadic_five_suffixes.py
python3 -m unittest tests.test_suffix_norm_envelopes
```

The arithmetic certificate is `results/dyadic_five_suffixes.json.gz`.
It stores affine inputs, convex polygons and all column bounds,
complete conic reductions, shared closed orbits, exact anchors,
all remaining form candidates, complete numeric frontier summaries,
and accepted core witnesses. Its source map binds the separate
packed-band certificate and validation as well as the frozen
four-edge and index-isometry packages.

Independent validation reconstructs the affine form from original
digit columns, verifies polygon containment and the necessary lattice,
checks every column inequality and conic divisor reduction, replays
every modular state and anchor, and rebuilds every numeric frontier.
Regression tests separately retain signed convex increments, negative
fractional rounding, and controls against the complete three-edge
form table. File hashes, regression tests, and finite controls do not
replace the exact coverage and all-index uniqueness arguments above.
