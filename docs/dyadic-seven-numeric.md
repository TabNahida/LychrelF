# Seven-edge positive-norm closure and an all-length first-edge lattice

## 1. Results and exact scope

For the specified dyadic boundary and first-edge family of the
[six-edge classification](dyadic-six-suffixes.md), the positive-leading
norm branch at seven suffix edges is complete over every base and every
legal hierarchy index. Exactly six occurrences accept in this branch:

| n | Base | Center | Fixed width | Core value |
| ---: | ---: | --- | ---: | ---: |
| 0 | 2 | Even | 16 | 4465 |
| 0 | 2 | Even | 16 | 12961 |
| 0 | 2 | Odd | 17 | 26273 |
| 1 | 2 | Odd | 19 | 33521 |
| 1 | 2 | Even | 18 | 20881 |
| 1 | 2 | Odd | 19 | 39857 |

The exact attainable column extrema prove base bounds **111488 for odd
centers** and **101770 for even centers**. Every legal pair up to the
larger bound is reconstructed. The full bounded domain also contains
eight nonpositive-leading occurrences, which are finite controls for a
separate unbounded arithmetic problem. This note does not classify the
entire seven-edge nonpositive branch.

The all-length result is different: the permitted first edge forces
`d+c=0 mod4` and `j=d+(2a+8c)/15=0 mod4` in every canonical center row.
For every suffix length k>=2 this gives the smaller primitive constant

```text
Z=25600*(12r^2-27ru+18u^2-A_k),
r=j/4, u=(d+e)/15,
A_k=8*16^(k-2) [odd], A_k=2*16^(k-2) [even].
```

This is an identity within the specified first-edge family, not a
normalization assumed for arbitrary boundaries. Fixed-width core words
retain leading zeros and are not asserted to be ordinary Lychrel seeds.

## 2. Why the additional lattice restriction holds at every length

The starting carry is `00001100`. The allowed next carry is
`(0,g,0,f,1,epsilon,0,h)`, with four independent binary choices.
Write the exact digit-coordinate update as

```text
4p'=-3p-2t+u*b+w,
4t'= 2p-4t+v*b+z.
```

Substituting this first edge into the original columns gives

```text
u=2, v=4,
w=-1-epsilon-2g-4h,
z=-2-2epsilon+4f.
```

In particular the two base coefficients are independent of all four
free carry bits. Pull an integer center numerator
`A*p'+C*t'+D*b+E` back across this edge. Its new row has

```text
a=-3A+2C,
c=-2A-4C,
d=2A+4C+4D=-c+4D.
```

Therefore `d+c` is divisible by four. At k>=2, for both center parities,
the chronological first edge is the last edge across which the center
row is pulled back. The row entering that final pullback may depend on
the rest of the word, without affecting the conclusion. The congruence
does not come merely from a list of sampled affine increments.

For the row-only transfer, define `R=2a-7c`. The next row satisfies

```text
R'=2*(-3a+2c)-7*(-2a-4c)=4R+60c.
```

At length one the odd canonical row is `(11,-14)`, obtained by pulling
the odd center row `(-1,4)` back once. The even canonical row is
`(-7,-2)`, obtained by subtracting the last high digit from the last low
digit. Their R values are 120 and zero. Thus `R=0 mod60` at every
length by induction. In particular `(2a+8c)/15=R/15+c` is integral,
and

```text
j=d+(2a+8c)/15=(d+c)+R/15=0 mod4.
```

The previous all-length carry potential supplies `d+e=0 mod15`, so
both `r=j/4` and `u=(d+e)/15` are integers. In the
[primitive normalization](suffix-primitive-conics.md), substitute
`j=4r` into `F=j^2-9ju+24u^2`. Then

```text
3F=48r^2-108ru+72u^2=4*(12r^2-27ru+18u^2).
```

Factoring the same four from the remaining power-of-sixteen term proves
the formula in Section 1. Its quadratic `Q=12r^2-27ru+18u^2-A_k`
is always one modulo three, since `A_k=2 mod3`. Hence it is never zero.
For an integer center the odd C numerator must divide
`25*odd_part(abs(Q))`. At seven edges the two A values are 8388608
and 2097152. This reduction provides finite signed targets; it does
not itself settle their recurrence indices or digit feasibility.

The producer saves all sixteen first-edge translations. The independent
verifier solves their original scalar columns, then checks the linear
row identities by their coefficients. The transfer induction and
polynomial substitution establish the unlimited-length claims.

## 3. Exact column extrema and the complementary norm regions

The seven-edge canonical affine data are

| Center | Baseline `(a,c,d,e)` | Free bits | Reachable d columns |
| --- | --- | ---: | ---: |
| Odd | `(-39589,60466,-60466,-2339)` | 50 | 353700 |
| Even | `(30233,4678,-4678,8143)` | 46 | 165660 |

Each offset pair is the baseline plus a Boolean sum of the saved
increments. These represent `2^50+2^46` word/parity assignments.
The independent validator derives the entire affine expression from
formal digit columns; it does not infer affineness from single-bit
samples used to extract the producer's coefficients.

For each reachable d, exact skip/take propagation records the least
and greatest e. Both extrema are attained. Intervening e values need
not be supported; the interval is used only as a necessary relaxation.
The producer complements negative d shifts and works in normalized
lattice coordinates. The independent implementation processes the
original signed increments in reverse order and propagates integer
word counts together with extrema. It checks every extremal row and
the total Boolean word count. A separate one-dimensional Boolean
bitset checks each saved prefix reachable-column count.

Put

```text
H=4a^2+2ac+4c^2,
J=15d+2a+8c, K=15e-2a-8c,
N(b)=8*(J^2-H)*b^2+(16JK-29H)*b+8K^2-38H.
```

Every genuine center satisfies `N(b)<=0`. The positive region has
`J^2>H`. If J is positive, take the column's least e; if J is negative,
take its greatest e. For the resulting K, the certificate gives an
integer q such that

```text
J*(J*q+K)>0,
N(q)>0,
N'(q)>0.
```

The positive leading coefficient makes all three inequalities persist
for larger bases. The chosen endpoint minimizes the squared linear
expression in this range, so no attainable e in the column can give a
center at b>=q. Checking these integer inequalities suffices to prove
the saved bound q-1, independently of its construction by integer
square roots. The proof is the same endpoint argument used at six edges.

There are 349469 odd and 163545 even positive columns, or 513014 in
total. The complementary nonpositive bands are

```text
odd:  d=-35430,-35426,...,-18510   [4231 columns],
even: d=-10754,-10750,...,-2298    [2115 columns].
```

This note does not compute their complete two-dimensional support.
Every reported extremum and norm bound is exact, but an interval
between extrema must not be substituted for actual affine support in
an arithmetic classification.

## 4. Complete bounded digit reconstruction and the first terminal merges

The chain theorem gives exactly

```text
b>=2, b=2 mod16,
0<=n<=floor((v2(8b^2+29b+38)-4)/2).
```

Taking every such pair with b<=111488 yields **9289 pairs**, **65023
layers** and **260176 states** counted across all frontiers. The largest
encountered index is six as a consequence of the proved base range.
No separate index or numeric-state cutoff is imposed.

A new issue first appears at length seven: the final layer has merged
incoming edges in the two binary parameter cases.

| n | Base | Depth | States | Incoming edges |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 2 | 7 | 59 | 62 |
| 1 | 2 | 7 | 58 | 61 |

It would be false to repeat the previous claim that every layer has a
unique path to each state. All layers **before depth seven**, however,
still have equal edge and state counts. Induction gives a unique
history to each preterminal state. Both the producer and the original
raw-column verifier test acceptance on **every terminal incoming edge
before deduplicating its target state**. Thus each complete seven-edge
history is tested even if final states merge. The six excess incoming
edges do not cause missing acceptances. This argument does not justify
discarding histories at a nonterminal merge in a longer search.

The complete bounded acceptance list is:

| n | Base | Center | Width | Core value | Norm branch |
| ---: | ---: | --- | ---: | --- | --- |
| 0 | 2 | Odd | 17 | 8561 | Nonpositive |
| 0 | 2 | Even | 16 | 4465 | Positive |
| 0 | 2 | Odd | 17 | 9521 | Nonpositive |
| 0 | 2 | Even | 16 | 9361 | Nonpositive |
| 0 | 2 | Even | 16 | 5041 | Nonpositive |
| 0 | 2 | Even | 16 | 12961 | Positive |
| 0 | 2 | Odd | 17 | 26273 | Positive |
| 0 | 52866 | Even | 16 | Known six-edge core | Nonpositive |
| 1 | 2 | Odd | 19 | 33521 | Positive |
| 1 | 2 | Even | 18 | 17137 | Nonpositive |
| 1 | 2 | Odd | 19 | 35441 | Nonpositive |
| 1 | 2 | Even | 18 | 20881 | Positive |
| 1 | 2 | Odd | 19 | 39857 | Positive |
| 1 | 2 | Even | 18 | 18289 | Nonpositive |

The exact suffix words, all fixed-width digits, and direct integer
witnesses are in the certificate. Each norm sign is reconstructed
from the actual accepted word. Nine binary cores are new to the
cumulative six-edge list; these are finite certified witnesses, not a
complete all-base seven-edge catalogue. In particular the bound 111488
must not be applied to the nonpositive region.

The value 9361 continues a familiar fixed-state binary loop; merely
seeing its repeated digit block does not produce another base or a new
ordinary family. The distinction between a full numeric-state loop
and a carry-only cycle remains as proved in
[the earlier pumping analysis](core-base-carry-pumping.md).

## 5. Reproduction and remaining work

```bash
python3 scripts/certify_dyadic_seven_numeric.py
python3 scripts/validate_dyadic_seven_numeric.py
```

The independent validator checks the original formal affine columns,
every signed-column extremum, every norm endpoint inequality, the exact
legal-pair set, all digit frontiers, terminal-merge coverage, and every
accepted full-integer witness. It imports no new producer logic.

The all-length lattice proof and the complete positive branch are
settled here. Exact nonpositive support, its all-index signed targets,
and any possible bases beyond 111488 must be handled separately before
claiming a full seven-edge classification. Future longer suffixes must
also preserve all histories through nonterminal state merges.
