# Seven columns separate decimal carry records

**English** · [简体中文](decimal-collision.zh-CN.md) · [Topic index](topics.md)

**Six columns leave exactly four ambiguous points on the circle. Seven leave none.** This is an exact result for the [local digit equations](decimal-entropy.md), even on an infinite time interval. It gives a finite decoding rule for real integers.

Use the [circle encoding](decimal-coding.md) with $D=2^{32}$. The same 53-step growth word repeats. Each strip starts at a neutral cut. Only the first of the $k$ inner columns has to avoid nine, including the final row for a finite strip. The gate after the last column is free. We count distinct low records, even if a record admits several different interiors.

## 1. A finite comparison with no closing condition

Suppose two strips have equal high bits $\delta$ on flats. Their first sums stay distinct if they start distinct. If they start equal then all first sums and all low readings agree by the first-column equations. We therefore need only compare distinct unordered pairs of initial sums.

Use **eleven blocks**, or 583 additions and 352 high bits. At six columns there are 108 possibilities for the initial pair together with the entire high record. Projecting to the first two words gives exactly the four rows below. The last column is the pair after the first block.

| Initial pair | First word | Second word | Pair after 53 steps |
|---|---:|---:|---|
| 7, 8 | 3713813237 | 3713813237 | 7, 8 |
| 0, 8 | 626805493 | 3713813237 | 7, 8 |
| 10, 11 | 581154058 | 581154058 | 10, 11 |
| 10, 18 | 3668161802 | 581154058 | 10, 11 |

Here is the exhaustive calculation. For each first sum keep the set of possible remaining five sums as a set of **vectors**. Initially all $19^5$ vectors are allowed on either side. Try each common high bit. The first column determines its next sum and the gate for column two. Take all successors of each vector, joining the adjacent gates. Reject an empty set or a first sum of nine. Sort the new pair, exchanging the two sets when necessary. A pair of sets suffices because the two interiors interact only through the common bit. Induction on time gives exactly the possible records.

[Python](../scripts/decimal_collision.py) applies this rule directly at six columns. [C++](../scripts/decimal_collision.cpp) first filters with four columns, then five, then six. In each layered graph it discards dead ends and merges vertices only when their first sums and the two labelled successor classes agree. Backwards induction preserves the suffix language. The two computations agree on the total and the four prefixes in the [report](../results/decimal_collision.json).

At seven columns the member starting at eight fails by step 52 for the first row and by step 100 for the second. The [time-layer verification](decimal-laps.md) adds one column at a time with these prescribed high bits. Complementing all sums as $18-q$ covers the other two rows. Hence on any two **actual** neutral intervals with room for seven columns, activity and equal high bits for these 583 additions force the same low record and the same first sum at every observed time. The 52 and 100 checks use the specific prefixes in the table.

## 2. Exact exceptions on an infinite interval

Put

```math
u=\frac{3713813237}{4294967295},\qquad
v=\frac{626805493+u}{D}=u-\frac{23}{32}.
```

**One-sided case.** The only points with two distinct low records are $u,1-u,v,1-v$. All four have exactly two. Indeed equality on the circle forces common high bits by the [integer test](decimal-coding.md). Two distinct records must have different first sums. Slide the eleven-block test forward by one block at a time. The first and third pairs in the table repeat with the indicated words. The second and fourth have just one preliminary block. No third initial sum can coexist with either member of a pair for the same first word.

For existence the [six-column examples](../formal/DecimalCollision.lean) give two first rows and two loops. The rightmost input is the 53 high carries supplied at the inner boundary as a binary integer, most significant bit first with leading zeros. Each preliminary step in the table means a whole block.

| Name | Initial sums | Inner input | Next row |
|---|---|---:|---|
| A | 0, 6, 0, 9, 9, 11 | 2867555028758669 | C |
| B | 8, 1, 7, 6, 2, 2 | 2904835738420485 | D |
| C | 7, 18, 4, 15, 5, 11 | 159077570719949 | C |
| D | 8, 9, 3, 12, 7, 0 | 2410903761887237 | D |

Starting at C or D gives the point $u$. Starting at A or B gives $v$. The low records of C and D differ. Complementation gives the other two points. These are exact local solutions. Neither the outer digits nor a moving decimal centre have been supplied.

**Two-sided case.** Only the constant points with coordinates $u$ and $1-u$ remain. Indeed distinct histories cannot merge even in the past, since each first-sum map for a common high bit is injective. The preliminary pair has no predecessor in the table.

## 3. What the realization loses

The two exceptional points generate the entire fixed subgroup of $X_D$. A fixed coordinate satisfies $(D-1)x=0$, and [the numerator of the first fraction is coprime to its denominator](../formal/DecimalCollision.lean). The subgroup therefore has **4,294,967,295 elements**. Its character module is

```math
R_0/(D-z,z-1)\simeq\mathbb Z/(D-1)\mathbb Z .
```

Over $R_0=\mathbb Z[z,z^{-1}]$ the two generators share no irreducible factor. The module is finitely generated and supported in codimension two. With the [same rank-one realization](decimal-coding.md), the [exactness theorem of SAC II](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5365-L5388) sends it to zero. Equivalently, multiplication by $z-1$ on $R_0/(D-z)$ becomes an isomorphism after realization. The nonzero fixed subgroup and the two exceptional points are features of ordinary arithmetic. The length calculation by itself cannot locate them.

## 4. Stability at seven columns

For two distinct one-sided records let $n$ count their common initial blocks and let $d$ denote circle distance. At seven or more columns,

```math
D^{-13}D^{-n}\le d(x_0,\widetilde x_0)\le21D^{-n}.
```

The upper bound uses the common costs and the lift interval. For the lower bound put $m=\max(11,n+1)$. If all first $m$ high words agreed, the first eleven would determine the first sum, then the remainder would determine all readings through block $m$. This contradicts the first difference. Thus the two points lie in different intervals of length $D^{-m}$ in the partition for base $D$. Each point stays at least $D^{-m-2}$ from the endpoints of its interval because the following two words cannot be all zero or all one. This also treats wraparound. Hence the inverse is continuous with an explicit bound.

The [proof report](../results/decimal_collision_lean.json) covers the carry equations, the bounded integer criterion and the examples. The finite graph exclusion and its sliding-window consequences are separate arguments. The next [finite tests](decimal-forcing.md) show how quickly the two periodic readings force the first sum to become nine in a wider strip.

```bash
xmake -b decimal_collision
python3 -I -B scripts/decimal_collision.py --native --lean
python3 -B -m unittest tests.test_decimal_collision
```
