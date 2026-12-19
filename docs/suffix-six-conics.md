# Complete arithmetic reduction of the six-edge nonpositive bands

The complete 10,719,007-form support from
[the six-edge support certificate](suffix-six-support.md) reduces to
2,400 form/index/base rows, representing 739 distinct `(n, base)` pairs.
This is an all-index arithmetic reduction: no bound on the unknown
nonnegative hierarchy index is assumed. The remaining pairs require
the separate digit-feasibility classifier in
[the six-edge classification](dyadic-six-suffixes.md).

The reduction examines 395,516,106 signed-divisor incidences. Exactly
607,930 incidences equal a certified signed-index anchor; the others
are excluded by complete modular recurrence orbits. No target remains
unresolved. These are structural results within the fixed-suffix model,
not an ordinary Lychrel construction or a claim of literature novelty.

## 1. Frozen domain and the smaller quadratic

The input is `results/suffix_six_support.json.gz`, independently checked
by its transposed Boolean-support validator. Its compact rows store
`(d, minimum_e, bits)`, where bit `j` represents `e=minimum_e+15*j`.
No decoded table of millions of forms is created.

| Parity | Canonical `(a,c)` | Allowed d columns | Supported forms |
| --- | --- | --- | ---: |
| Odd | `(2339,-16286)` | `6262,6266,...,10486` | 8,752,356 |
| Even | `(-8143,2902)` | `-1518,-1514,...,594` | 1,966,651 |

The [primitive conic theorem](suffix-primitive-conics.md) gives, for
length `k>=2`,

```text
s=(2a+8c)/15,  j=d+s,  u=(d+e)/15,
F=j^2-9ju+24u^2,
Zprimitive=6400*(3F-32*16^(k-2))  [odd],
Zprimitive=6400*(3F- 8*16^(k-2))  [even].
```

Here `d=2 mod 4`, while `s=-8374` in the odd case and `s=462` in the
even case. Therefore `j` is divisible by four. Set `r=j/4`. At `k=6`,

```text
Q(r,u)=12r^2-27ru+18u^2-A,
A=524288 [odd],  A=131072 [even],
Zprimitive=25600*Q,
Zodd=25*odd_part(abs(Q)).
```

The substitution follows by inserting `j=4r` into `F`, factoring four
from the parenthesized expression, and using `16^4=65536`. In both
parities `Q=1 mod 3`, because every quadratic coefficient is divisible
by three and `A=2 mod 3`. Thus `Q` is nonzero; an infinite divisor list
from a zero conic constant is impossible.

For an integer center, the canonical odd numerator `C_n` divides
`D_n`. Reducing the primitive conic modulo `C_n` gives `C_n | Zprimitive`;
because `C_n` is odd, it is one of the signed divisors of `Zodd`.
The universal primitive theorem justifies this exact normalization;
there is no omitted common odd factor or heuristic constant reduction.

## 2. Exact factorization at every support point

For fixed `r`, `Q` is a convex quadratic in `u`. Its positive-definite
part satisfies

```text
72*(Q+A)=(36u-27r)^2+135r^2 >= 0.
```

Consequently the maximum of `abs(Q)` over a full fibre interval is
bounded by its endpoint values and `A`. Checking all 1,586 endpoint
pairs gives the following exact conservative bounds. These bounds
also cover holes inside the Boolean support.

| Quantity | Odd | Even |
| --- | ---: | ---: |
| r range | -528 to 528 | -264 to 264 |
| u range | -5216 to 5731 | -2438 to 2407 |
| e range | -84626 to 76927 | -35716 to 35843 |
| Absolute Q upper bound | 616,334,554 | 108,857,491 |
| Maximum absolute C for indices 0 through 18 | 3,583,036,636,309,063 | 2,264,760,420,981,507 |
| Maximum absolute D for indices 0 through 18 | 98,439,933,833,714,930 | 41,335,400,922,507,642 |

Both Q bounds are below `25000^2=625000000`. The producer trial-divides
the absolute odd part of Q by primes through 25,000, and then adds two
to the exponent of five. Enumerating the resulting factorizations gives
each positive divisor of `Zodd` once, followed by its two signs.

The independent C++ verifier uses a different factorization mechanism.
For a fixed column it sieves the full integer u interval. The quadratic
discriminant and roots, for primes `p>=5`, are

```text
Delta = (-27r)^2-4*18*(12r^2-A) = 72A-135r^2,
u = (27r +/- sqrt(Delta))/36 mod p.
```

It builds exact square-root lookup tables, visits the one or two root
progressions, and removes every power of p from the corresponding
residuals. Powers of two are removed initially; three never divides Q.
After all primes at most 25,000 are removed, any residual greater than
one is prime: a composite residual would contain two factors exceeding
25,000 and would exceed the bound above. Every factorization is also
multiplied back to its original odd Q.

The verifier independently reconstructs the unsimplified canonical
constant at every supported point:

```text
H=4a^2+2ac+4c^2,
J=15d+2a+8c,  K=15e-2a-8c,
raw=256*(38J^2-29JK+8K^2)-3000H.
```

It checks exact divisibility by 225, removes powers of two from
`abs(raw/225)`, and checks equality to `25*odd_part(abs(Q))`. Its divisor
generation first enumerates divisors of odd Q, adjoins multipliers
`1,5,25` and both signs, then sorts and deduplicates. This independently
checks the producer's exponent-of-five adjustment.

## 3. Signed anchors eliminate an unbounded index search

The exact numerator sequence has

```text
C0=a+10c+16d,
C1=9a+26c+64d,
C2=49a+170c+256d,
C_(n+3)=64C_n+12C_(n+1)-3C_(n+2).
```

The producer computes all rational values for `-12<=n<=18`, retaining
every integral anchor. Backward steps divide by 64 exactly using
`Fraction`. The independent Python verifier instead computes powers
of the rational transfer matrix and its inverse. The certificate saves
every retained target/index pair, including integral zero values at
negative indices; no divisor target is zero, so those zero anchors
never participate in an exclusion.

This finite anchor interval is a discovery device, not a cutoff on
the possible solution index. The
[signed-index isometry theorem](dyadic-index-isometry.md) proves

```text
v3(C_m-C_n)=v3(m-n)  for all distinct integer m,n.
```

In particular the sequence is injective over all signed integer
indices. If a signed divisor target equals an anchor at a negative
index, it cannot occur at any nonnegative index. If it equals an anchor
at a nonnegative index, that is its only possible solution index.
Every target with no anchor must instead be excluded by a complete
modular orbit. The final empty unresolved list verifies that this
alternative covers the entire finite divisor domain.

For a nonnegative anchor index, calculate

```text
D0=-2a-4c+16e,
D1=-18a-52c+64e,
D2=30a-84c+256e,
D_(n+3)=64D_n+12D_(n+1)-3D_(n+2),
base=-D_n/C_n.
```

Retain only integral bases at least two, congruent to two modulo
sixteen, satisfying the exact chain condition

```text
2n+4 <= v2(8*base^2+29*base+38).
```

These are necessary arithmetic conditions. Digit inequalities and
carry-word realization are left to the complete numeric reconstruction.

## 4. Complete modular orbits and the two extra primes

For each column and modulus, iterate the triple

```text
(x,y,z) -> (y,z,64x+12y-3z) mod m
```

from `(C0,C1,C2) mod m`. A target can be excluded only if the triple
returns to its exact initial state within the unchanged 10,000-step
cap, and the target residue is absent among all first coordinates.
An incomplete orbit permits no exclusion. Both implementations record
every unresolved target explicitly. This run has zero incomplete
orbits and zero unresolved targets.

The original moduli were

```text
8,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,
79,83,89,97,101,103,107,109,113,127,131,137,139,149,151.
```

After exact anchors and those complete orbits, 23 form/target incidences
remained, representing 17 distinct `(parity,d,target)` triples. Their
full records are retained in `prior_survivor_incidences` in the result
artifact, and are listed below so that this intermediate obstruction
does not disappear behind the final empty unresolved list.

| Parity | d | e | Zodd | Target |
| --- | ---: | ---: | ---: | ---: |
| odd | 6298 | -57253 | 4070471125 | 4651967 |
| odd | 6322 | -29872 | 315698375 | 12627935 |
| odd | 6898 | 35432 | 2157144275 | -191321 |
| odd | 7450 | -40240 | 906208625 | 699775 |
| odd | 8110 | -38860 | 446999275 | 5258815 |
| odd | 8110 | 21155 | 446999275 | 5258815 |
| odd | 8226 | -30876 | 487818125 | -97563625 |
| odd | 8694 | -51159 | 1874119625 | -74964785 |
| odd | 8694 | 35571 | 1874119625 | -74964785 |
| odd | 9022 | -54382 | 277531225 | 12066575 |
| odd | 9022 | 39983 | 277531225 | 12066575 |
| odd | 9046 | 57209 | 4136961125 | -827392225 |
| odd | 9054 | -21984 | 107211775 | 20519 |
| odd | 9054 | 7701 | 107211775 | 20519 |
| odd | 9078 | -24648 | 75543725 | -26185 |
| odd | 9078 | 10452 | 75543725 | -26185 |
| odd | 9078 | 53907 | 3715782425 | -26185 |
| odd | 9290 | -59825 | 5630960725 | 2014655 |
| odd | 10298 | -32033 | 1471575625 | -22639625 |
| odd | 10342 | 50843 | 3096042275 | -59545 |
| even | -1074 | 24864 | 649734125 | 4480925 |
| even | -754 | -23486 | 273462175 | 163261 |
| even | 58 | 26162 | 152922875 | 873845 |

The transfer characteristic polynomial factors as

```text
t^3+3t^2-12t-64=(t-4)*(t^2+7t+16).
```

The quadratic discriminant is -15. For a prime `p>5` with -15 a
quadratic residue, all three eigenvalues are nonzero and distinct in
the prime field: the quadratic has distinct roots, its constant term
is 16, and substituting 4 gives 60, nonzero for such primes. Therefore
the transfer matrix is diagonalizable and its `(p-1)`st power is the
identity. All modular orbit lengths divide `p-1`.

The next two such primes after 151 are 167 and 173. They give short
complete orbits without raising the existing cap. Actual periods are
83 and 86, respectively. Modulus 167 eliminates 15 incidences covering
11 distinct column/target triples. Modulus 173 eliminates the remaining
eight incidences covering six distinct triples. Thus all 23 incidences
are excluded for every nonnegative index.

## 5. Integer safety and evidence representation

Both C++ helpers validate the frozen d bands, `abs(e)<=85000`,
`abs(u)<=5731`, the 31-index anchor range, hexadecimal digits, input
streams, and output streams. Bit offsets are explicitly converted to
signed integers before adding a possibly negative u origin.

The Q calculation fits signed 64-bit arithmetic even under the
looser triangle bound 676,769,330. For the raw conic, `abs(J)<=31680`,
`abs(K)<=1400610`, and `H<=1006632960` give the triangle bound
4,359,774,598,963,200, also below the signed 64-bit maximum. Divisors
are bounded by `25*625000000`; modular transfer operations are smaller.

The D recurrence and candidate quotient use signed `__int128`. For
each fixed n, D is affine in e, so its absolute maximum on a fibre
occurs at an endpoint. Exact endpoint replay proves the bounds in
Section 2 and, in particular, `abs(D_n)<10^17` for `0<=n<=18`.
Any integral candidate base is therefore at most `10^17`, and
`8*base^2+29*base+38 < 2^127`. Both helpers assert this bound before
forming the wide square. The independent Python candidate check uses
unbounded integers. No intermediate depends on unsigned wraparound or
on an overflowing 64-bit D calculation.

The compressed certificate saves all 1,586 columns, their per-modulus
exclusion histograms, all exact anchors, all 2,400 candidate rows,
all 739 pairs, and all 23 intermediate survivor incidences. Equal
initial modular triples are shared across columns. Each orbit record
contains the initial triple, period, closing triple, residue bitset,
and SHA-256 of the ordered state triples encoded as little-endian
unsigned 16-bit values. The independent verifier reconstructs every
state and verifies first return and the full residue set. A digest
alone is never treated as an orbit proof.

The two C++ sources are durable repository files. Each wrapper builds
its own helper below `/tmp` with `c++ -O3 -std=c++17`, with assertions
enabled, and saves the compiler version, flags, and source SHA-256.
The producer and validator have separate factorization, divisor,
anchor, and modular-orbit implementations. The verifier compares every
column count and exclusion histogram, all candidate rows, and both
survivor lists, rather than merely comparing aggregate totals.

## 6. Reproduction and scope

```bash
python3 scripts/certify_suffix_six_conics.py
python3 scripts/validate_suffix_six_conics.py
```

Outputs are `results/suffix_six_conics.json.gz` and
`results/suffix_six_conics_validation.json`. They bind the frozen
extension checkpoint
`bde7ef5c51a2d3f2ead1782501652d6a930a4bfa1ff779450e682bdb1ac3d043`
and their relevant prerequisite artifacts and sources.

Exactly 74 of the 739 saved pairs lie above base 96,963, the previously
certified maximum for the positive-leading six-edge branch. That fact
explains why the nonpositive-band argument is necessary: the positive
norm bound alone does not classify the whole six-edge problem. The
separate [combined classifier](dyadic-six-suffixes.md) reconstructs all
739 pairs and decides their actual digit feasibility. This arithmetic
certificate supplies no assertion about arbitrary suffix lengths or
ordinary infinite reverse-and-add trajectories.
