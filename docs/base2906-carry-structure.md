# Carry structure of the base-2906 core

**English** · [简体中文](base2906-carry-structure.zh-CN.md) · [Topic index](topics.md)

The base-2906 minimum core is not obtained by directly splicing the
minimum base-1010 path, although both cores have width fifteen. Their
only common eight-carry state supports two possible cross-splices, and
both are infeasible at **every integer base**. More strongly, no positive
closed carry excursion from the specified short-path catalogue can be
inserted anywhere along the base-2906 path. This excludes arbitrarily
many repetitions, rather than merely a finite pumping budget.

The positive structural connection is to base 26. The first edge of the
2906 symbolic path already accepts the width-three base-26 core; its
seven-edge continuation instead forces base 2906. A controlled
width-fifteen edit search finds the familiar base-26 run construction as
the closest other accepting path within its stated domain.

These conclusions concern fixed carry layouts and the precise catalogue
defined below. They do not exclude other wider cores, other carry
catalogues, or new accepting bases. They do not claim that the base-2906
ordinary Lychrel family is unique. No literature novelty is claimed.

## 1. Symbolic coordinates and source paths

Use folded state
$`(p,t,c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R)`$ from
[Parametric core-base classification](parametric-core-base-classification.md).
The two digit coordinates are affine rational functions of the base.
Fixing the next eight carries determines the next two digits uniquely.
All eight intermediate digits must be integral and lie in $`[0,b-1]`$.
The exact legal base domain is one arithmetic progression intersected
with an interval. No numerical base cutoff is imposed.

For an odd center, equal $c$ and $d$ carry pairs are necessary, and the
remaining equality is

```math
E(b)=4t-p+2e_L+h_L-b(2e_R+h_R)=0.
```

The two shortest source paths are read from the saved BFS witnesses,
without rebuilding or changing their minimum-width certificates. Carry
strings below use the field order displayed above, omitting $p,t$.

```text
1010:
10001110 -> 00011101 -> 01101110 -> 10011100
         -> 01101100 -> 10011100 -> 00111101 -> 00111110

2906:
10011110 -> 00111100 -> 01101100 -> 11001000
         -> 11000000 -> 11000001 -> 10010110 -> 00111001
```

The different initial carry states matter. The base-1010 source is
$Q_0=((b+2)/4,(b-2)/2,\ldots)$, whereas the base-2906 source is
$Q_1=((b+2)/4,b/2,\ldots)$. The only carry vertex shared by the two
displayed paths is `01101100`, reached at depths four and two
respectively. Sharing eight carries does not make the digit coordinates
interchangeable.

## 2. The exact base-2906 affine path

The table records the complete successful symbolic continuation before
the center is imposed. At each depth the legal domain is
$b\equiv r\pmod M$, $b\ge L$, with no finite upper bound.

| Depth | $p$ | $t$ | Carry bits | $(r,M,L)$ |
| ---: | --- | --- | --- | --- |
| 0 | $(b+2)/4$ | $b/2$ | `10011110` | $(2,4,2)$ |
| 1 | $(9b-10)/16$ | $(5b-2)/8$ | `00111100` | $(10,16,10)$ |
| 2 | $(17b-58)/64$ | $(21b-66)/32$ | `01101100` | $(26,64,26)$ |
| 3 | $(249b+118)/256$ | $(61b+14)/128$ | `11001000` | $(90,256,90)$ |
| 4 | $(33b-1690)/1024$ | $(5b-194)/512$ | `11000000` | $(858,1024,858)$ |
| 5 | $(3977b-2346)/4096$ | $(13b-914)/2048$ | `11000001` | $(2906,4096,2906)$ |
| 6 | $(8497b-1594)/16384$ | $(8021b+5406)/8192$ | `10010110` | $(2906,16384,2906)$ |
| 7 | $(7961b-65994)/65536$ | $(9181b-6834)/32768$ | `00111001` | $(2906,65536,2906)$ |

At depth seven,

```math
E(b)=\frac{-49b+142394}{65536}
      =\frac{49(2906-b)}{65536}.
```

Hence this path accepts precisely $b=2906$. The reconstructed word is

```text
[726,1634,771,2827,93,2821,1507,352,1507,2821,92,2827,771,1634,727]
```

The independent checker reconstructs all affine expressions using
`Fraction`, checks every exact base domain, and verifies the original
four integer half-steps at the resulting base.

For comparison, the base-1010 path ends at

```math
p=\frac{50049b-21234}{65536},\qquad
t=\frac{22757b-145274}{32768},
```

and its center equation is

```math
E(b)=\frac{935b-944350}{65536}
      =\frac{935(b-1010)}{65536}.
```

Equal width and equal dyadic denominator therefore do not identify the
two arithmetic mechanisms. The fixed-path rigidity theorem already
prevents varying $b$ while keeping either entire carry word unchanged.

### Every potentially accepting prefix of the 2906 path

Only depths one, three, four, five, and seven have equal $c$ and $d$
pairs. Their odd-center equations are:

| Depth | Width | $E(b)$ | Accepted base |
| ---: | ---: | --- | ---: |
| 1 | 3 | $(26-b)/16$ | 26 |
| 3 | 7 | $(239b+506)/256$ | none |
| 4 | 9 | $(7b+138)/1024$ | none |
| 5 | 11 | $(-7969b-4966)/4096$ | none |
| 7 | 15 | $49(2906-b)/65536$ | 2906 |

At depth one the word is
$`[(b-2)/4,(9b-10)/16,(b+2)/4]`$, which becomes $`[6,14,7]`$ in base 26.
This is an exact shared symbolic prefix, not a numerical resemblance.
The table concerns odd termination of this one path; it is not an
enumeration of all paths of those widths.

## 3. Both direct cross-splices fail for every base

Exchange suffixes at the common carry vertex `01101100`, keeping each
prefix's own affine digits. The fixed carry equations determine what
would happen next, so this proposal can be tested without guessing
digits or scanning bases.

For the 1010-prefix/2906-suffix splice, the next carry state is
`11001000`; the following edge to `11000000` forces

```math
z_L=\frac{-1251b+17302}{16384}.
```

The retained prefix already requires $b\equiv1010\pmod{1024}$ and
$b\ge1010$. Nonnegativity of $z_L$ would instead require $b\le13$.
The splice is impossible before reaching a center.

For the 2906-prefix/1010-suffix splice, the next carry state is
`10011100`; the following edge to `00111101` forces

```math
z_L=\frac{1029b-130}{1024}.
```

The upper digit bound $z_L\le b-1$ becomes
$5b\le-894$, impossible for every $b\ge2$. Thus neither direction of
the most direct cross-base path recombination works.

## 4. An all-repetition obstruction for a precisely defined catalogue

Define the carry catalogue $\Gamma$ as the union of the directed carry
edges in exactly these saved sources:

1. All 65 retained accepting symbolic paths in the width-eleven
   all-base classification.
2. The minimum base-1010 path above.
3. The minimum base-2906 path above.

This is a fixed finite graph with 57 vertices and 78 edges. Adding the
1010 path contributes six previously absent edges, and adding the 2906
path contributes five. The catalogue is not enlarged with later
discoveries or unrelated long paths.

Its seven cyclic strongly connected components are each a simple cycle:

```text
00001011
00001100
00001101 -> 00011110 -> 00111001 -> 00100110 -> 00001101
00011100 -> 00111101 -> 00101110 -> 00011100
01100011 -> 11010010 -> 11100000 -> 10010001 -> 01100011
01100110
01101100 -> 10011100 -> 01101100
```

The checker independently computes transitive closure, identifies every
cyclic component, and verifies that its internal edges are precisely the
displayed cycle edges. Consequently any nonempty closed walk based at a
vertex of the original 2906 path must be a positive power of one of just
two cycles: the two-cycle at depth two, or the four-cycle at depth seven.
There is no other returning route through an external component, since
that would place the route's vertices in the same strongly connected
component.

**Theorem.** Start with the displayed base-2906 carry word. At any of
its vertices insert any number of nonempty closed walks in $\Gamma$,
leaving the original word as the fixed continuation. No resulting word
with at least one insertion is a legal accepting path at any integer
base $b\ge2$.

**Proof.** Consider the first inserted nonempty closed walk. Earlier
digits follow the unmodified symbolic prefix. At depth two, its first
cycle must traverse
`01101100 -> 10011100 -> 01101100`. The return edge forces

```math
z_L=\frac{1029b-642}{1024}.
```

The bound $z_L\le b-1$ gives $5b\le-382$, impossible for positive
bases. Thus not even one such traversal is legal.

At depth seven, the first cycle must start
`00111001 -> 00100110 -> 00001101`. Its second edge already forces

```math
p'=\frac{-30807b+265110}{1048576}.
```

Nonnegativity requires $b\le8$. The original depth-seven prefix has
$b\equiv2906\pmod{65536}$ and hence $b\ge2906$; in fact the
additional integrality conditions would strengthen the lower bound to
133978. Again the first traversal is impossible. Every nonempty
insertion has one of these first failures, so arbitrary repetitions and
multiple insertion sites are excluded. $\square$

This theorem excludes one natural route to a new base family. It does
not exclude all ways of lengthening a core. Universal within-base
constructions can change the backbone, initial conditions, or available
carry edges, and lie outside the stated insertion experiment.

### Why the 1010 two-cycle cannot serve as a free width parameter

The base-1010 witness itself contains one traversal of
`10011100 -> 01101100 -> 10011100`. Keep its initial three edges and
its final two-edge suffix fixed, and repeat that two-cycle $n$ times.
Exactly $n=1$ is possible:

* At $n=0$, the last suffix edge forces
  $z_L=(4245b-7642)/4096$. Its upper digit bound requires $b\le23$,
  while the prefix requires $b\equiv242\pmod{256}$, $b\ge242$.
* At $n=1$, the original path accepts exactly base 1010.
* On the second traversal, before the suffix is reached, the low digit
  is $(66433b-13042)/65536$. Its upper digit bound becomes
  $897b\le-52494$. Thus every $n\ge2$ is impossible.

The failure is arithmetic compatibility of digit coordinates, which is
lost when one inspects only the carry-bit graph.

## 5. A controlled carry-edit experiment at width fifteen

The experiment fixes initial carry state `10011110` and seven inward
edges. At each of the seven subsequent positions, any of the 256 carry
states is allowed, but at most five positions may differ from the 2906
word. A changed position means a changed eight-bit state, not one changed
individual bit. Digits and base domains are solved exactly; the integer
base is unrestricted. Every edge uses the previously independently
validated symbolic transition engine.

The complete frontier counts are:

| Inward depth | Feasible path prefixes |
| ---: | ---: |
| 1 | 16 |
| 2 | 71 |
| 3 | 276 |
| 4 | 1066 |
| 5 | 4177 |
| 6 | 4421 |
| 7 | 4925 |

There are exactly two accepted paths in this ball: the original 2906
path at distance zero and one base-26 path at distance five. Thus no
other accepting path occurs within four changed positions under these
fixed initial-state and width restrictions. This is a bounded
combinatorial classification, not an all-width isolation theorem.

The second word is

```text
[6,14,7,0,0,0,19,11,18,25,25,25,6,14,7]
```

With $`W=[6,14,7]`$, $M=25$, and digitwise complement $\overline W$,
it is exactly $W0^3\overline W M^3W$, a known run construction.
Its carry path shares the first two edges of the 2906 path and then
changes all five remaining positions. The nearest accepted alternative
found by this controlled experiment therefore returns to a known
base-26 construction, rather than explaining 2906 by a minor carry
change of the base-1010 witness. The different initial state of the
1010 path puts it outside this edit ball entirely.

## 6. Verification and proof boundaries

The new independent checker imports neither the symbolic `Affine` and
`Domain` classes nor the path follower. It uses rational pairs of
`Fraction` values, reconstructs all original digit equations, intersects
integrality and range constraints independently, and checks each saved
successful or failed symbolic trace. It also reconstructs the catalogue
from the source artifacts and verifies its cyclic components by
transitive closure. Accepted words are checked with independent integer
fixed-width reversal.

The all-repetition theorem relies on the complete finite catalogue,
the two exact empty-prefix-domain proofs, and the first-insertion
argument. It does not extrapolate a repetition search. The edit-ball
frontier is produced by the already validated symbolic engine; the new
checker independently replays its accepted paths and edit distances but
does not independently re-enumerate that entire frontier. This more
limited audit scope is recorded explicitly in the validation artifact.

Run from the repository root:

```sh
python3 scripts/certify_base2906_carry_structure.py
python3 scripts/validate_base2906_carry_structure.py
```

The new artifacts are `results/base2906_carry_structure.json` and
`results/base2906_carry_structure_validation.json`. Source hashes bind
the fixed catalogue and reviewed implementation. Previously saved core
searches, proof documents, and experiment indexes remain untouched.
