# Symbolic carry elimination, complete width-15 classification, and base 27026

**English** · [简体中文](parametric-core-layers.zh-CN.md) · [Topic index](topics.md)

The exact four-half-step returning-core equation is now classified for
**every integer base and every core width at most 15**. Its complete base
list, with the minimum core width in parentheses, is

```text
2 (2), 26 (3), 50 (7), 98 (14), 146 (5), 482 (8),
1010 (15), 1106 (12), 1286 (7), 2906 (15),
27026 (13), 34706 (11), 51326 (15).
```

Two core bases are new to this repository: **27026** and **51326**.
Base 27026 has a compatible outer shell, giving an explicit ordinary
Lychrel family whose first seed has **9008 base digits**. Base 51326
fails this particular outer-shell criterion, despite its valid core.
No literature novelty, globally shortest seed, or decimal Lychrel proof
is claimed. This is a bounded-core-width classification, not a complete
base survey allowing arbitrarily wide cores.

## 1. Why a different exact search is useful

The [previous all-base enumeration](parametric-core-base-classification.md)
classified widths through eleven. Its transition function tries all 256
assignments of eight new carry bits. The newer
[four-successor recurrence](core-return-recurrence.md) eliminates most
choices for a fixed numerical base. Here that elimination is applied
symbolically, retaining exact affine digits and exact base domains.

The new search uses no SMT solver and no numerical base cutoff. The
prior universal theorem excludes odd bases and bases divisible by four.
For the remaining bases, each state has the form

```math
(p,t,c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R),
```

where p,t are rational affine functions of b and the other entries are
bits. A domain is exactly one interval intersected with one arithmetic
progression, initially `b=2 (mod 4), b>=2`. The frozen domain arithmetic
handles integrality, digit bounds, and equalities without sampling.

The new implementation does not claim four symbolic successors per
state: different bases can require different carries. For example, the
four initial symbolic states have 46 outgoing symbolic edges in total.
The fixed-base four-successor theorem is not incorrectly applied before
the base has been selected.

## 2. Layerwise elimination with exact domains

All equations use the conventions of the original carry graph. For each
pair of new h carries, set

```math
S_y=p-h_L+bh'_L,\qquad \bar x=S_y+h'_R-bh_R. \qquad\text{(1)}
```

Intersect the domain with the digit bounds on the new high digit
$\bar x$. There are four h choices before those bounds.

### 2.1. The paired-digit exception

Suppose the two y digits satisfy

```math
y_L-y_R=e_L-e'_R-b(e'_L-e_R).
```

If $`e'_L\ne e_R`$, the digit difference can remain in
$`[-(b-1),b-1]`$ only when the small carry difference cancels one unit
of the base term. This forces the digits to be 0 and b-1, so their sum
is b-1; it also requires $`e_L\ne e_R`$. Consequently the complete
choices for the new low e carry are

```math
e'_L=e_R,
\quad\text{or}\quad
e'_L=1-e_R\ \text{on the exact subdomain }S_y=b-1
\text{ when }e_L\ne e_R. \qquad\text{(2)}
```

The ordinary choice is retained even on the exceptional subdomain.
The two choices differ in the carry assignment and are not merged.
No base interval is discarded by a heuristic about generic values.

For each of the two possible $e'_R$, solve the sum equation:

```math
f_L=\frac{S_y-e_L-e'_R+b(e'_L+e_R)}2-t. \qquad\text{(3)}
```

Impose exact integrality and digit bounds on f_L, then reconstruct

```math
y_L=f_L+t+e_L-be'_L,\qquad
y_R=f_L+t+e'_R-be_R
```

and impose both digit bounds. This step fixes the allowed parity through
an arithmetic progression rather than choosing a representative base.

### 2.2. The lower pair and both center parities

For each of the two new low d carries, put

```math
S_z=f_L-d_L+bd'_L.
```

Try both new high d carries and require

```math
f_R=S_z+d'_R-bd_R
```

to be a digit. The same paired-digit argument gives

```math
c'_L=c_R,
\quad\text{or}\quad
c'_L=1-c_R\ \text{on }S_z=b-1\text{ when }c_L\ne c_R. \qquad\text{(4)}
```

For each new high c carry, solve

```math
x=\frac{S_z-c_L-c'_R+b(c'_L+c_R)}2-\bar x. \qquad\text{(5)}
```

Impose integrality and digit bounds, reconstruct z_L,z_R, and check
their digit bounds. The target is exactly
`(x,f_R,c'_L,c'_R,d'_L,d'_R,e'_L,e'_R,h'_L,h'_R)`.
The original even-center carry equalities and `x=high` are unchanged.
The original odd-center predicate is also unchanged.

Every valid original edge obeys (1)--(5) and therefore appears. Conversely,
substituting the reconstructed digits into the original eight columns
recovers all equations; every digit and carry is checked. This proves
exactness at every base in each domain. The new code merely rejects
impossible carry prefixes sooner. It does not relax any center or
intermediate-width condition.

## 3. Complete breadth layers and independent reconstruction

At depth d, odd acceptance has core width 2d+1 and even acceptance
has width 2d+2. Keep one parent path for every identical symbolic state
and exact domain at a given depth. All future constraints depend only
on that pair, so this merging preserves existence over every base.
It does not claim to enumerate the complete digit-word language.

| Folded depth | Odd width | Symbolic states | Edges generated |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 4 | 46 |
| 1 | 3 | 46 | 252 |
| 2 | 5 | 252 | 1061 |
| 3 | 7 | 1061 | 4225 |
| 4 | 9 | 4225 | 16712 |
| 5 | 11 | 16712 | 66165 |
| 6 | 13 | 66165 | 263356 |
| 7 | 15 | 263356 | Not required |

The final layer needs only odd-center checks. Thus 351,821 symbolic
states and 351,817 edges suffice for the requested width bound. The
one-million-state cap was not reached. The complete run took about
32.32 seconds in this environment; this is a recorded run, not a hardware
benchmark or a promised runtime.

There are 180 retained accepting paths. Every accepted domain is a
singleton, consistent with the prior dyadic base-rigidity theorem.
The exact frontier sets have canonical hashes, and all accepted affine
digits, carry paths, integer words, and four-half-step values are saved
in [the classification artifact](../results/parametric_core_layers_width15.json).

The [independent validator](../scripts/validate_parametric_core_layers.py)
imports neither the new elimination nor its search traversal. It rebuilds
every entire frontier with the original 256-carry symbolic generator,
checks every frontier hash, layer count, acceptance count, and minimum
width, then replays all positive paths using separately implemented
integer carry equations. This supplies an exhaustive independent
algorithmic check, not merely agreement at a finite sample of bases.

The old domain operations remain part of both symbolic implementations.
Their earlier independent Fraction-based domain audit and the explicit
interval/progression proof remain dependencies. The new literal paths
also receive unrestricted integer return checks. The work is explicit
mathematics and exact computation, not a formal proof-assistant result.

## 4. The two new positive core witnesses

The minimum-width core in base 27026 is, most significant first,

```text
W = [6756,1690,3799,25443,19240,1694,25089,
     1694,19239,25443,3799,1689,6757].
```

Its initial carry state is Q0. Its complete carry sequence is

```text
10001110 -> 00001100 -> 01001001 -> 11010010
         -> 10110001 -> 00110111 -> 00111111.
```

At the final odd center, the affine equation reduces exactly to

```math
\frac{27026-b}{16384}=0. \qquad\text{(6)}
```

The integer base lies in every preceding exact digit domain. The three
intermediate core words are

```text
Z = [6756,8445,5490,2217,17656,20934,26783,
     26783,20935,17657,2216,5489,8446,6756]
F = [13512,16891,10979,4434,8288,14844,26541,
     26541,14844,8287,4433,10979,16891,13513]
Y = [13513,3378,844,15412,12721,23133,14360,26057,
     14359,23132,12721,15413,845,3378,13512].
```

The final half-step is `27025 W 0`. The lengths are 13,14,14,15,15.
Every digit and intermediate bound is checked directly.

The base-51326 core is

```text
[12832,28870,26465,14634,37743,21967,39297,50407,
 39297,21966,37743,14635,26465,28869,12832].
```

It starts at Q1 with carry sequence

```text
10011110 -> 01101001 -> 10010011 -> 01100011
         -> 11000010 -> 11000001 -> 11010011 -> 11110011.
```

Its final odd equation is `(51326-b)/65536=0`. The complete saved
classification proves minimum width 15 in that base. This core alone
is not an ordinary nonpalindromic family.

## 5. Exact outer arithmetic and the ordinary base-27026 family

The [outer arithmetic theorem](outer-base-arithmetic.md) applies with
modulus `2b+7`. Direct modular enumeration gives

| Base | Modulus | Order of -2 | Exponent of 3 | Exponent of -1 | Outcome |
| ---: | ---: | ---: | ---: | --- | --- |
| 27026 | 54059 | 27029 | 22532 | absent | minimum outer prefix 4497 |
| 51326 | 102659 | 5100 | absent | absent | no shell of this form |

The obstruction for 51326 is all-width for this outer architecture.
It says nothing about a different shell or a different Lychrel mechanism.

For base 27026 let a=4497, M=27025. The whole outer word U is specified
by a finite recurrence, not an unspecified large integer. Start

```math
(d_0,e_0,c_0)=(6756,0,0),
```

and iterate for j=0,...,4493:

```math
(d_{j+1},e_{j+1},c_{j+1})=
(13513(1+c_j)-e_j-\lceil d_j/2\rceil,\ c_j,\ 1-d_j\bmod2).
```

Then

```math
U=[1,d_{4494},\ldots,d_0,13512]. \qquad\text{(7)}
```

Its 4495 scalar encodings `2d_j+4e_j-c_j` are distinct, starting at
13512 and first reaching 54050 at the final state. The complete path
and the full U digits are saved in
[the family artifact](../results/parametric_discovered_shell_family.json).

Set `u=value(U)`, `C=b^(a-1)`, `D=b^a`, and define

```math
p=D+C-1-u,\qquad
v=R_{a-1}((p-u-1)/b),\qquad t=v+R_a(u). \qquad\text{(8)}
```

The quotient is an integer in [0,C). The fixed-width words V,P,Q for
v,p,t have lengths a-1,a,a. Exact arithmetic verifies

```math
p=u+1+bR(V),\quad t=v+R(U),\quad
p+R(Q)+1=b(u+1),\quad R(P)+R(U)=D. \qquad\text{(9)}
```

The reversals here use those specified widths. The endpoint pairs are
`(U[0],V[-1])=(1,27023)` and `(P[0],Q[-1])=(27025,27024)`.

For every integer k>=1 define

```math
\begin{aligned}
A_k&=UM^kW0^kV,& H_k&=P0^{k-1}ZM^{k-1}Q,\\
C_k&=UM^kF0^kV,& J_k&=P0^{k-1}YM^{k-1}Q.
\end{aligned} \qquad\text{(10)}
```

For q=b^k, literal concatenation is polynomial arithmetic: appending
a fixed word X of width r and value x changes a value polynomial P to
`P*b^r+x`. A repeated digit d of length k+o has scale `b^o*q` and
value `d*(b^o*q-1)/(b-1)`. Reversing the block sequence and each fixed
block gives the exact reversal polynomial. Applying these identities
with o=0,-1 to (10), the four core equations and (9) give

```math
A_k\longrightarrow H_k\longrightarrow C_k\longrightarrow J_k
\longrightarrow A_{k+1}. \qquad\text{(11)}
```

The independent literal validator constructs all eight value/reversal
polynomials by concatenation, rather than taking the constructor's
coefficient formulas as assumptions. It checks their exact sums, with
the last target obtained by replacing q with bq. This is coefficient
identity verification, not interpolation from finite k samples.
The general coefficient expansions are also displayed in
[the preceding shell proof](base2906-smt-family.md#4-the-all-parameter-word-proof).

All variable runs in (10) are nonnegative for k>=1, and the fixed outer
words are canonical. Their unequal endpoint pairs persist throughout
all four phases. Therefore (11) proves that every A_k is Lychrel in
base 27026. The seed width is `9006+2k`, starting at 9008. Its full
array and 39918-digit decimal encoding are saved. Decimal encoding
names the integer; reversal in this theorem uses base 27026.

The separate polynomial engine certifies the same cycle at its more
conservative sufficient threshold k>=4511. This does not replace the
literal proof's domain k>=1. Minimum core width thirteen follows from
the complete classification, but global seed minimality is not claimed.

## 6. Reproduction and remaining questions

```bash
python3 scripts/search_parametric_core_layers.py --maximum-width 15
python3 scripts/validate_parametric_core_layers.py
python3 scripts/certify_parametric_shell_family.py
python3 scripts/validate_parametric_shell_family.py
```

The family validator reconstructs the scalar path and both modular
orbits, checks four outer identities and four core half-steps, verifies
all eight literal polynomials and four return identities, and compares
16 full ordinary digit-column transitions at k=1,2,7,25. Those finite
full-word checks are controls for the implementation; the exact domain,
coefficient identities, and endpoint argument prove all k.

This search resolves a finite-width slice across unbounded bases. It
does not explain why the accepted bases take these values, assert an
infinite sequence of accepting bases, or exclude larger-width cores in
any omitted base. The new carry paths provide concrete inputs for the
next arithmetic investigation. Existing all-width base surveys and
previous proof artifacts are preserved unchanged.
