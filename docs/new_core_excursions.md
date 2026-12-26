# Carry excursions on the new width-seventeen backbones

**English** · [简体中文](new_core_excursions.zh-CN.md) · [Topic index](topics.md)

## 1. An all-index result and a two-parameter reduction

The three saved positive paths in the newly classified bases 52866 and
4073906 induce a carry graph with 23 vertices, 24 edges, and exactly two
simple directed cycles. Both cycles are self-loops, at `00001100` and
`11110000`. They yield three eligible single-cycle insertion templates,
all on the width-sixteen base-52866 path. **None of these templates
accepts after any positive number of inserted traversals, in any integer
base.** Zero inserted traversals accept in base 52866.

This is an all-index conclusion on new backbones, outside the old
[width-fifteen catalogue](complete-carry-pumping-catalogue.md). The two
width-seventeen paths, one in each new base, are acyclic within their
induced graph and have no template in this language. The result concerns
this graph, not the union with all historical paths or the full legal
carry graph. It does not exclude other cycles through these vertices.

There is also an exact reduction for simultaneous insertions at both
loop vertices. Its center coefficients satisfy a cubic recurrence in
one insertion count and a quadratic recurrence in the other. This
identity holds for all nonnegative pairs. It excludes every pair whose
early insertion count is one modulo three, regardless of the terminal
insertion count. The absence of other integer centers in the saved
nine-by-nine control square is only a finite observation; a complete
joint all-index exclusion remains open.

Every file in this package is new. Earlier source-bound artifacts are
unchanged. No larger core-width search or longer ordinary reverse-and-add
trajectory was run.

## 2. Backbones and eligible insertion positions

The source is the complete
[width-seventeen classification](terminal-core-centers.md). Its relevant
zero-based report rows are:

```text
Row 241, base 52866, width 17, odd center:
11100110,11001000,11000000,11010000,11110001,
11100011,10000110,00001101,00001111.

Row 268, base 52866, width 16, even center:
10001110,00001100,00001100,00011101,00111111,
01101110,11011000,11110000,11110000.

Row 276, base 4073906, width 17, odd center:
10001110,00011101,01111110,11111001,11100010,
10010000,01100001,11000110,11001101.
```

Deleting the two self-loops makes their union graph a directed acyclic
graph. This gives an independent certificate that there are no other
simple cycles in this graph. The first loop can be inserted at depth
one or two on row 268. These two templates are identical as carry words:
the original path already traverses that self-loop once, so adding n
copies on either side gives the same `n+1` consecutive copies.

The second loop can be inserted at depth seven. The final edge at depth
eight must remain inside the fixed suffix: an even-center test depends
on both endpoints of its last edge. Treating it as an immediate
odd-center test would change the construction.

The prefix states are recalculated from the universal starting domain
`b >= 2, b = 2 mod 4`. They are not restricted to the source witness's
singleton accepted base. The exclusion below needs only the center
equation, so it excludes even possible integer centers before the other
digit bounds are imposed.

## 3. Shared linear dynamics and exact numerator recurrences

Let x be the column `(p,t)`. Every fixed-carry edge has the same linear
part

```math
M=\begin{pmatrix}-3/4&-1/2\\1/2&-1\end{pmatrix},
\qquad M^2+\tfrac74M+I=0.
```

It preserves the positive quadratic form

```math
Q(u,v)=4u^2-2uv+4v^2.
```

Write A for the early self-loop and B for the terminal self-loop. Their
affine maps and fixed points are

```math
\begin{aligned}
A(x)&=Mx+((b-1)/2,b-1)^T,&
f_A&=(2(b-1)/15,8(b-1)/15)^T,\\
B(x)&=Mx+(3(b-1)/2,0)^T,&
f_B&=(4(b-1)/5,(b-1)/5)^T.
\end{aligned}
```

The early prefix at depth one is
`p=(b-2)/16, t=(5b-2)/8`. Its unchanged suffix has even-center functional

```math
L_A(p,t,b)=\frac{30233p+4678t-4814b+41294}{16384}.
```

After n extra A traversals, the center residual is

```math
R_A(n,b)=\frac{C_nb+D_n}{262144\,4^n}.
```

Both numerator sequences obey

```math
X_{n+3}=-3X_{n+2}+12X_{n+1}+64X_n,
```

with initial pairs

```text
(C_0,D_0) = (-11,581526)
(C_1,D_1) = (85629,1855366)
(C_2,D_2) = (1044293,11085302).
```

This recurrence is not fitted to terms. If H is four times the affine
coordinate matrix on `(p,t,b,1)`, direct multiplication gives
`H^3+3H^2-12H-64I=0`. The extra eigenvalue four comes from the fixed
affine term. Multiplying the center functional by this matrix identity
proves the recurrence at every index.

At terminal depth seven the prefix is

```math
p=\frac{50769b-123682}{65536},\qquad
t=\frac{9461b-27242}{32768}.
```

The final B edge has center residual

```math
L_B(p,t,b)=-\tfrac74p-\tfrac12t+\tfrac32(b-1).
```

It vanishes at `f_B`. After n extra B traversals, the residual is again
`(C_n b+D_n)/(262144*4^n)`, but now

```math
X_{n+2}=-7X_{n+1}-16X_n,
\qquad (C_0,D_0)=(-11,581526),\quad
(C_1,D_1)=(99709,-2121594).
```

The lower order follows because the functional annihilates the fixed
affine part. The validator checks this as a row-operator identity, not
just by observing initial terms.

In both sequences, the initial values and recurrence give
`C_n = 5 mod 8` for every n. Thus C_n is odd and nonzero. An integer
center base requires `C_n | D_n`.

## 4. Early-loop conic and finite target reduction

Centering the early prefix at `f_A` gives the coefficient matrix

```math
F=\begin{pmatrix}-17/240&1/120\\11/120&17/60\end{pmatrix},
\qquad
F^{-1}=\begin{pmatrix}-68/5&2/5\\22/5&17/5\end{pmatrix}.
```

The columns multiply b and one. The suffix functional at the fixed
point is `(107b+2173)/1024`. Its row on `(p,t)` has dual norm one for
the inverse of Q. With `E=4^n`, put

```math
U=C_n-27392E,\qquad V=D_n-556288E.
```

The row `(U,V)F^{-1}` is `262144 E` times the evolving centered suffix
row `ell_A M^n`, where ell_A is the row on `(p,t)` in L_A. The dual
quadratic form therefore gives

```math
4r_1^2+2r_1r_2+4r_2^2=15\,(262144)^2 E^2,
\quad (r_1,r_2)=(U,V)F^{-1}.
```

Expanding, clearing denominators, and dividing the common integer
factor yields the exact all-index conic

```math
38C^2-29CD+8D^2+14050560CE-8106240DE
 +2008578457600E^2=0. \qquad\text{(1)}
```

The constant is `2^16*5^2*11*13*8573`. If `C | D`, equation (1) and
oddness imply `C | 5^2*11*13*8573`.

Two further exact restrictions remove factors:

* If 25 divides C, it also divides D. The quadratic terms in (1)
  then have 5-adic valuation at least four; both mixed coefficients
  are divisible by five, so their terms have valuation at least
  three. The constant term has valuation exactly two, as E is a power
  of four. Their sum cannot vanish. Thus `v_5(C) <= 1`.
* Modulo the prime 8573, let `a_n=C_n/4^n`. Its three-coordinate
  recurrence is `a_(n+3)=a_n+3*a_(n+1)/4-3*a_(n+2)/4`.
  Starting from `(-11,85629/4,1044293/16)`, the complete orbit closes
  after 2,143 distinct states. None has first coordinate zero.
  The saved certificate contains every state and the closing equality.
  Determinism proves `8573` never divides C_n at any index.

Thus C is a signed divisor of 715. Combining this with `C=5 mod8`
leaves exactly

```math
C_n\in\{-715,-11,5,13\}. \qquad\text{(2)}
```

The complete eight-state orbit of `(C_n,C_(n+1),C_(n+2))` modulo 17
contains none of the targets -715, 5, or 13. Only -11 remains.

## 5. A 3-adic proof that the early target never returns

Let

```math
T=\begin{pmatrix}0&1&0\\0&0&1\\64&12&-3\end{pmatrix},
\quad v=(-11,85629,1044293)^T,\quad \ell=(1,0,0).
```

Modulo three the initial vector is `(1,0,2)` and T rotates its
coordinates. Thus `C_n=-11` requires `n=0 mod3`. Exact multiplication
gives

```math
T^3=I+3B,\quad
B=\begin{pmatrix}21&4&-1\\-64&9&7\\448&20&-12\end{pmatrix},
\quad \ell Bv=-702008=1\pmod3.
```

For any odd prime p, integer matrix B, row ell, and vector v with
`ell*B*v` nonzero modulo p, the binomial theorem gives

```math
v_p\bigl(\ell((I+pB)^k-I)v\bigr)=1+v_p(k),\qquad k>0. \qquad\text{(3)}
```

The first term is `pk*ell*B*v`. For each j at least two, the identity
`j*binom(k,j)=k*binom(k-1,j-1)` bounds the jth term's valuation below
by `v_p(k)+j-v_p(j) >= v_p(k)+2`. Higher terms therefore cannot
cancel the first term's lowest nonzero power. This proves (3) for
all positive k, including k=1 with an empty higher sum.

Applying it here proves the stronger identity

```math
\boxed{v_3(C_n+11)=v_3(n)\quad(n>0).}
```

The other residue classes have valuation zero by the three-state orbit.
Consequently C_n equals -11 only at n=0. Combining with (2) excludes
every positive early-loop insertion in every integer base.

## 6. Terminal-loop Wronskian, norm, and lifting proof

For the terminal quadratic recurrence, direct initial computation and
one recurrence substitution give, for every n,

```math
\begin{aligned}
C_nD_{n+1}-C_{n+1}D_n
 &=-2^{20}\cdot3\cdot5^2\cdot11\cdot67\cdot16^n,\\
C_{n+1}^2+7C_nC_{n+1}+16C_n^2
 &=2^{21}\cdot3\cdot1579\cdot16^n.
\end{aligned} \qquad\text{(4)}
```

If `C_n | D_n`, the odd number C_n divides `3*5^2*11*67` by the
first identity. Modulo three, the pair `(C_n,C_(n+1))` is constantly
`(1,1)`, removing the factor three. If 67 divided C_n, the second
identity would make a square congruent to `32*16^n mod67`. This is
impossible: `32^33=66 mod67`, while `16^n` is a nonzero square.
Thus C_n divides 275. Its residue five modulo eight leaves

```math
C_n\in\{-275,-11,5\}.
```

The constant residue one modulo three excludes 5. The complete
eight-state orbit modulo 17 excludes -275 and permits -11 only at
indices `n=0 mod8`.

For `T=((0,1),(-16,-7))`, exact multiplication gives

```math
T^8=I+17B,\qquad
B=\begin{pmatrix}3071&1561\\-24976&-7856\end{pmatrix}.
```

For `v=(-11,99709)^T` and `ell=(1,0)`, the derivative `ell*B*v`
is three modulo 17. Equation (3) proves

```math
v_{17}(C_{8k}+11)=1+v_{17}(k)\quad(k>0).
```

The target -11 cannot recur at positive indices. Both terminal and
early cases therefore have the unique integer-center index n=0, where
`b=581526/11=52866`. The original integer core is separately replayed
to show that this necessary center condition is actually accepted.

## 7. Two-anchor identity: useful structure, unresolved acceptance

Let n extra A loops be inserted at depth two and m extra B loops at
depth seven, retaining the original A traversal and final B edge.
The bridge from A to B has five edges and affine map
`F_bridge(x)=M^5*x+d`. Relative to the two fixed points, write

```math
u=x_0-f_A=
\binom{7b/960-71/480}{-61b/480-67/240},
\quad
g=F_{bridge}(f_A)-f_B=
\binom{-83b/768-853/768}{65b/384-137/384}.
```

The terminal functional vanishes at f_B. Consequently the full residual
has the exact identity

```math
\boxed{R(n,m)=\ell M^{n+m+5}u+\ell M^m g,\qquad
\ell=(-7/4,-1/2).} \qquad\text{(5)}
```

This is proved by substituting `A^n(x_0)=f_A+M^n*u` into the bridge,
then applying `B^m(x)=f_B+M^m(x-f_B)`. It is an all-index algebraic
identity; no assumption of digit feasibility enters it.

Writing `R=(C_(n,m)*b+D_(n,m))/(262144*4^(n+m))`, either coefficient
has cubic recurrence `[-3,12,64]` in n and quadratic recurrence
`[-7,-16]` in m. This follows from the two operator identities in
Section 3; the two powers in (5) explain why their orders differ.
The six initial pairs determining the whole array are:

| n | m=0 | m=1 |
| ---: | --- | --- |
| 0 | (-11,581526) | (99709,-2121594) |
| 1 | (85629,1855366) | (1100613,-4822538) |
| 2 | (1044293,11085302) | (-1880755,-37405210) |

This reduction exposes the difficulty left by single-loop proofs:
changing n changes the initial values of the entire terminal recurrence.
The fixed Wronskian constant in (4) can no longer be reused without a
new argument. The shared linear part alone does not make the affine
loops interchangeable across their bridge.

It nevertheless gives a new all-index joint obstruction. Modulo three,
the cubic recurrence becomes `X_(n+3,m)=X_(n,m)`. For each of its
three initial n rows, the first two m coefficients agree modulo three.
The quadratic recurrence preserves a constant row, since
`-7-16=1 mod3`. Induction in m, followed by periodicity in n, gives

| n modulo 3 | C modulo 3 | D modulo 3 | Necessary b modulo 3 |
| ---: | ---: | ---: | --- |
| 0 | 1 | 0 | 0 |
| 1 | 0 | 1 | Impossible |
| 2 | 2 | 2 | 2 |

These statements hold for every nonnegative m. In particular, the entire
infinite strip `n=1 mod3` has no integer center in any base. The other
two rows are necessary conditions, not assertions that their permitted
base residues actually accept.

All 81 pairs with `0 <= n,m <= 8` were checked exactly. The only integer
center there is `(n,m,b)=(0,0,52866)`. This finite rectangle is a
transcription and reconnaissance control, not an exclusion of larger
joint insertions. The two coordinate-axis exclusions proved above do
hold for all indices, as does the residue-strip exclusion just proved.

## 8. Budgets, independent validation, and next use

Declared reconnaissance limits were 10,000 induced simple cycles,
20,000 templates, and sixty seconds per experiment. The actual graph
has two cycles and three templates. Modular discovery considered odd
moduli from three through 97 and the conic factor 8573, with at most
10,000 transitions per orbit. Every proof orbit closes before that cap.
The producer retains the decisive complete orbits; the discovery scan
is not needed to establish their validity.

The two one-variable recurrences are checked through index 128 as
finite transcription controls. The recurrence and valuation conclusions
come from the exact matrix identities and proofs above, not from that
index bound. No repetition cap is promoted to a theorem.

```bash
python3 scripts/new_core_excursions.py
python3 scripts/new_core_excursions_validate.py
```

The validator imports neither the producer nor its symbolic coordinate
or conic helpers. It reconstructs the carry maps with independent
Fraction equations, the prefix domains with the earlier independent
domain checker, the conic with rational matrix arithmetic, the graph's
acyclic remainder, every modular orbit and lifting identity, and the
two-anchor coefficient array. It checks all source bindings.

The new base-4073906 ordinary Lychrel family uses a self-similar outer
shell with its fixed width-seventeen core. Its existence does not
require a pumpable carry cycle on that core's observed backbone.
These results distinguish that successful outer construction from
this unsuccessful route to further bases; no claim about other outer
architectures or decimal Lychrel existence follows.
