# Exact resolution of the remaining base-two and base-1106 carry loops

**English** · [简体中文](carry-pumping-remainder.zh-CN.md) · [Topic index](topics.md)

All twelve base-two/base-1106 templates left unresolved by the frozen
[width-fifteen pumping report](width15-carry-pumping.md) have an integer
center base only at **zero inserted loops**. This note derives the
two recurrence equations shared by their seven distinct state/suffix
forms, reduces each to a finite target set, and excludes every positive
index by complete modular periods and matrix lifting.

No frozen file is modified. The earlier report's bounded status is
historical evidence; this separate package supplies the all-index proof.

## 1. Seven saved forms give only two center equations

Use the certificate IDs in `width15_carry_pumping.json`. IDs 6, 10,
and 11 each occur in two retained templates, for six base-1106
templates. IDs 7 and 8 each occur once, and IDs 12 and 13 each occur
twice, for six base-two templates.

For every row below, let $n$ count **additional** complete self-loops
at its saved insertion state. The retained suffix has center residual

```math
\frac{m(C_n b+D_n)}{d\,4^n}.
```

| Saved form IDs | Group | Multiplier $m$ | Denominator $d$ |
| --- | --- | ---: | ---: |
| 6 | base 1106 | 5 | 16384 |
| 10, 11 | base 1106 | -5 | 8192 |
| 7, 8 | base two | 1 | 32768 |
| 12, 13 | base two | -1 | 16384 |

The nonzero multipliers do not change the center equation. In each
group the normalized sequences satisfy

```math
X_{n+3}=-3X_{n+2}+12X_{n+1}+64X_n, \qquad\text{(1)}
```

with these initial coefficient pairs:

| Group | $`(C_0,D_0)`$ | $`(C_1,D_1)`$ | $`(C_2,D_2)`$ |
| --- | --- | --- | --- |
| base 1106 | $(1,-1106)$ | $(6761,-34722)$ | $(-22767,-40306)$ |
| base two | $(-6335,12670)$ | $(14249,185646)$ | $(-182703,179678)$ |

These equalities are established from the original carry equations,
not guessed from matching samples. Every relevant self-loop has
coordinate linear part

```math
A=\frac14\begin{pmatrix}-3&-2\\2&-4\end{pmatrix}.
```

After adjoining the constant coordinate $c=b-1$, the denominator-cleared
operator has block form

```math
M=\begin{pmatrix}-3&-2&u\\2&-4&v\\0&0&4\end{pmatrix}.
```

For the three self-loop carry words `00110011`, `11000000`, and
`00001100`, respectively, $(u,v)$ equals $(3,2)$, $(4,0)$, and
$(2,4)$. In every case

```math
M^3+3M^2-12M-64I=0.
```

The possible additional constant in a suffix functional contributes
a multiple of $4^n$ after denominator clearing; that sequence is also
annihilated by the same polynomial, whose value at four is zero.
Thus every retained suffix gives (1) for every index.
Deriving the displayed first three pairs independently for all seven
forms therefore proves the group identifications for all $n$.
In particular, moving the insertion point across an existing copy of
the same loop is accounted for; no index shift is silently omitted.

All three initial $C$ coefficients in both groups are congruent to
one modulo eight. Equation (1) preserves that residue, so

```math
C_n\equiv1\pmod8\quad\text{for all }n\ge0. \qquad\text{(2)}
```

Thus $C_n$ is always odd and nonzero. An integer center base requires
$`C_n\mid D_n`$.

## 2. Two exact conic identities

Let $`Q=\begin{pmatrix}4&-1\\-1&4\end{pmatrix}`$. Direct multiplication
gives $A^TQA=Q$ and $AQ^{-1}A^T=Q^{-1}$, with

```math
Q^{-1}=\frac1{15}\begin{pmatrix}4&1\\1&4\end{pmatrix}.
```

The following derivation treats both groups uniformly. Subtract the
self-loop fixed point $f(b)$ and let the initial centered coordinates
be $z_0=T(b,1)^T$. Write the retained suffix residual as
$Lz+a b+d$. Set $E=4^n$, choose the normalization scale $s$ in the
table below, and define

```math
U=C_n-saE,\quad V=D_n-sdE,\quad
r=sE\,LA^n=(U,V)T^{-1}.
```

Since $LQ^{-1}L^T=1$ in both groups,

```math
rQ^{-1}r^T=s^2E^2. \qquad\text{(3)}
```

The representative forms and all intermediate data are:

| Quantity | Base-1106 group, form 6 | Base-two group, form 7 |
| --- | --- | --- |
| Fixed point $f(b)$ | $((b-1)/3,(b-1)/3)$ | $(8(b-1)/15,2(b-1)/15)$ |
| Suffix row $L$ | $(-7/64,-61/32)$ | $(1673/1024,-781/512)$ |
| Centered offset $(a,d)$ | $(1/8,-49/32)$ | $(-3/32,219/256)$ |
| Normalization $s$ | $16384/5$ | $32768$ |
| $(U,V)$ | $`(C_n-2048E/5,D_n+25088E/5)`$ | $`(C_n+3072E,D_n-28032E)`$ |

For base 1106,

```math
T=\begin{pmatrix}-205/768&-43/384\\31/384&-119/192\end{pmatrix},
\qquad T^{-1}=\begin{pmatrix}-238/67&43/67\\-31/67&-205/134\end{pmatrix}.
```

For base two,

```math
T=\begin{pmatrix}-61/480&-67/240\\-17/240&1/120\end{pmatrix},
\qquad T^{-1}=\begin{pmatrix}-2/5&-67/5\\-17/5&61/10\end{pmatrix}.
```

Expanding (3) and removing a positive rational common factor gives,
respectively,

```math
\boxed{278C_n^2+91C_nD_n+68D_n^2+228864C_nE
 +645120D_nE+630194176E^2=0,} \qquad\text{(4)}
```

and

```math
\boxed{38C_n^2-29C_nD_n+8D_n^2+1046400C_nE
 -537600D_nE+8303411200E^2=0.} \qquad\text{(5)}
```

The independent validator checks the matrix inverses, both dual
norms, all six expanded coefficients of each conic, and the source
carry formulas. The identities therefore hold at every index; finite
term agreement is not their justification.

## 3. Integer-center target sets

For base 1106, reduce (4) modulo the odd nonzero $C_n$ under the
necessary hypothesis $`C_n\mid D_n`$. Since $E$ is a power of two,

```math
C_n\mid630194176=2^{20}\cdot601
\quad\Longrightarrow\quad C_n\mid601.
```

The signed divisors of the prime 601 consistent with (2) are

```math
\boxed{C_n\in\{1,601\}.} \qquad\text{(6)}
```

For base two, the same reduction of (5) first gives

```math
C_n\mid25\cdot7\cdot181,
```

because $8303411200=2^{18}\cdot5^2\cdot7\cdot181$.
If $25\mid C_n$, then $25\mid D_n$. The first three terms of
(5) would be divisible by 625. Its next two terms would also be
divisible by 625, because both 1046400 and 537600 are divisible by
25. But the last term has 5-adic valuation exactly two. Reduction
modulo 125 is a contradiction. Thus $C_n\mid5\cdot7\cdot181=6335$.
Its signed divisors consistent with (2) give

```math
\boxed{C_n\in\{-6335,-7,1,905\}.} \qquad\text{(7)}
```

These are necessary target sets, not yet accepted centers. The next
two sections solve all their target equations relevant to an integer
base, without imposing additional digit constraints.

## 4. Complete modular periods remove all noninitial targets

The common companion matrix is

```math
v_n=\begin{pmatrix}C_n\\C_{n+1}\\C_{n+2}\end{pmatrix},
\qquad T_3=\begin{pmatrix}0&1&0\\0&0&1\\64&12&-3\end{pmatrix},
\qquad v_{n+1}=T_3v_n.
```

The full vector closes in each period below. Its first coordinates are:

| Group | Modulus | Period | First-coordinate residues |
| --- | ---: | ---: | --- |
| base 1106 | 17 | 8 | $1,12,13,16,9,11,11,12$ |
| base two | 17 | 8 | $6,3,13,7,4,3,11,4$ |
| base two | 19 | 9 | $11,18,1,5,9,2,4,18,8$ |

The base-1106 target 601 has residue six modulo 17, which does not
appear. Its original target one occurs only at index zero modulo eight.

For base two, targets one and $-7$ have residues one and ten modulo
17, neither of which appears. Target 905 has residue twelve modulo
19, which does not appear in that closed period. The original target
$-6335$ has residue six modulo 17 and occurs only at index zero
modulo eight.

Therefore each group's only remaining target is its original $C_0$,
and any occurrence requires $n=8k$. Every modular exclusion uses a
complete closed vector orbit, not an observed finite prefix.

## 5. One matrix lifting step resolves both original targets

Exact integer multiplication gives

```math
T_3^8=
\begin{pmatrix}
27456&15708&-1547\\
-99008&8892&20349\\
1302336&145180&-52155
\end{pmatrix}=I+17B,
```

where

```math
B=\begin{pmatrix}
1615&924&-91\\
-5824&523&1197\\
76608&8540&-3068
\end{pmatrix}.
```

Let $\ell=(1,0,0)$. With the corresponding initial vector in each
group,

```math
\ell B(1,6761,-22767)^T=8320576\equiv11\pmod{17},
```

```math
\ell B(-6335,14249,-182703)^T=19561024\equiv8\pmod{17}.
```

Both residues are nonzero. Apply the elementary
[matrix lifting lemma](base51326-self-loop.md#4-an-elementary-matrix-lifting-lemma):
if $S=I+pB$ for an odd prime $p$ and $\ell Bv\not\equiv0\pmod p$,
then for every positive integer $k$,

```math
v_p\!\left(\ell(S^k-I)v\right)=1+v_p(k).
```

For completeness, its induction writes
$S^{p^r}=I+p^{r+1}B_r$ with $B_r\equiv B\pmod p$.
The binomial terms of degree at least two vanish modulo $p^{r+3}$
when taking the next $`p`$th power. Writing $k=p^r u$, with $p\nmid u$,
then gives a quotient congruent to $u\ell Bv\ne0\pmod p$.
Thus the expression is nonzero, not just divisible by a large prime
power. The referenced proof gives every binomial inequality explicitly.

Consequently, for every $`k>0`$,

```math
v_{17}(C_{8k}-1)=1+v_{17}(k)\quad\text{in the base-1106 group},
```

```math
v_{17}(C_{8k}+6335)=1+v_{17}(k)\quad\text{in the base-two group}.
```

Neither original target can recur at a positive index. Combining this
with the other modular exclusions proves that (6) or (7) can hold only
at $n=0$. The zero-index center equations give bases 1106 and 2,
respectively. Hence every one of the twelve templates has **no integer
center base after any positive number of inserted loops**.

## 6. Why this is stronger than the earlier failed norm bound

The earlier real norm inequalities had negative leading coefficients
for these forms and therefore gave no upper base bound. Reusing those
inequalities alone would not resolve the templates. Keeping both
coefficient sequences instead yields the conic identities (4)--(5),
whose reduction modulo $C_n$ supplies finite target sets. The base-two
conic initially allowed an extra power of five; the valuation argument
is needed before the stated modular target exclusions apply.

A small exploratory modular probe checked the fixed list
`3,5,7,11,13,17,19,23,25,29,31,37,41,43,47,49,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127`,
with a cap of 100,000 transitions per modulus and group. It suggested
the small moduli 17 and 19. The artifact retains all 64 exploratory
periods and target-index sets; the proof requires only the three small
closed orbits displayed above. The caps play no part in the conclusion.
No large-index recurrence scan or extrapolation is
used. All important conic and lifting steps are explicit above.

The normalization and equivalence of forms are essential. A common
factor five in the base-1106 coefficients is removed at every index
using (1), while the denominator scale $s=16384/5$ is retained in the
norm derivation. Dropping that scale would produce a different conic.
The nonzero signs and factors relating the seven forms are likewise
kept in the certificate.

The result concerns the specified fixed prefixes, one repeated
self-loop, and their retained suffixes. It does not classify arbitrary
mixed cycles, different initial prefixes, edited carry paths, or all
wider core layouts. No additional Lychrel number or new accepting
base is claimed. The other new recurrence packages and the historical
catalogue can be combined by a separate integration step; their
original files remain unchanged here.

## 7. Reproducibility

```bash
python3 scripts/certify_carry_pumping_remainder.py
python3 scripts/validate_carry_pumping_remainder.py
```

The independent validator reconstructs the seven prefix/suffix forms
using separate Fraction carry equations, verifies their common
all-index operator identity and normalization, derives both conics
independently, and checks all three modular periods and the shared
lifting matrix. Artifact and source hashes bind the new package to the
frozen states and the previously proved lifting lemma.
