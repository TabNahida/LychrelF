# All-index classification of two-edge dyadic suffixes

**English** · [简体中文](dyadic-short-suffixes.zh-CN.md) · [Topic index](topics.md)

For every legal hierarchy index n and every integer base, a suffix of
zero, one, or two carry edges accepts only in the following two cases:

| n | Base | Suffix | Center | Fixed-width core |
| ---: | ---: | --- | --- | --- |
| 0 | 2 | `00001100` | Even | `0001` |
| 0 | 2 | `00011100,00111101` | Odd | `0010001` |

Here the starting state is the one following the boundary
`10001110 -> 00001100` and n additional `00001100` loops. The statement
has no repetition-index or numerical-base cutoff. Its suffix length is
explicitly bounded by two. In particular every positive hierarchy
index rejects all suffixes of these lengths, even if the first edge
leaves the repeated branch. Leading zeros in the listed cores belong
to the fixed-width core architecture; neither word is asserted to be
a new ordinary Lychrel seed.

The proof combines the [full chain invariant](dyadic-chain-acceleration.md)
with a general fixed-suffix numerator lemma. This moves beyond direct
center termination to all short exits. Longer paths, including the
known five-edge base-27026 suffix, remain outside the classification.

## 1. An odd numerator at every index for every fixed suffix

Write the hierarchy coordinates as

```math
p_n=\frac{P_n b+Q_n}{16\,4^n},\qquad
t_n=\frac{R_n b+S_n}{8\,4^n},
```

where P_n is odd. Every fixed-carry edge has the form

```math
x'=\frac{Ax+u b+v}{4},\qquad
A=\begin{pmatrix}-3&-2\\2&-4\end{pmatrix},
```

with integer vectors u,v. Pull an odd center back through k edges.
Its residual is `(a*p+c*t+d*b+e)/4^k`, with integer coefficients.
The initial center row on p,t is `(-1,4)`. Pulling back an edge right
multiplies this row by A, so its first coordinate remains odd.
For an even center, the last-edge row is `(-7,-2)/4`; the same argument
applies to the preceding k-1 edges. The required carry symmetries
restrict the allowed words but do not change these row identities.

The canonical center numerator at hierarchy index n is therefore

```math
\begin{aligned}
C_n&=aP_n+2cR_n+16d\,4^n,\\
D_n&=aQ_n+2cS_n+16e\,4^n,
\end{aligned}
\qquad
\text{residual}=\frac{C_n b+D_n}{16\,4^{n+k}}.
```

In particular **C_n is always odd and nonzero**, for every fixed finite
suffix length, not merely after an eventual stabilization of its
2-adic valuation. Any integer center must satisfy `C_n | D_n`.
Canceling a common odd factor is optional and preserves this conclusion.

Four times the affine loop matrix on `(p,t,b,1)` satisfies
`H^3+3H^2-12H-64I=0`. Consequently both numerator sequences satisfy

```math
X_{n+3}=-3X_{n+2}+12X_{n+1}+64X_n. \qquad\text{(1)}
```

This identity, together with three exact initial pairs, determines each
center sequence for all indices. It is not a fit to sampled terms.

## 2. A universal conic for a fixed suffix

Let `J=15d+2a+8c`, `K=15e-2a-8c`, and
`H_0=4a^2+2ac+4c^2`. For E=4^n, the canonical numerators satisfy

```math
\begin{aligned}
0={}&225(38C^2-29CD+8D^2)\\
&+240(-76J+29K)CE+240(29J-16K)DE\\
&+\{256(38J^2-29JK+8K^2)-3000H_0\}E^2.
\end{aligned}
\qquad\text{(2)}
```

To derive this, center the loop at
`f_A=(2(b-1)/15,8(b-1)/15)`. Its initial displacement has coefficient
matrix and inverse

```math
F=\begin{pmatrix}-17/240&1/120\\11/120&17/60\end{pmatrix},
\qquad F^{-1}=\begin{pmatrix}-68/5&2/5\\22/5&17/5\end{pmatrix}.
```

The loop preserves `Q(z)=4z_1^2-2z_1z_2+4z_2^2`. Its dual form gives,
for `U=C-(16J/15)E` and `V=D-(16K/15)E`,

```math
38U^2-29UV+8V^2=\frac{40}{3}H_0E^2.
```

Expanding and multiplying by 225 gives (2). After removing the common
integer coefficient factor, let Z be the primitive E-squared coefficient.
If Z is nonzero, `C | D`, the conic, and oddness give `C | Z`.
Thus every fixed suffix with Z nonzero has a **finite signed odd-divisor
target list** for C, despite having infinitely many possible indices.
The case Z=0 must be flagged separately; this argument does not claim
a general decision procedure for every finite suffix.

The certificate uses a primitive normalization of the first three
numerator pairs. Each resulting sequence remains odd by its initial
values and (1). Its conic is independently reconstructed by the same
quadratic identity with the adjusted scale. All 502 groups used below
have a nonzero Z. The general formula and parity proof were also
independently derived by a separate agent before packaging.

## 3. Exhaustive carry coverage and exact grouping

At the initial hierarchy state, the
[all-exit theorem](dyadic-exits.md) permits only
`0 g 0 f 1 e 0 h`, with four independent bits. For the second edge we
retain all 256 carry assignments, even those that may later fail a
digit inequality. This is an overenumeration, so it cannot silently
discard an accepting suffix at a large index.

An odd center requires equality of the low/high c pair and d pair.
An even center requires the new c,d pairs to reverse the old pairs,
and equal new e and h pairs. These exact symmetries give:

| Suffix edges | Odd cases | Even cases |
| ---: | ---: | ---: |
| 0 | 1 | 0 |
| 1 | 4 | 1 |
| 2 | 1024 | 64 |

The 1,094 cases reduce to 502 distinct normalized initial-pair triples.
Equation (1) proves that grouping equal triples preserves the center
equation at every n. Every original word remains attached to its group;
grouping does not assume that words with the same center equation have
the same digit feasibility.

## 4. Exact norm bounds settle 448 groups

For a pulled-back center `ell*x+d*b+e=0`, evaluate its affine offset at
f_A. Cauchy-Schwarz in the preserved quadratic form gives the necessary
inequality

```math
(\ell f_A+db+e)^2-\|\ell\|_{Q^{-1}}^2\,
\frac{8b^2+29b+38}{120}\le0. \qquad\text{(3)}
```

All coefficients are exact rationals. In 448 groups its b-squared
coefficient is positive. The saved integer boundary B+1 has both a
positive polynomial value and a positive derivative. Since the leading
coefficient is positive, the polynomial stays positive for all b>B.
Every such bound satisfies B<=15.

The legal hierarchy bases are `b=2 mod16`, b>=2, so these groups need
only the binary base. Its legal hierarchy indices are exactly zero
and one. Those are consequences of proven bounds, not chosen search
cutoffs. Direct substitution of the center equation then leaves a
finite list whose full digit columns are checked separately.

## 5. Conic targets and backward anchors settle the other 54 groups

For each remaining group, enumerate all signed odd divisors of Z.
Complete closed orbits of the three-coordinate recurrence (1) modulo
the saved small moduli discard impossible target values. The proof
retains every state of every orbit used and its closing equality.
There is no inference from an orbit merely surviving a finite cap.

The remaining 42 targets are all handled by a single 3-adic lifting
identity. Put

```math
T=\begin{pmatrix}0&1&0\\0&0&1\\64&12&-3\end{pmatrix},
\quad T^3=I+3B,\quad
B=\begin{pmatrix}21&4&-1\\-64&9&7\\448&20&-12\end{pmatrix}.
```

For each retained target, the certificate gives an anchor r in
`{-3,-2,-1,0,1,2}` with integer vector
`v=(C_r,C_(r+1),C_(r+2))`. Negative anchor terms are obtained by solving
(1) backward exactly. They are algebraic auxiliary indices, not legal
negative-length carry chains. A complete modulo-three orbit forces
`n=r mod3`, and `ell*B*v` is a unit modulo three for `ell=(1,0,0)`.

For every k>0, the binomial expansion yields

```math
v_3\left(\ell((I+3B)^k-I)v\right)=1+v_3(k). \qquad\text{(4)}
```

The first term has that valuation. A term with j>=2 has valuation at
least `v_3(k)+j-v_3(j)>=v_3(k)+2`, using
`j*binom(k,j)=k*binom(k-1,j-1)`. The higher terms cannot cancel the
first term. Thus `C_(r+3k)` never equals its anchored target again.
Negative r excludes every nonnegative index in its residue class;
nonnegative r leaves only that original index.

There are 37 negative anchors and five nonnegative anchors. Of the
latter, the positive integral base candidates are just b=2 and b=18.
The base-18 candidate has suffix `01001001,00000010` at n=0; its full
digit-column replay rejects it. Nonintegral or negative candidate bases
are discarded exactly. The norm-bound candidates and these final
column checks leave precisely the two binary cases in the first table.

## 6. Discovery, verification, and limitations

The initial reconnaissance grouped the 1,094 cases and tested complete
modular orbits at odd primes below 500, with a 200,000-transition cap.
Thirty-four groups still had target values after this modular sieve.
Several targets appeared to persist at every tested prime. Backward
recurrence exposed them as actual values at indices -1, -2, or -3;
the 3-adic identity then excluded every nonnegative return to them.
Thus increasing the modulus scan alone was the wrong simplification.

Only the small closed orbits actually used by the proof are retained
in the certificate, with moduli drawn from
`8,3,5,7,11,13,17,19,23,29,31`. The final orbit cap is 10,000 and every
used orbit closes. No finite repetition scan supplies an infinite claim.

```bash
python3 scripts/certify_dyadic_short_suffixes.py
python3 scripts/validate_dyadic_short_suffixes.py
```

The general odd-numerator and conic lemmas apply to arbitrary fixed
suffixes when the stated nondegeneracy holds. The complete acceptance
classification here applies only to suffix lengths through two.
Further work must handle longer words, possible zero constant terms,
or a sound finite abstraction covering arbitrary suffix lengths.
