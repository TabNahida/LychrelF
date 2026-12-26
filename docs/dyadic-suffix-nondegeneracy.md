# Every genuine fixed-suffix conic is nondegenerate

**English** · [简体中文](dyadic-suffix-nondegeneracy.zh-CN.md) · [Topic index](topics.md)

For every finite carry suffix beginning at `00001100` and ending at a
genuine odd or even center, the raw conic constant has exactly two
factors of three. In particular it cannot vanish. The corresponding
primitive conic constant is coprime to three.

This is an all-length theorem. It removes the possible zero-constant
exception left open in [the short-suffix classification](dyadic-short-suffixes.md).
The theorem needs the center carry equalities, but needs no digit
inequalities, legal-base assumption, or upper bound on suffix length.
It does not classify all accepting suffixes or construct a new Lychrel
number. Each fixed suffix has its own nonzero conic constant; allowing
the suffix to vary still gives an unbounded family of problems.

## 1. Canonical normalization and the assertion

Use the coordinate and carry conventions of the short-suffix proof.
Write the carry state as

```math
s=(c_l,c_r,d_l,d_r,e_l,e_r,h_l,h_r),
\qquad s_0=(0,0,0,0,1,1,0,0).
```

An edge from s to s' acts on x=(p,t)^T by

```math
x'=\frac{Ax+ub+v}{4},\qquad
A=\begin{pmatrix}-3&-2\\2&-4\end{pmatrix}. \qquad\text{(1)}
```

An odd center after k edges has residual

```math
\frac{ap+ct+db+e}{4^k},\qquad k\ge0.
```

For an even center the final edge is included in k, so k>=1. Its
residual is the new low digit minus the corresponding high digit,
with the same denominator convention. No even zero-edge residual is
defined in this architecture. These coefficients are canonical: do
not cancel their common factors before using the formulas below.

Set

```math
H=4a^2+2ac+4c^2,\quad J=15d+2a+8c,\quad K=15e-2a-8c.
```

For hierarchy index n, let E=4^n and use the canonical numerators

```math
C_n=aP_n+2cR_n+16dE,\qquad
D_n=aQ_n+2cS_n+16eE,
```

where p_n=(P_n b+Q_n)/(16E) and t_n=(R_n b+S_n)/(8E).
Their conic has coefficients in the order C^2, CD, D^2, CE, DE, E^2:

```math
\begin{aligned}
\mathcal Q={}&225(38C^2-29CD+8D^2)\\
&+240(-76J+29K)CE+240(29J-16K)DE+Z_{\mathrm{raw}}E^2,\\
Z_{\mathrm{raw}}={}&256(38J^2-29JK+8K^2)-3000H.
\end{aligned}
\qquad\text{(2)}
```

The quadratic identity in the short-suffix proof gives
$`\mathcal Q(C_n,D_n,4^n)=0`$ at every n. The result proved here is

```math
\boxed{v_3(Z_{\mathrm{raw}})=2.} \qquad\text{(3)}
```

We use v_3(0)=infinity when describing the other summand of (2).

## 2. The center row fixes the norm and two divisibilities

The terminal odd-center row is (-1,4), so its pulled-back row is

```math
(a,c)=(-1,4)A^k.
```

For an even center, the last-edge numerator has row (-7,-2); hence

```math
(a,c)=(-7,-2)A^{k-1}.
```

Let M be the matrix with rows (4,1) and (1,4). Direct multiplication
gives AMA^T=16M. Therefore the dual row norm is

```math
H=\begin{cases}
60\,16^k,&\text{odd center},\\
15\,16^k,&\text{even center}.
\end{cases} \qquad\text{(4)}
```

In both cases v_3(H)=1. The scalar 2a+8c is divisible by 15 for every
row index. Indeed A^2+7A+16I=0, so these scalars satisfy

```math
x_{j+2}=-7x_{j+1}-16x_j.
```

Their first two values are 30,-90 for odd rows and -30,210 for even
rows. Induction proves the divisibility, and consequently

```math
J=15j,\qquad K=15h,\qquad j+h=d+e, \qquad\text{(5)}
```

for integers j,h. Here j and h denote scalar offsets, not carry bits.

## 3. A carry potential controls the constant term at b=1

Define integer potentials

```math
\begin{aligned}
P(s)&=(c_l-c_r)+2(d_l-d_r)+(e_l-e_r)+2(h_l-h_r),\\
T(s)&=(c_l-c_r)+2d_l+d_r+(e_l-e_r)-h_l-2h_r.
\end{aligned}
```

Since T-P=3(d_r-h_l), the potentials agree modulo three. The initial
state has P(s_0)=0. Put ell=(2,1); then ell A=ell modulo three.

For clarity, the full affine translations in (1) are

```math
\begin{aligned}
u_1={}&-3h'_l+4h_r+2c'_l+2c_r+2d'_l+e'_l+e_r,\\
u_2={}&2h'_l+4d'_l-4d_r+2e'_l+2e_r,\\
v_1={}&3h_l-4h'_r-2c_l-2c'_r-2d_l-e_l-e'_r,\\
v_2={}&-2h_l-4d_l+4d'_r-2e_l-2e'_r.
\end{aligned} \qquad\text{(6)}
```

Substitution gives the exact integer identity

```math
2(u_1+v_1)+(u_2+v_2)=4\bigl(T(s')-T(s)\bigr).
```

Thus, after setting the formal base variable to one,

```math
\ell(u+v)=P(s')-P(s)\pmod3. \qquad\text{(7)}
```

This substitution is algebraic; it does not posit a numeral system
with base one. Because 4=1 modulo three, pulling an affine residual
back through an edge adds precisely the potential difference (7)
to its constant whenever its variable row is ell modulo three.
The variable row stays ell under every such pullback.

### Odd center

The terminal residual is

```math
-p+4t-(2e_r+h_r)b+(2e_l+h_l).
```

The genuine center equalities are c_l=c_r and d_l=d_r. Its variable
row is ell modulo three, and its constant at b=1, denoted q, obeys

```math
q+P(s)=3(e_l-e_r+h_l-h_r).
```

Hence q=-P(s) modulo three. Pulling back all k edges telescopes their
potential differences and gives

```math
d+e=-P(s_0)=0\pmod3. \qquad\text{(8)}
```

This includes k=0: there is an empty telescoping sum and the initial
state itself satisfies the odd-center carry equalities.

### Even center

For the last edge s to s', the corresponding high digit is

```math
p-h_l+bh'_l+h'_r-bh_r.
```

Subtracting it from the new low digit gives the canonical numerator

```math
-7p-2t+(u_1-4h'_l+4h_r)b+(v_1+4h_l-4h'_r).
```

The genuine even-center equalities are

```math
(c'_l,c'_r)=(c_r,c_l),\quad(d'_l,d'_r)=(d_r,d_l),
\quad e'_l=e'_r,\quad h'_l=h'_r.
```

If q is this numerator's constant at b=1, direct substitution yields

```math
q+P(s)=3(-c_l+c_r+3h_l+2h_r-5h'_l).
```

The row (-7,-2) is ell modulo three. Pulling back the preceding k-1
edges therefore proves (8) again. The last-edge denominator four
does not affect the congruence.

## 4. Exact valuation and primitive normalization

By (5) and (8), j+h=0 modulo three. Consequently

```math
38j^2-29jh+8h^2\equiv2j^2+jh+2h^2\equiv0\pmod3.
```

The first summand in Z_raw is

```math
256\cdot225(38j^2-29jh+8h^2),
```

which is divisible by 27. The other summand has
v_3(3000H)=1+1=2 by (4). Terms with different valuations cannot cancel,
so their difference has valuation exactly two. This proves (3).

Let g be the positive gcd of the six integer coefficients in (2).
The first three coefficients are 225 times 38,-29,8; each has
valuation exactly two. The mixed coefficients have a factor
240*15=3600, so each has valuation at least two. The final coefficient
has exactly two by (3). It follows that

```math
v_3(g)=2,\qquad v_3(Z_{\mathrm{raw}}/g)=0. \qquad\text{(9)}
```

Thus the primitive constant Z=Z_raw/g is nonzero and coprime to three.
This assertion uses primitive normalization of the stated canonical
conic. A different prior rescaling of C,D requires its own accounting.

The odd-numerator lemma gives C_n odd and nonzero. At an integer
center, C_n divides D_n. Reducing the primitive conic modulo C_n
gives C_n dividing Z E^2; since E is a power of four, C_n divides Z.
Every genuine fixed suffix therefore has a finite signed odd-divisor
target list, and no possible C_n on that list is divisible by three.
This is a necessary arithmetic condition; solving all recurrence
target problems or all suffix lengths is separate work.

## 5. Boundary case and an essential failed generalization

For the zero-edge odd suffix, (a,c,d,e)=(-1,4,-2,2). Then H=60,
J=K=0, Z_raw=-180000, g=225 and Z=-800. This explicitly verifies the
boundary case of the theorem; it is not an accepting positive-base
center.

The row and its parity alone do not prove nonvanishing. For the
one-edge odd row (a,c)=(11,-14), the arbitrary offsets (d,e)=(7,-2)
give H=960, J=15, K=60 and Z_raw=0. But d+e=5 is not zero modulo
three, so these offsets cannot arise from a genuine center suffix
starting at s_0. This counterexample explains why the carry potential
is needed rather than an unrestricted quadratic-form argument.

One exploratory route set S=d+e and used K=15S-J. The hypothetical
equation Z_raw=0 becomes

```math
32(J^2-9JS+24S^2)=5H.
```

With X=2J-9S this is the norm equation

```math
X^2+15S^2=\frac{5H}{8}
=\begin{cases}
75\,2^{4k-1},&\text{odd},\\
75\,2^{4k-3},&\text{even}.
\end{cases}
```

The odd k=0 right side is already nonintegral. At positive lengths,
however, this norm equation has abstract integer offset solutions,
including the counterexample above. The successful refinement was to
project the edge translations onto the left row ell modulo three and
use genuine center carry equalities. Equation (8) then forces S to be
divisible by three, while J already is, so the norm equation's left
side is divisible by nine and its right side has valuation one.
This is an alternative view of the same obstruction, not an extra
assumption about quadratic-form representations.

## 6. Reproducible controls and limits

Run the exact producer with:

```bash
python3 scripts/certify_dyadic_suffix_nondegeneracy.py
```

The certificate checks the symbolic matrix and linear identities,
then exhaustively checks all 65,536 old/new Boolean carry pairs,
all 64 odd-center carry tuples and all 1,024 even-center pairs.
It also checks every center-compatible suffix of lengths zero,
one and two without restricting the first exit: 17,477 cases in all.
For each of these cases it verifies the norm, offset congruence,
exact content valuation, and three canonical conic substitutions.
The non-center zero-constant counterexample is checked separately.

The local identities and induction prove arbitrary length. The
length-two enumeration is a transcription control, not the source of
an extrapolated claim. The certificate binds this document, its
producer and the existing coordinate/conic sources by SHA-256.
Previous frozen results are left unchanged. There is no bound on
suffix length, base or hierarchy index in the theorem; the finite
controls and their exact counts remain explicitly identified.
