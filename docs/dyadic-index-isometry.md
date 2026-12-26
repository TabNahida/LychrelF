# A universal exact index sieve for fixed carry suffixes

**English** · [简体中文](dyadic-index-isometry.zh-CN.md) · [Topic index](topics.md)

Every genuine fixed suffix beginning at `00001100` has a canonical
center numerator C_n. For any two distinct integer hierarchy indices,

```math
\boxed{v_3(C_m-C_n)=v_3(m-n).} \qquad\text{(1)}
```

In particular a fixed target can occur at most once, even when the
sequence is extended to negative indices. Any exact negative anchor
therefore excludes that target at every nonnegative index. The result
holds for every suffix length and removes the need to check a new
lifting derivative for each word or anchor.

This note also gives an exact algorithm computing the unique possible
index of a target modulo successive powers of three. It is a
congruence sieve, not a decision procedure for all infinite index sets.
The distinction matters: every integer target has compatible index
classes at every precision, even if it is never attained at an
ordinary nonnegative index.

## 1. Canonical coefficients and universal residues

Use the normalization in
[the nondegeneracy theorem](dyadic-suffix-nondegeneracy.md): a k-edge
center residual is `(a*p+c*t+d*b+e)/4^k`. Odd centers allow k=0;
even centers require k>=1. The carry proof supplies

```math
(a,c)=(2,1)\pmod3,\qquad d+e=0\pmod3. \qquad\text{(2)}
```

At hierarchy index n the numerator pair is

```math
C_n=aP_n+2cR_n+16d\,4^n,\qquad
D_n=aQ_n+2cS_n+16e\,4^n.
```

The first three (P,Q,R,S) rows are

```text
n=0: ( 1, -2,  5,  -2)
n=1: ( 9,-18, 13, -26)
n=2: (49, 30, 85, -42).
```

Consequently

```text
(C0,D0) = ( a+10c+16d,    -2a-4c+16e)
(C1,D1) = (9a+26c+64d,   -18a-52c+64e)
(C2,D2) = (49a+170c+256d, 30a-84c+256e).
```

Both sequences obey the exact recurrence

```math
X_{n+3}=-3X_{n+2}+12X_{n+1}+64X_n. \qquad\text{(3)}
```

Modulo three it reduces to X_(n+3)=X_n. Substituting (2) in the
three initial pairs proves the universal formulas

```math
\boxed{C_n=d-n,\qquad D_n=1-d+n\pmod3.} \qquad\text{(4)}
```

Thus C_n+D_n=1 modulo three. An integer center requires C_n to divide
D_n, so n=d modulo three is impossible. The other two classes satisfy

| Base b modulo 3 | Necessary index n modulo 3 |
| ---: | ---: |
| 0 | d-1 |
| 2 | d+1 |

Base one modulo three is excluded. That base obstruction was already
known globally; the suffix-dependent index residue and (1) are the
additional information here. These conditions do not check digits.

## 2. Negative indices and the exact ambient ring

Let v_n=(C_n,C_(n+1),C_(n+2))^T, with

```math
T=\begin{pmatrix}0&1&0\\0&0&1\\64&12&-3\end{pmatrix}.
```

The inverse matrix is

```math
T^{-1}=\begin{pmatrix}-12/64&3/64&1/64\\1&0&0\\0&1&0\end{pmatrix}.
```

It extends the sequence uniquely to every integer index over
$`\mathbb Z[1/2]`$. These are algebraic auxiliary indices, not negative
length carry paths. Because powers of two are units modulo every
power of three, both (3) and (4) remain valid at negative indices.
The valuation v_3 is applied to rational numbers in the usual way,
subtracting the denominator valuation. No claim that every negative
value is an integer is needed.

## 3. One derivative works for every suffix and every anchor

Exact multiplication gives T^3=I+3B, where

```math
B=\begin{pmatrix}21&4&-1\\-64&9&7\\448&20&-12\end{pmatrix}.
```

With ell=(1,0,0), formula (4) implies at every integer r that

```math
\ell Bv_r\equiv C_{r+1}-C_{r+2}\equiv1\pmod3. \qquad\text{(5)}
```

The equality here is a congruence: the exact expression is
21C_r+4C_(r+1)-C_(r+2). This distinction is essential.

For k>0 the binomial expansion gives

```math
\ell((I+3B)^k-I)v_r
=3k\ell Bv_r+\sum_{j=2}^k3^j\binom{k}{j}\ell B^jv_r.
```

The first term has valuation 1+v_3(k). All matrix and vector entries
are integral at three, including at negative r. The identity
`j*binom(k,j)=k*binom(k-1,j-1)` bounds each higher term's valuation
below by v_3(k)+j-v_3(j), which is at least v_3(k)+2 for j>=2.
Hence the first term cannot cancel, and

```math
v_3(C_{r+3k}-C_r)=1+v_3(k). \qquad\text{(6)}
```

If two indices are distinct modulo three, (4) instead makes their
difference a unit. Combining this case with (6), ordering the two
indices if necessary, proves (1) for all distinct integers.

## 4. The change of sign at the first lifting boundary

Equation (4) has slope minus one as a function of n modulo three.
Once a residue modulo three is fixed, the higher-digit slope is plus
one. Explicitly, for every integer n, r>=1 and t in {0,1,2},

```math
C_{n+t3^r}=C_n+t3^r\pmod{3^{r+1}}. \qquad\text{(7)}
```

For r=1 this follows directly from
`T^3=I+3B`, `(T^3)^2=I+6B+9B^2`, and (5). Thus the first higher
digit already has the positive sign. For general r, put
k=t3^(r-1) in the expansion above. Its first term divided by 3^r
is t modulo three; all remaining terms are divisible by 3^(r+1).
The t=0 case is immediate.

The map n to C_n modulo 3^r is well defined on index residues modulo
3^r by (1), injective there, and therefore a permutation of that finite
set. For an integer target z the unique index residues are computed by

```math
n_1=d-z\pmod3,\quad0\le n_1<3,
```

and, for r>=1,

```math
t_r=\frac{z-C_{n_r}}{3^r}\pmod3,\qquad
n_{r+1}=n_r+t_r3^r,\quad0\le t_r<3. \qquad\text{(8)}
```

Only C_(n_r) modulo 3^(r+1) is required. Modular matrix exponentiation
uses logarithmically many matrix products in the index and avoids
constructing the enormous exact integer C_(n_r).

## 5. Primitive normalization and other unit rescalings

Suppose a chosen numerator convention is
$`\widehat C_n=uC_n`$, $`\widehat D_n=uD_n`$, with rational u and
v_3(u)=0. Then (1) is unchanged, while (7) has slope u modulo three.
For an integer normalized target z, the correct lifting formulas are

```math
n_1=d-u^{-1}z\pmod3,\qquad
t_r=u^{-1}\frac{z-\widehat C_{n_r}}{3^r}\pmod3. \qquad\text{(9)}
```

All inverses are of proven units. This includes removing powers of
two and dividing by a common odd factor g of the canonical pairs:
(4) implies 3 cannot divide such a g. For example, if g divides all
six coefficients of the first three (C,D) pairs, it cannot divide
C_0+D_0 by three. The recurrence preserves the same divisor at every
nonnegative index. Thus primitive odd normalization uses u=1/g, a
3-adic unit. Its negative extension lies in u*Z[1/2], still integral
at three; it need not lie in Z[1/2] for an arbitrary rational unit.

A rescaling divisible by three is outside these formulas: it changes
the valuation and destroys the claimed permutation modulo three.
The reusable implementation rejects that input.

## 6. What the index sieve can and cannot decide

A known exact anchor C_r=z, including r<0, settles a target completely:
injectivity excludes every other index. A computed residue n_r also
excludes the bounded interval 0<=n<=N whenever n_r>N and 3^r>N.
Neither statement requires an unproved growth estimate for C_n.

For an arbitrary target, the unique compatible index residues form a
3-adic limit. A nonnegative ordinary integer has an eventually zero
base-three tail; a negative integer has an eventually two tail. No
finite prefix proves either eventual behavior. In fact every target
survives this particular congruence sieve at some index residue at
every precision, so increasing precision alone cannot certify global
nonexistence. Other modular obstructions, exact anchors, or proven
index bounds remain necessary. This is why the theorem supports the
conic divisor reduction without claiming a general decision algorithm.

## 7. Reproducible certificate and implementation

The reusable module is `lychrelf/dyadic_index_isometry.py`. It supplies
exact pairs at signed indices, modular numerator evaluation and
target-index lifting with an explicit rational unit rescaling.

```python
from fractions import Fraction
from lychrelf.dyadic_index_isometry import pair_at, lift_target_index

form = (-1, 4, -2, 2)  # The zero-edge odd center.
assert pair_at(form, -1)[0] == -1
trace = lift_target_index(form, -1, 12)
assert trace["rows"][-1]["index_residue"] == 3**12 - 1
scaled = lift_target_index(form, -1, 12, unit=Fraction(-1, 7))
assert scaled["rows"][-1]["index_residue"] == 0
```

The first anchor in this example is checked by the exact recurrence.
The scaled example uses C_0=7 and a rational 3-adic unit; it does not
claim that this particular scaling is a primitive common divisor.

```sh
python3 scripts/certify_dyadic_index_isometry.py
python3 scripts/validate_dyadic_index_isometry.py
python3 -m unittest discover -s tests -p test_dyadic_index_isometry.py
```

The producer records exact matrix identities, canonical congruences,
signed-index controls, finite permutation controls, negative anchors,
unit rescalings and target-lifting traces. The validator independently
reconstructs sequences using rational forward/backward recurrence and
checks the traces using a separate modular evaluator; it does not
import the producer or reusable module. These finite controls catch
transcription mistakes. Equations (2)--(9), rather than a finite scan,
prove the unbounded theorem. Existing frozen files remain unchanged.
