# All-depth five-adic classification of joint centers

**English** · [简体中文](joint-five-adic-centers.zh-CN.md) · [Topic index](topics.md)

## 1. Results and scope

This note continues [joint-offset-arithmetic.md](joint-offset-arithmetic.md)
for the same joint coefficient equation `C[n,m]*B+D[n,m]=0`. The old
resultant theorem applied to every offset but retained a large fixed
power of five. Here the common-zero classes of C,D are classified at
every five-adic depth, and the necessary divisor bound improves to

```math
\boxed{C_{n,m}\mid5V_h.}\qquad\text{(1)}
```

The two directions remain terminal `(n,m)=(k,k+h)` and early
`(n,m)=(k+h,k)`, with h,k nonnegative. No additional complete offset
exclusion is claimed in this package.

There is a unique pair `(n_*,m_*)` in the five-adic integers Z_5 defined
below. Put `s_*=n_*+m_*` and `eta=m_*-n_*`. For every e>=1 and every
nonnegative n,m,

```math
\boxed{5^e\mid C_{n,m},D_{n,m}
\iff n\equiv n_*\pmod{5^{e-1}},\quad
n+m\equiv s_*\pmod{5^e}.}\qquad\text{(2)}
```

Equivalently, with `v5(0)=infinity`,

```math
\boxed{v_5(\gcd(C_{n,m},D_{n,m}))
=\min\{v_5(n-n_*)+1,\ v_5(n+m-s_*)\}.}\qquad\text{(3)}
```

For each fixed nonnegative h the exact maximum of this common valuation
over all running indices k>=0 is

```math
\begin{aligned}
\mathcal T_h:&\quad 1+v_5(h-\eta),\\
\mathcal E_h:&\quad 1+v_5(h+\eta).
\end{aligned}\qquad\text{(4)}
```

The maxima are finite and attained. They concern a common prime-power
divisor, not existence of an integer center or a Lychrel family.

The offset eta is exactly the terminal V-root in the class 3 modulo5;
the early root is -eta, in the class 2 modulo5. Thus (4) can be computed
using ordinary nonzero integers V_h:

```math
\max_k v_5(\gcd(C,D))=
\begin{cases}
1+v_5(V_h),&\mathcal T_h:\ h\equiv3\pmod5,\\
1+v_5(V_h),&\mathcal E_h:\ h\equiv2\pmod5,\\
1,&\text{otherwise}.
\end{cases}\qquad\text{(5)}
```

An integer center has C dividing D, so its C has the same five-adic
valuation as this gcd. Formula (5) proves (1) when combined with the
previous all-offset resultant theorem. It also removes *all* five
factors of V_h from the bound on the other V-root branch.

## 2. An integral replacement for the second equation

Use the frozen two-row form matrices, with rows indexed by m=0,1:

```text
C forms:
  (27392, -23939, -27403)
  (123648, 606021, -23939)
D forms:
  (556288, -369786, 25238)
  (-1751808, 2184694, -369786).
```

Each coefficient of D-4C is divisible by five. Therefore

```math
E_{n,m}=\frac{D_{n,m}-4C_{n,m}}5
```

is an integer coefficient sequence with forms

```text
E forms:
  (89344, -54806, 26970)
  (-449280, -47878, -54806).
```

This divisibility holds at the level of the six form coefficients,
not just at sampled index values. In particular E has the same exact
joint transfer representation as C and D.

Let

```math
U=\begin{pmatrix}4&0&0\\0&-7&1\\0&-16&0\end{pmatrix},\quad
W=\begin{pmatrix}0&1\\-16&-7\end{pmatrix},\quad
v_0=(1,0,1)^T,\quad e_0=(1,0).
```

If F_C and F_E denote the displayed 2-by-3 form matrices, then

```math
C_{n,m}=e_0W^mF_CU^nv_0,\qquad
E_{n,m}=e_0W^mF_EU^nv_0.
```

Normalize by the five-adic unit `4^(n+m)` and write

```math
A=U/4,\quad T=W/4,\quad
\mathcal F(n,m)=\binom{c(n,m)}{e(n,m)}
=4^{-n-m}\binom{C_{n,m}}{E_{n,m}}.
```

The lowercase e(n,m) is a function, while e used as a congruence depth
is a positive integer. The numeral base is still B. Multiplication by
the normalization unit changes none of the divisibility conditions.

## 3. A translation lemma valid at every depth

For either matrix Z=A,T, let K=Z-I. These matrices have coefficients
in Z_5, because only powers of four appear in their denominators.
Exact calculation gives `K^2=0 modulo5`. Hence

```math
Z^5=(I+K)^5\equiv I+5K\pmod{25}.
```

Indeed, the remaining terms are `10K^2+10K^3+5K^4+K^5`.
The first two are divisible by25, and `K^4,K^5` are themselves
divisible by25. Induction by taking fifth powers now gives, for every
r>=1,

```math
Z^{5^r}\equiv I+5^rK\pmod{5^{r+1}}.\qquad\text{(6)}
```

All binomial terms of degree at least two acquire valuation at least
r+2 in the induction step. Thus for integers i,j,

```math
A^{i5^r}\equiv I+i5^r(A-I),\qquad
T^{j5^r}\equiv I+j5^r(T-I)\pmod{5^{r+1}}.\qquad\text{(7)}
```

The matrices are invertible over Z_5, so the congruence also holds for
negative i,j. In particular the normalized matrix powers are compatible
under reduction of their exponents modulo `5^r`. This defines continuous
powers for all n,m in Z_5, and hence defines the continuous map
`mathcal F: Z_5^2 -> Z_5^2`. No ambiguous expression `4^x` for a general
five-adic x is required: only the normalized matrices A and T are
extended, not the unnormalized powers of four.

Modulo five, `Z^x=I+xK` because `K^2=0`. Expanding the two transfer
representations gives, exactly,

```math
c(n,m)=4+2n+2m,\qquad e(n,m)=4+n+2m\pmod5.\qquad\text{(8)}
```

Both mixed n*m coefficients vanish. The derivative matrix is constant:

```math
J=\begin{pmatrix}2&2\\1&2\end{pmatrix},\quad
\det J=2,\quad J^{-1}=\begin{pmatrix}1&4\\2&1\end{pmatrix}\pmod5.
```

Equations (7) and the same transfer expansion prove the stronger
translation formula

```math
\mathcal F(n+i5^r,m+j5^r)
\equiv\mathcal F(n,m)+5^rJ\binom ij\pmod{5^{r+1}}
\qquad(r\ge1).\qquad\text{(9)}
```

Here the absence of a mixed term in (8) also makes the two derivative
columns independent of n,m modulo5. Equation (9), rather than an
assumption based on finite residue tables, supplies the Hensel step.

## 4. Unique root and the two different precisions in the common-zero test

Equation (8) has the unique simultaneous zero `(n,m)=(0,3)` modulo5.
Suppose a unique zero `(n_r,m_r)` has been found modulo `5^r`. Write

```math
\mathcal F(n_r,m_r)=5^r(f_r,g_r)\pmod{5^{r+1}}.
```

Its 25 possible lifts are indexed by i,j modulo5. By (9), exactly one
is zero: its correction solves `J(i,j)^T=-(f_r,g_r)^T`. Explicitly,

```math
i=-f_r-4g_r,\qquad j=-2f_r-g_r\pmod5.\qquad\text{(10)}
```

Every zero at the higher level must reduce to the unique lower zero.
Induction therefore proves unique compatible root residues at all
levels, defining `(n_*,m_*)`. It also proves the inverse congruence
statement

```math
c(n,m)=e(n,m)=0\pmod{5^r}
\iff(n,m)=(n_*,m_*)\pmod{5^r}.\qquad\text{(11)}
```

This inverse direction is essential for extracting valuations.

The original two equations have unequal precision after the replacement
of D: since `D=4C+5E`,

```math
C=D=0\pmod{5^e}
\iff c=0\pmod{5^e},\quad e(n,m)=0\pmod{5^{e-1}}.\qquad\text{(12)}
```

For e=1, (8) gives simply `n+m=3 modulo5`, agreeing with (2).
For e>=2, (12) first forces both c and e(n,m) to vanish modulo
`5^(e-1)`. By (11), n and m must agree with the unique root to that
precision. Choose root representatives `(n_e,m_e)` modulo `5^e`.
Every remaining pair has

```math
n=n_e+i5^{e-1},\qquad m=m_e+j5^{e-1}\pmod{5^e}.
```

The first row of (9) now gives

```math
c(n,m)=2(i+j)5^{e-1}\pmod{5^e}.
```

It vanishes precisely when `i+j=0 modulo5`, equivalently
`n+m=s_* modulo5^e`. Together with the already required root precision,
this is exactly

```math
n=n_*\pmod{5^{e-1}},\qquad n+m=s_*\pmod{5^e}.
```

Conversely these two congruences imply the root precision for both n and
m, force c to vanish to depth e by the displayed first-row calculation,
and force e(n,m) to vanish to depth e-1 by (11). Thus (12) gives the
reverse implication too. This proves (2), with neither necessity nor
sufficiency inferred from a finite table.

Let `a=v5(n-n_*)` and `b=v5(n+m-s_*)`. Equation (2) says that common
divisibility to every positive depth e is equivalent to `e-1<=a` and
`e<=b`. Its largest depth is precisely `min(a+1,b)`, proving (3).
The convention about infinite valuations causes no difficulty. For
ordinary nonnegative n,m, C is five modulo eight, hence nonzero, so
the common valuation is finite.

There are exactly five common-zero pairs modulo `5^e`: n has one free
last digit and m is determined by the sum condition. The old basis
period square had side `2*5^e`, so each pair appeared four times. This
explains its constant count of 20 at every depth, not only at e<=3.

## 5. Identifying the exceptional offset with a resultant root

The first root residues are:

| e | n_* modulo 5^e | m_* modulo 5^e | s_* modulo 5^e | eta modulo 5^e |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 0 | 3 | 3 | 3 |
| 2 | 10 | 13 | 23 | 3 |
| 3 | 10 | 38 | 48 | 28 |
| 4 | 10 | 38 | 48 | 28 |
| 5 | 635 | 38 | 673 | 2528 |
| 6 | 13135 | 38 | 13173 | 2528 |

The certificate records 12 levels and all 25 lift candidates at each
noninitial level. Agreement of these controls with V-roots is useful
verification, but the following argument proves the identification at
every depth.

Let `R=M/4`, where `M=[[-7,1],[-16,0]]`, and define normalized offset
coordinates `(a(x),b(x))=R^x(0,1)^T` for x in Z_5. Section 3 constructs
these powers too, since `(R-I)^2=0 modulo5`. They satisfy

```math
16a(x)^2-7a(x)b(x)+b(x)^2=1.
```

The identity holds for ordinary nonnegative indices after normalization
and therefore for all five-adic indices by continuity. Write
`mathcal V_T(x)=V_T(a(x),b(x))`. For integer h,
`mathcal V_T(h)=16^(-h)*V_T,h`, so their valuations agree.

At the unique root `(n_*,m_*)`, the normalized C and D both vanish
exactly in Z_5. In the terminal parameterization use running index
`k=n_*` and offset `eta=m_*-n_*`. The polynomial transfer identities
from the preceding resultant package hold for these normalized
coordinates, with its offset scale S=1 and running scale s=1. Its two
eliminants F,G consequently have a common root in Q_5, so their
resultant is zero.

The frozen exact polynomial factorization for the first projection is

```math
0=-2^{112}3^2 5^5Q^3J_0^2\mathcal V_T(\eta).
```

Here Q=1. Moreover eta=3 modulo5 and its normalized coordinates are
`(a,b)=(2,3) modulo5`. Direct evaluation of the frozen cubic gives
`J_0(2,3)=3 modulo5`. Thus J_0 is a unit. Every displayed factor apart
from mathcal V_T is nonzero in the field Q_5, proving

```math
\mathcal V_T(\eta)=0.
```

This is cancellation in an equality in a field. It does not cancel a
possibly nonunit factor from a necessary integer divisibility.

The previous all-level V-lifting theorem gives precisely one V-root
in each of the classes 2 and 3 modulo5. Hence eta is the class-3 root.
That theorem also gives the exact valuation-distance identity on each
root branch: for h=3 modulo5,

```math
v_5(V_{T,h})=v_5(h-\eta).
```

This follows by comparing its nested root classes at every depth;
there is no unproved differentiability assumption. On other h classes
the distance to eta has valuation zero. The reflection identity
`mathcal V_E(x)=mathcal V_T(-x)` identifies -eta with the early class-2
root. The integer V_h is strictly positive, so neither of these roots
can equal its corresponding nonnegative integer offset.

## 6. Exact maxima on offset lines and the refined divisor theorem

In the terminal direction put `x=k-n_*` and `delta=h-eta`.
Equation (3) becomes

```math
\min\{v_5(x)+1,\ v_5(2x+\delta)\}.\qquad\text{(13)}
```

For it to be at least e, x must be zero modulo `5^(e-1)` and
`2x+delta` must be zero modulo `5^e`. These are simultaneously solvable
if and only if `delta=0 modulo5^(e-1)`. If `r=v5(delta)`, the greatest
possible e is r+1. It is attained on the single running-index class

```math
k=(s_*-h)/2\pmod{5^{r+1}}.
```

That class contains nonnegative integers. At depth r+2 the compatibility
fails, proving the attained valuation is exactly r+1. The early
direction has signed offset -h and gives the same argument with
`delta=-h-eta`. Its attaining running-index class has the same formula
in terms of the nonnegative h and s_*. This proves (4), and the root
identification in Section 5 proves (5).

Now suppose C divides D. The old universal theorem gives

```math
C\mid5^{5+2[h\equiv4\pmod5]}V_h.
```

For every prime other than five, it already bounds the valuation of C
by that of V_h. Formula (5) bounds the five valuation by `1+v5(V_h)`.
Combining prime valuations proves `C | 5V_h` for every offset. The
power of two in V_h can still be removed because C is odd.

On the other V-root branch (terminal h=2 or early h=3 modulo5), the
sharper bound is `C | 5*V_h/5^v5(V_h)`. On h outside both root classes,
V_h is a five-adic unit and the same formula agrees with `5V_h`.

This removes the fixed factor `5^4` from the old general bound and the
factor `5^6` from offsets h=4 modulo5. It does not by itself exclude
all offsets, bound the running index k, or prove an integer center.

## 7. Proof controls, reproducibility, and limits

The initially tempting direct Jacobian of (C,D) is singular modulo5:
their normalized reductions are proportional. Treating it as an
ordinary nonsingular Hensel problem would be invalid. Replacing D by
the integral sequence `(D-4C)/5` is essential. It also explains the
one-digit difference between the two congruences in (2); omitting that
difference would contradict the five common zeros modulo each power.

The producer uses exponentiation in the quadratic ring
`Z[x]/(x^2+7x+16)` for coordinate powers. The independent validator uses
normalized 3-by-3 and 2-by-2 transfer matrices directly. Both check the
exact integral replacement, nilpotent matrix reductions, affine
coefficient expansion, inverse Jacobian, all 300 saved base/lift
candidates, and the inherited mod5,25,125 quotient classifications.

The first 12 lift levels are controls, not a cutoff in the theorem.
For h=0,...,32 in both directions, the certificate also records V's
five valuation, the predicted exact maximum common valuation, and an
explicit attaining k class. Coefficients at that k are checked modulo
one power beyond the predicted maximum, confirming attainment is
exact. These 66 arithmetic controls are separate from the all-offset
proof; they are not a new integer rectangle or a new offset exclusion
search.

All 766 non-overview bindings of the frozen extension checkpoint are
preserved. No old file, scan cap, GPU search, or base-1634 trajectory
is changed. No ordinary integer is identified with the five-adic root.

Run from the repository root:

```sh
python3 scripts/joint_five_adic_centers.py
python3 scripts/joint_five_adic_centers_validate.py
```
