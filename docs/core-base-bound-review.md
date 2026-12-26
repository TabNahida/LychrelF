# Independent review of the quantitative accepting-base bound

**English** · [简体中文](core-base-bound-review.zh-CN.md) · [Topic index](topics.md)

The review found **no correctness defect** in the stated necessary bound

```math
b<(13n+3)2^n\quad(n\text{ odd}),\qquad
  b<13n2^n\quad(n\text{ even}).
```

The reviewed files are the
[proof](quantitative-core-base-bounds.md),
[integer library](../lychrelf/core_base_bounds.py),
[generator](../scripts/certify_core_base_bounds.py),
[independent validator](../scripts/validate_core_base_bounds.py), and
[saved certificate](../results/quantitative_core_base_bounds.json).
None was changed by this review.

The conclusion is conditional on the existing complete folded-column
description and its necessary congruence $b=2\bmod4$. The proof and API
correctly retain their necessary-only scope. Passing the bound establishes
neither a returning core nor a Lychrel number.

## 1. Reconstructing the affine recurrence

As a separate algebra check, the review reconstructed the new low digit
and high image digit directly from the paired columns. With the proof's
old/new carry notation, write

```math
\begin{aligned}
S_y&=p-h_L+bh'_L,\\
\bar x&=S_y+h'_R-bh_R,\\
f_L&=\frac{S_y-e_L-e'_R+b(e'_L+e_R)}2-t,\\
p'&=\frac{f_L-2\bar x-c_L-c'_R-d_L
                   +b(c'_L+c_R+d'_L)}2,\\
t'&=2(p'+\bar x)+c_L+c'_R+d'_R-b(c'_L+c_R+d_R).
\end{aligned}
```

Exact sparse-polynomial expansion reproduces both published coordinates,
including all four carry polynomials $K,J,C,D$. The coefficients were
checked as identities in independent formal variables, rather than by
sampling bases or digit values.

The matrix identity $A^\mathsf{T}GA=G$, where
$`G=\left(\begin{smallmatrix}4&-1\\-1&4\end{smallmatrix}\right)`$,
and both dual quadratic identities also hold coefficient by coefficient.
Thus the norm argument applies to the full affine trajectory through a
triangle inequality. It does not require an invariant for the affine
recurrence itself.

## 2. Dyadic denominator and noncancellation argument

The initial slopes are dyadic, and each affine update combines them with
integers using division by four. Every later slope remains dyadic.
This fact is essential: a prescribed 2-adic valuation for an unrestricted
rational number would not exclude an arbitrarily large odd denominator.

Suppose $v_2(\alpha)=-s$, $v_2(\gamma)\ge-s+1$, and $s\ge1$.
In $4\alpha'=-3\alpha-2\gamma+K$, the three valuation bounds are

```math
-s,\qquad \ge-s+2,\qquad \ge0.
```

The first is uniquely smallest, so $v_2(\alpha')=-s-2$.
In $4\gamma'=2\alpha-4\gamma+2J$, the bounds are

```math
1-s,\qquad \ge3-s,\qquad \ge1.
```

The first is again uniquely smallest, including the boundary case
$s=1$. Thus $v_2(\gamma')=-s-1$. Vanishing integer carry terms can
be assigned infinite valuation and cause no exception.

Starting with $s_0=1$ or 2, induction gives
$s=s_0+2d$ at depth $d$. Since these are dyadic rationals in reduced
form, a slope with valuation $-s$ has denominator exactly $2^s$ and
an odd, nonzero integer numerator. Its ordinary absolute value is
therefore at least $2^{-s}$. The conversion from valuation to an
Archimedean lower bound is valid.

At an odd center, $-\alpha$ has uniquely smallest valuation in
$`4\gamma-\alpha-2e_R-h_R`$. At an even center, $\alpha'$ has uniquely
smallest valuation in $`\alpha'-\alpha-h'_L+h_R`$. Their exact
denominator exponents are respectively $s$ and $s+2$.
Consequently neither center equation degenerates into a base-independent
identity along a nonzero-class path.

## 3. Intercept estimates and the two center parities

The initial squared norms are $4,6,1$, all strictly below $25/4$.
The independent enumeration of all eight translation bits reproduces

```math
\max Q(C/4,D/4)=40<169/4,\qquad
  \max|C/4+h_L-h'_R|=4.
```

Allowing infeasible assignments only enlarges these maxima. The resulting
strict intercept norm bound is

```math
\|(\beta_d,\delta_d)\|_Q<(5+13d)/2.
```

Strictness is already present at depth zero and remains valid for every
finite number of inward edges.

For odd width $n=2d+1$, the center intercept is
$`4\delta_d-\beta_d+2e_L+h_L`$. The dual norm identity bounds its
absolute value by $`2\|v_d\|_Q+3<13d+8`$. With denominator exponent
at most $2+2d$,

```math
b<2^{2+2d}(13d+8)=(13n+3)2^n.
```

For even width $n=2m$, the final accepting edge leaves a source at
depth $d=m-1$. The center intercept is

```math
-7\beta_d/4-\delta_d/2+C/4+h_L-h'_R.
```

Its absolute value is at most $`\|v_d\|_Q+4<13m/2`$. The final
center slope uses the next state's exponent $s_0+2m$, not the source
exponent $s_0+2m-2$. Consequently

```math
b<2^{2+2m}(13m/2)=13n2^n.
```

The source-depth indexing, next-state denominator, and strict
inequalities are consistent. Dropping additional digit and carry
acceptance constraints only weakens this necessary exclusion, so it
cannot invalidate the bound.

The stated versions retaining square roots also follow from
$`\|v_d\|_Q\le\sqrt6+d\sqrt{40}`$; their non-strict inequality is
appropriate. The executable API uses the simpler strict integer bound
and introduces no floating-point rounding.

## 4. Zero-class padding

The exceptional zero class has $p=0,t=b-1$ and carries

~~~text
(c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R)
= (0,1,1,0,0,1,1,0).
~~~

Its odd center fails because $`c_L\ne c_R`$. The outer carry equations
force $`h'_L=1,h'_R=0`$, so none of its outgoing edges can satisfy the
even-center condition $`h'_L=h'_R`$.

Its legal successors are precisely the four initial classes. Their
digit-coordinate pairs are

```math
(0,b-1),\quad (b/2,b-1),\quad
((b+2)/4,(b-2)/2),\quad ((b+2)/4,b/2).
```

All four edges emit high digit $b-1$, while the current initial low
digit is zero. Removing that outer pair therefore gives the same base
and the successor as a valid initial state of a core two digits
shorter. An accepted word cannot stay in the zero class through its
center, so a finite zero-class prefix leaves a nonempty core beginning
in one of the three nonzero classes.

This justifies using $n_0=n-2j\ge1$ after removing $j$ initial
padding steps. The strict bound function increases at every positive
integer width. In fact, its successive differences are

```math
B(n+1)-B(n)=
\begin{cases}
(13n+23)2^n,&n\text{ odd},\\
(13n+32)2^n,&n\text{ even}.
\end{cases}
```

Both are positive. Hence the unpadded bound also holds at the original
width, and a bound for width $N$ also excludes bases for every width
at most $N$. The review additionally checked the zero-class successor
and center statements against the independent carry oracle at all
65 bases $2,6,\ldots,258$; these samples audit the formulas rather
than prove their all-base scope.

## 5. Integer API boundaries and scope

For every $n\ge1$, $B(n)$ is divisible by four. Therefore among bases
congruent to two modulo four, the strict inequality $`b<B(n)`$ is
equivalent to $b\le B(n)-2$. The library's subtraction of two is
correct, including $n=1$.

The inverse function uses a monotone integer binary search. Its upper
bracket is the base's bit length; at that width, the power of two alone
already exceeds the base, so a valid bracket always exists. The review
checked both adjacent residue-compatible boundaries
$B(n)-2$ and $B(n)+2$ for all widths 1 through 1024, plus incompatible
residue controls. The returned widths remain necessary lower bounds,
not claimed minimal accepting widths. For example, returning 1 for
base 2 does not assert that a width-one core exists.

The asymptotic consequence
$`n\ge\log_2 b-\log_2\log_2 b-O(1)`$ is also valid. If
$n\ge\log_2 b$ it is immediate; otherwise use $`\log_2 n\le \log_2\log_2 b`$ in the logarithm of the explicit bound.

## 6. Review artifacts

The separate
[review script](../scripts/review_core_base_bounds.py) and
[saved review](../results/core_base_bound_review.json) retain the exact
source hashes. The script checks two unrestricted affine polynomial
identities, three quadratic identities, all 256 translation assignments,
65 zero-class sample bases, 1024 integer width bounds, and 2048 inverse
boundary cases. It asserts that its reviewed source hashes remain
unchanged throughout execution.

~~~sh
python3 scripts/review_core_base_bounds.py
~~~

This is an independent conceptual and code review with exact algebra
controls, not proof-assistant certification. The all-width conclusion
rests on the induction and inequalities above together with the inherited
complete carry description and congruence theorem.
