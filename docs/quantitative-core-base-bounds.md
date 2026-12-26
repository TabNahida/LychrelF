# An explicit all-width upper bound on the accepting base

**English** · [简体中文](quantitative-core-base-bounds.zh-CN.md) · [Topic index](topics.md)

The earlier symbolic argument proved that only finitely many bases can
admit an exact returning core of a fixed bounded width. Combining its
dyadic noncancellation with a quantitative estimate on the intercepts
now gives an explicit bound, without enumerating carry paths.

**Theorem.** If a width-$`n`$ core, with $n\ge1$, satisfies the four
width-valid half-step equations for $\Phi^2(W)=(b-1)W0$, then

```math
\boxed{b<\begin{cases}(13n+3)2^n,&n\text{ odd},\\
                       13n2^n,&n\text{ even}.
       \end{cases}} \qquad\text{(1)}
```

The known congruence restriction also requires $b\equiv2\pmod4$.
Consequently the largest base not excluded by these two necessary
conditions is the integer on the applicable right side of (1), minus
two. Equality with that integer does not assert existence.

This theorem concerns the specified exact four-half-step core
architecture. It does not bound arbitrary Lychrel seeds, exclude other
return periods or shells, or produce infinitely many accepting bases.
No mathematical novelty is asserted.

## 1. Affine coordinates along a fixed carry path

Use the folded state and conventions from
[the symbolic base classification](parametric-core-base-classification.md).
The two digit coordinates are affine functions of the base:

```math
p=\alpha b+\beta,\qquad t=\gamma b+\delta.
```

For every choice of old and new carry bits, their update is

```math
\binom{p'}{t'}=A\binom p t+
  \frac b4\binom K{2J}+\frac14\binom CD,
\qquad A=\frac14\begin{pmatrix}-3&-2\\2&-4\end{pmatrix}, \qquad\text{(2)}
```

where

```math
\begin{aligned}
K&=-3h'_L+4h_R+2c'_L+2c_R+2d'_L+e'_L+e_R,\\
J&=h'_L+2d'_L-2d_R+e'_L+e_R,\\
C&=3h_L-4h'_R-2c_L-2c'_R-2d_L-e_L-e'_R,\\
D&=-2h_L-4d_L+4d'_R-2e_L-2e'_R.
\end{aligned} \qquad\text{(3)}
```

All coefficients are dyadic rationals. This is stronger than merely
knowing their 2-adic valuations: no odd denominator can make a nonzero
coefficient smaller than the reciprocal of its power-of-two denominator.

The nonzero initial classes have the following coefficients:

| Class | $(\alpha,\gamma)$ | $(\beta,\delta)$ | $s_0$ |
| --- | --- | --- | ---: |
| $P$ | $(1/2,1)$ | $(0,-1)$ | 1 |
| $Q_0$ | $(1/4,1/2)$ | $(1/2,-1)$ | 2 |
| $Q_1$ | $(1/4,1/2)$ | $(1/2,0)$ | 2 |

Here $`v_2(\alpha)=-s_0`$ and $`v_2(\gamma)\ge-s_0+1`$.
The zero initial class has no center acceptance and its outgoing
transitions return to the initial classes. Initial zero-class steps
only insert outer $(b-1,0)$ pairs. They can therefore be removed first;
Section 5 restores their widths.

## 2. A strict linear bound on the intercept norm

Put

```math
Q(x,y)=4x^2-2xy+4y^2,\qquad \|v\|_Q=\sqrt{Q(v)}.
```

The associated symmetric matrix has eigenvalues 3 and 5, so this is a
norm and its triangle inequality applies. Direct coefficient comparison
gives $Q(Av)=Q(v)$. For the intercept vector
$`v_d=(\beta_d,\delta_d)`$ after $d$ inward edges, (2) becomes

```math
v_{d+1}=Av_d+(C_d,D_d)/4. \qquad\text{(4)}
```

This is an affine recurrence. Its full quadratic value is not claimed
to be invariant; only the linear part is an isometry.

The eight independent bits in $C,D$ give exactly 256 possibilities.
Enumerating them using the explicit integer expressions (3) gives

```math
\max Q(C/4,D/4)=40,\qquad
\max|C/4+h_L-h'_R|=4. \qquad\text{(5)}
```

These maxima allow all bit assignments, including infeasible transitions,
so they are valid upper bounds on every legal carry path. The complete
finite certificate retains all 256 rows. A compact audit table is:

| $h_L$ | $h'_R$ | Maximum $Q(C/4,D/4)$ over the other six bits | Maximum $`\lvert C/4+h_L-h'_R\rvert`$ |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 24 | 2 |
| 0 | 1 | 40 | 4 |
| 1 | 0 | 25 | $7/4$ |
| 1 | 1 | 34 | $9/4$ |

For example, the first maximum is attained at $C=-12,D=-8$.
The second bound can also be read immediately from

```math
C/4+h_L-h'_R
=(7h_L-8h'_R-2c_L-2c'_R-2d_L-e_L-e'_R)/4,
```

whose range is $`[-4,7/4]`$.

The initial $Q$ values are respectively $4,6,1$, so every initial
norm is strictly below $5/2$. Equation (5) bounds each translation
norm by $`\sqrt{40}<13/2`$. The triangle inequality and (4) give

```math
\boxed{\|v_d\|_Q<\frac{5+13d}{2}.} \qquad\text{(6)}
```

The strictness already holds at $d=0$ and is preserved under addition.
This is the quantitative step missing from the earlier finite estimate.

## 3. The center coefficient cannot become arbitrarily small

Suppose at depth $d$ that

```math
v_2(\alpha)=-s,\qquad v_2(\gamma)\ge-s+1,\qquad s\ge1.
```

In $4\alpha'=-3\alpha-2\gamma+K$, the first term has strictly
smaller valuation than the other two. In
$4\gamma'=2\alpha-4\gamma+2J$, the first term again has uniquely
smallest valuation, also when $s=1$. Therefore

```math
v_2(\alpha')=-s-2,\qquad v_2(\gamma')=-s-1.
```

Induction gives $s=s_0+2d$. Every relevant center coefficient below
has an exact denominator $2^s$ or $2^{s+2}$, with odd nonzero numerator.
Its ordinary absolute value is at least the reciprocal denominator.
The conclusion uses both dyadic rationality and valuation; a valuation
statement alone would not control an additional odd denominator.

### Odd width

After $d$ edges the unpadded width is $n=2d+1$. The center equality is

```math
4t-p+2e_L+h_L-b(2e_R+h_R)=0.
```

Write it as $ab+c=0$, where

```math
a=4\gamma-\alpha-2e_R-h_R,\qquad
c=4\delta-\beta+2e_L+h_L. \qquad\text{(7)}
```

The term $-\alpha$ has uniquely least valuation in $a$, hence
$`|a|\ge2^{-(s_0+2d)}`$. The exact quadratic identity

```math
Q(\beta,\delta)-(4\delta-\beta)^2/4=15\beta^2/4
```

implies $`|4\delta-\beta|\le2\|v_d\|_Q`$. Since
$`0\le2e_L+h_L\le3`$, (6) gives

```math
|c|<13d+8.
```

At an accepting positive base, $`b=|c/a|`$. Since $s_0\le2$,

```math
b<2^{2+2d}(13d+8)=(13n+3)2^n. \qquad\text{(8)}
```

### Even width

An unpadded core of width $n=2m$ accepts on its $m$-th edge. Put
$d=m-1$ for the depth of the source of that last edge. Its center
equation is $p'=\bar x$, with
$`\bar x=p-h_L+bh'_L+h'_R-bh_R`$. Thus

```math
a=\alpha'-\alpha-h'_L+h_R,\qquad
c=\beta'-\beta+h_L-h'_R. \qquad\text{(9)}
```

The term $\alpha'$ has uniquely least valuation, so
$`|a|\ge2^{-(s_0+2m)}`$. On the intercepts, (4) rewrites (9) as

```math
c=-7\beta/4-\delta/2+C/4+h_L-h'_R.
```

The second exact dual identity is

```math
Q(\beta,\delta)-(-7\beta/4-\delta/2)^2
=15(\beta-2\delta)^2/16.
```

Using (5)--(6),

```math
|c|\le\|v_d\|_Q+4<\frac{13(d+1)}2=\frac{13m}2.
```

Therefore

```math
b<2^{2+2m}\frac{13m}2=13n2^n. \qquad\text{(10)}
```

No center carry equality or digit inequality was dropped in a way that
could invalidate this exclusion: ignoring extra acceptance conditions
only enlarges the class being bounded.

## 4. A slightly sharper real-valued version

Keeping the square roots rather than the convenient rational majorants
gives, for an unpadded width $n$,

```math
\begin{aligned}
b&\le2^{n+1}\bigl(2\sqrt6+(n-1)\sqrt{40}+3\bigr),
&&n\text{ odd},\\
b&\le2^{n+2}\bigl(\sqrt6+(n/2-1)\sqrt{40}+4\bigr),
&&n\text{ even}.
\end{aligned}
```

The integer implementation deliberately uses the simpler strict bounds
(8)--(10), avoiding any floating-point rounding in an exclusion.

## 5. Padding, bounded-width classification, and inverse bounds

If the accepted path starts with $j$ zero-class steps, remove them.
The remaining returning core has width $n_0=n-2j\ge1$ and begins
in $P,Q_0$, or $Q_1$. The preceding proof applies at width $n_0$.
Each right side of (1) increases with $n$, including across a parity
change; in particular it increases along a fixed parity. Hence the
bound for $n_0$ implies (1) for the original width $n$.

The same monotonicity bounds all accepting bases at widths at most $N$
by the single explicit limit for $N$. Selected values are:

| Width limit $N$ | Largest base not excluded by size and $b=2\pmod4$ |
| ---: | ---: |
| 2 | 102 |
| 3 | 334 |
| 5 | 2,174 |
| 8 | 26,622 |
| 11 | 299,006 |
| 12 | 638,974 |
| 15 | 6,488,062 |

These are conservative bounds, not attained maxima. For example, the
separate exact classification through width eleven contains only
$2,26,50,146,482,1286,34706$; its largest accepted base is much smaller
than the bound above.

Inverting the integer bound gives a necessary core width by binary
search. Conditional on acceptance, bases $10^6+2$, $10^{12}+2$,
$2^{64}+2$, and $2^{256}+2$ require widths at least 13, 32, 55,
and 245 respectively. They are examples of exclusions of shorter cores,
not claimed accepting bases. Asymptotically the theorem implies
$`n\ge\log_2 b-\log_2\log_2 b-O(1)`$.

## 6. Reproduction and independent checks

The [integer bounds library](../lychrelf/core_base_bounds.py) supplies
the strict bound, the largest possible residue-compatible base below
it, and the inverse necessary-width calculation. Passing these checks
never establishes existence.

The [certificate generator](../scripts/certify_core_base_bounds.py)
stores all 256 carry-translation assignments and their exact rational
norms and center offsets. It checks three quadratic identities and
replays every symbolic coefficient of all 65 saved accepting paths
through width eleven. Every leading zero-class prefix, exact dyadic
denominator, intercept bound, and final center equation is checked.
All 71 saved returning cores also pass exact four-half-step arithmetic
and the necessary size bound.

The [certificate](../results/quantitative_core_base_bounds.json) and
[independent audit](../results/quantitative_core_base_bound_validation.json)
retain source bindings. The [independent validator](../scripts/validate_core_base_bounds.py)
recomputes the translation constants, quadratic coefficients, saved
symbolic paths, and integer return equations without using the bound
library or generator.

```bash
python3 scripts/certify_core_base_bounds.py
python3 scripts/validate_core_base_bounds.py
python3 -m unittest tests.test_core_base_bounds -v
```

The earlier [finite exploratory estimate](../results/core_context_exploration.json)
remains unchanged: it correctly recorded that the quantitative theorem
had not yet been completed at that checkpoint. Equations (6)--(10)
supply the missing intercept and center-denominator argument here.
