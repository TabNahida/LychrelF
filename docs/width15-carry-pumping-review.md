# Independent review of the width-fifteen carry-pumping reductions

No conceptual defect was found in the all-repetition norm argument,
the two recurrence reductions, or their stated quantifiers in
[the reviewed note](width15-carry-pumping.md). All six owner files remain
unchanged. The companion JSON binds those files and this review by SHA-256.

## 1. Norm arguments apply to every repetition count

For a fixed self-loop, the affine translation is constant. Subtracting
its unique fixed point gives the exact map `z -> A z`. Direct rational
matrix multiplication verifies both `A^T Q A = Q` and
`A Q^{-1} A^T = Q^{-1}`. The matrix Q is positive definite: its leading
principal minors are 4 and 15. Thus Cauchy--Schwarz in this quadratic
form gives the stated necessary center inequality for every nonnegative
number of loops, regardless of whether the intervening digits are legal.
Removing those legality constraints only enlarges the possible set, so
the inequality is a sound exclusion tool but not an acceptance test.

The review controls independently recover all 25 fixed points and
suffix center functionals from the carry equations, reconstruct their
norm polynomials, and check each finite upper bound by positivity and
increasing derivative at the first excluded integer. Each bounded base
progression retains only base two. The two divisor orientations both
give `32 K^2 = 8 c^2 + 45 c + 75`, hence a difference of squares equal
to 375. Since `c=b-1 >= 1`, both factors formed with `abs(32 K)` are
positive; their difference bounds `16b+29` by 187, giving `b <= 9`.
There is no sign assumption on K and no missing negative-factor case.

The resulting base restriction alone does not exclude positive loops.
The separate checked prefix failures at base two, together with exact
checks before the first failure, supply that final step. The review
does not replace the frozen validator's full template replay.

## 2. The base-51326 Wronskian and norm are all-index identities

The denominator-cleared affine operator is annihilated by
`(X-4)(X^2+7X+16)`. Its retained center functional annihilates the
`X-4` component, so the numerator sequences obey the stated homogeneous
second-order recurrence at every index. This is an operator identity,
not an extrapolation from the 33 saved terms.

The recurrence transfer has determinant 16. Therefore its two-sequence
Wronskian multiplies by 16 at every step, with the displayed nonzero
initial value. If the center yields an integer base then `C_n | D_n`,
so `C_n` divides that Wronskian. Since `C_n = 7 mod 8`, all powers of
two can be removed, leaving `C_n | 5555`.

The quadratic identity
`N(y,-7y-16x)=16 N(x,y)`, where `N(x,y)=16x^2+7xy+y^2`, proves the
scaled norm formula for all indices. Its initial value is a nonsquare
modulo 101. A hypothetical `101 | C_n` would make the left side a
square while the right side stays a nonzero nonsquare. This excludes
101 uniformly and leaves precisely `C_n in {-1,55}` among the signed
divisors allowed by the mod-eight congruence.

The argument neither bounds n nor solves those two target equations.
A target value would still need integral positive even base, complete
digit and carry legality, and the retained suffix. The document states
these limits correctly.

## 3. The base-27026 conic and divisor reduction are exact

Here the suffix line misses the fixed point. The additional root four
must remain in the numerator recurrence; the cubic operator identity
confirms that the stated third-order recurrence is the correct one.

The initial centered coefficient matrix is invertible. Applying its
exact inverse to `(C_n+3264E,D_n-11664E)`, with `E=4^n`, recovers the
scaled dual row. The dual norm is invariant, and its expansion gives
all six displayed conic coefficients. This establishes the conic for
every n from an identity of quadratic forms. Checking sample points
alone would not suffice.

For an integer center base, reduction of that conic modulo the odd
nonzero `C_n` removes every term except `1758438400 E^2`. Coprimality
with E leaves `C_n | 25*149*461`. The normalized dual row modulo 149
returns to its initial state after 25 transitions without a zero
normalized C residue. Determinism and the closing equality make this
a complete periodic proof at all indices; it is not merely a finite
prefix observation.

If 25 divided `C_n`, it would also divide `D_n`. The conic's first
three terms would be divisible by 625, its next two by 125, and its
last term would have exact 5-adic valuation two. Reduction modulo 125
is therefore a contradiction. The remaining signed divisor and
mod-eight restrictions give exactly `C_n in {-1,-2305}`. Once again,
the target equations are necessary conditions, not solved equations.

## 4. Scope and executable controls

The 245,307 all-repetition conclusions concern one chosen simple cycle
repeated at one fixed point of a retained path, followed by its original
suffix. A failed prefix excludes every longer repetition because each
contains that same prefix. An actual numeric-state loop accepts again
in its original base, and the fixed-path rigidity theorem excludes a
second base for each repeated path. Neither argument classifies arbitrary
mixed or nested excursions in the branching graph.

The remaining 15 templates are explicitly unresolved beyond 32 loops.
The finite term checks and the exact target reductions are not promoted
to an all-repetition exclusion. No additional Lychrel family is claimed.

Run the focused review controls with:

```bash
python3 scripts/review_width15_carry_pumping.py
```

The script imports no producer or existing validator arithmetic. It
checks 25 norm certificates, the two all-index operator identities,
Wronskian and norm algebra, both 33-term controls, the six conic
coefficients, and the complete 25-state modular orbit. The separate
frozen validator remains responsible for replaying all 245,322
templates and their exact edge domains.
