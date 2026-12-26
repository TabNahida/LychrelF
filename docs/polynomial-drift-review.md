# Independent review of polynomial reversal and constant drift

**English** · [简体中文](polynomial-drift-review.zh-CN.md) · [Topic index](topics.md)

This review concerns `lychrelf/polynomial_orbits.py` and
[the arbitrary-degree derivation](multi-front-coefficient-orbits.md).
The block-reversal formula, normalization, fixed common domain, and scaled
return test agree with an independent reading of their arithmetic. No
correctness defect was identified. The sign argument below proves a
further obstruction to scaled polynomial recurrence. No novelty claim is
made, and the obstruction does not prove termination at a palindrome.

## 1. Precise drift statement

Let $`P(q)=\sum_{i=0}^d a_iq^i`$, $d\ge1$, with positive $a_d$ and
integral coefficients. Let $C=a_0$. Define $s(P)$ to be the sign of the
highest-power nonzero coefficient **below** $a_d$, including $C$; set
$s(P)=0$ when all those coefficients are zero. Define two regions:

```math
\mathcal C_+=\{P:C\ge0,\ s(P)\ge0\},\qquad
\mathcal C_-=\{P:C<0,\ s(P)<0\}.
```

Every exact reverse-and-add polynomial successor preserves either region
once entered. Within $\mathcal C_+$ the constant coefficient increases
strictly at every step, and within $\mathcal C_-$ it decreases strictly.
The statement includes supported rational coefficients after normalization
by $q=b^tQ$: this preserves all coefficient signs and leaves $C$ unchanged.

Therefore no two phases after entry into either region can satisfy
$`P_j(q)=P_i(b^gq)`$ for an integer $`g>0`$. More generally this rules out
any equality under a positive parameter scaling, since scaling never
changes a constant coefficient. A finite prefix before entry does not
evade the obstruction: an earlier phase outside the region remains outside
under scaling, and an earlier phase inside is distinguished by strict
constant drift.

## 2. The highest lower coefficient determines the top borrow

For integral coefficients use the existing definitions

```math
D_i=a_i-e_i,\qquad e_0=0,\qquad e_{i+1}=[D_i<0].
```

A nonzero integral $`a_i>0`$ resets the outgoing borrow to zero, regardless
of the incoming bit. A negative $a_i$ sets it to one. A zero coefficient
passes the incoming borrow unchanged. Thus if $a_j$ is the highest-power
nonzero coefficient below $a_d$, its sign determines $e_d$:

```math
e_d=[s(P)<0].
```

If all lower coefficients vanish, every borrow is zero. This argument
uses integrality; for rational coefficients it is applied only after the
documented common-origin normalization. If $a_d=1$ and $e_d=1$, the
extra normalization shift supplies a positive high block
$`H=a_d-e_d\ge1`$ without changing the sign conditions.

## 3. The reversed lower vector has a prescribed sign

Write $h=\mathrm{len}_b(H)$ and use the exact reversal coefficients

```math
r_{d-i}=b^h(\sigma_b(a_i-e_i)-e_i)\quad(1\le i<d),\qquad
r_0=R_b(H)-b^he_d.
```

The leading reversal coefficient is nonnegative. The argument concerns
the lower coefficient vector in decreasing-power, or lexicographic, order.

If $C\ge0$, then $e_1=0$. While $`a_1,a_2,\ldots`$ vanish, the borrows
remain zero and the corresponding $`r_{d-1},r_{d-2},\ldots`$ vanish.
At the first nonzero $a_i$, the coefficient is $`b^h\sigma_b(a_i)>0`$.
This is positive for **either sign** of nonzero $a_i$: positive arguments
have $`0<\rho_b(a_i)<1`$, while negative arguments have
$`0<1-\rho_b(-a_i-1)\le1`$. If no such nonconstant lower coefficient
exists, the constant $`r_0=R_b(H)>0`$ ends the scan. Consequently the
reversed lower vector is lexicographically positive whenever $P$ lies
in $\mathcal C_+$.

If $`C<0`$, then $e_1=1$. While the subsequent $a_i$ vanish, the adjusted
value is $-1$, whose $\sigma_b$ value is one. Thus the corresponding
reversal coefficient is zero and the borrow remains one. At the first
nonzero $a_i$, the coefficient is

```math
b^h(\sigma_b(a_i-1)-1)<0.
```

For $`a_i>0`$, the argument is nonnegative and its $\sigma_b$ value is
strictly less than one. For $`a_i<0`$, the argument is at most $-2$ and
its $\sigma_b$ value is again strictly less than one. If all nonconstant
lower coefficients vanish, $`r_0=R_b(H)-b^h<0`$ ends the scan. Thus the
reversed lower vector is lexicographically negative in $\mathcal C_-$.

This covers $d=1$ too: then there is no intermediate scan and the constant
is the only lower coefficient.

## 4. Preservation and strict drift

The sum of a lexicographically nonnegative vector and a lexicographically
positive vector is lexicographically positive. The sum of two
lexicographically negative vectors is lexicographically negative. Applying
these facts to the original and reversed lower vectors proves the required
sign condition for the successor.

In $\mathcal C_+$, Section 2 gives $e_d=0$, so

```math
C'=C+R_b(H)>C\ge0.
```

In $\mathcal C_-$, it gives $e_d=1$, so

```math
C'=C+R_b(H)-b^h<C<0.
```

The inequalities use $`1\le R_b(H)<b^h`$ for the positive canonical
$h$-digit integer $H$. Positive coefficient rescaling during normalization
preserves membership and leaves the constant unchanged. Induction proves
the theorem for arbitrarily many exact symbolic steps; no uniform bound
on their number or on their individual parameter origins is needed for
the nonreturn statement.

The theorem concerns scaled polynomial identities. It does not require,
or imply, a common parameter bound supporting an unclosed infinite numeric
orbit. In particular, strict drift is **not** a Lychrel proof.

## 5. Consequence for equal outer extreme-digit runs

Consider a canonical fixed prefix followed by growing extreme-digit runs,
fixed finite connectors, and a fixed suffix. Suppose each run length is
a positive integer multiple of $k$ and every growing digit is either zero
or $b-1$. The value is an integer polynomial in $q=b^k$.

If the first growing run consists of zeros, subtracting the leading term
leaves the value of the following lower word, which is nonnegative for
every admissible $k$. Its highest nonzero polynomial coefficient is
therefore positive, or the residual is identically zero: $s(P)\ge0$.
If the first growing run consists of maximum digits, the usual geometric
sum raises the leading fixed prefix by one, and subtracting that leading
term leaves a strictly negative residual. The following lower word has
value smaller than the subtracted place value. Thus $`s(P)<0`$.

Let the suffix have width $t$ and value $z$, $`0\le z<b^t`$. The last
growing zero run gives $C=z\ge0$; the last growing maximum-digit run
gives $`C=z-b^t<0`$. Empty suffixes are included with $t=0,z=0$.

Therefore, if the first and last growing runs use the **same** extreme
digit, the polynomial lies in one of the two drift regions. This excludes
scaled returns for all such templates, even with arbitrary fixed connector
words, arbitrary intervening extreme-digit runs, and unequal positive
integer run slopes. In particular every alternating three-run template
in the current experiment is excluded at every base. It does not exclude
opposite outer extremes or growing repeated words outside the supported
polynomial coefficient class.

## 6. Independent finite evidence

Run

```bash
python3 scripts/validate_polynomial_drift_independently.py
python3 -m unittest tests.test_polynomial_orbits
```

The audit uses the public reversal API, independently evaluates each
polynomial at three domain parameters, and compares its claimed reversal
with ordinary integer digit reversal. It checks a complete integral grid
over bases 2 through 12, degrees 1 through 4, leading coefficients 1, 2,
and 7, and every lower coefficient in $`\{-2,-1,0,1,2\}`$. An additional
300 deterministically sampled supported rational polynomials cover degrees
through eight and bases through 36. Every case lying in either drift
region is checked for region preservation, the reversal's lower sign,
and strict constant motion. The existing eight polynomial tests also pass.

Exact counts and the reviewed source digest are in
[`results/polynomial_drift_independent_validation.json`](../results/polynomial_drift_independent_validation.json).
These finite checks support the implementation review; Sections 1--5
supply the parameter-, degree-, and base-independent reasoning.
