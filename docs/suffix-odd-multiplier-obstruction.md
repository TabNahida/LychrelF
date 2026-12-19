# Why unshifted rational Lucas multipliers add no seven-edge exclusions

## Result and scope

The natural next factorization route after the
[split-column theorem](suffix-split-index-bounds.md) is to divide a Lucas
index by an odd multiplier and factor the resulting scalar polynomial.
For canonical suffix lengths **2 through 8**, every nonzero rational root
in this entire unshifted family is redundant: it either belongs to a
square-discriminant column or concerns indices already excluded modulo
three. The multipliers and rational denominators are bounded by proof;
this is not a finite search extrapolated to larger multipliers.

At seven edges the complete list has 44 multiplier/root records. Of these,
34 belong to columns already covered by the split theorem. The remaining
10 concern nonsplit columns containing 353,578 supported forms, but only
at their already forbidden index residue modulo three. **No additional
form is excluded for all indices.** The 204,058,308 nonsplit supported
forms left by the previous checkpoint remain unresolved.

The result classifies rational **linear factors of the unshifted scalar
odd-multiplication polynomials**. It does not classify their higher-degree
factors, shifted-index substitutions, all algebraic factorizations, or
all possible recurrence arguments. A separate calculation below also
rules out a new factor at the first unshifted doubling substitution.

This is useful negative information: the apparently promising cubic
factorization supplies a genuine index bound, but its seven-edge cases
cannot advance the arithmetic classification. The first nonsplit quintic
possibilities occur at length nine; they are recorded as algebraic leads,
without an assertion about their support or digit feasibility.

## 1. Normalization and the multiplication polynomial

Retain the canonical notation

```text
L=4^k, j=d+(2a+8c)/15=4r,
U0=0, U1=1, U_(s+2)=U_(s+1)-4U_s.
```

The exact numerators from the split-column note are

```text
C_n=-U_J+64r*4^n, J=2n+2k+4 [odd],
C_n= U_J+64r*4^n, J=2n+2k+3 [even].
```

Consider a positive odd multiplier ell>=3 on its precise index
progression `J=ell*m`. Put `z=U_m/2^m`. There is an integer polynomial
P_ell such that

```text
U_(ell*m)=2^(ell*m)*P_ell(z),
P1(z)=z,
P3(z)=3z-15z^3,
P_(ell+2)(z)=(2-15z^2)*P_ell(z)-P_(ell-2)(z).
```

For example,

```text
P5(z)=5z-75z^3+225z^5,
P7(z)=7z-210z^3+1575z^5-3375z^7.
```

To prove the identities, use
`V_m=2U_(m+1)-U_m` and `V_m^2+15U_m^2=4^(m+1)`.
The two normalized roots `(V_m +/- sqrt(-15)*U_m)/(2*2^m)` have
product one. The usual odd-power recurrence gives the displayed formula.
Equivalently, direct binomial expansion gives, for odd ell,

```text
P_ell(z) = 2^(1-ell) * sum over odd i from 1 to ell of
  binomial(ell,i)*(-15)^((i-1)/2)*z^i*(4-15z^2)^((ell-i)/2).
```

The independent verifier uses this expansion, not the producer's
polynomial recurrence.

A rational linear factor at z=q therefore requires

```text
r=(L/4)*P_ell(q)  [odd],
r=-(L/8)*P_ell(q) [even].                         (1)
```

The zero root gives r=0, already a central split column for every ell.
The remaining discussion classifies every nonzero rational q satisfying
(1) with integral r in the nonpositive norm band.

## 2. Why only finitely many multipliers and roots need examination

Write ell=2s+1. Induction in the polynomial recurrence proves:

* P_ell is odd, of degree ell and leading coefficient `(-15)^s`.
* The coefficient of `z^(2i+1)` is divisible by `15^i`.
* The linear coefficient is ell.

Suppose a reduced rational q has a denominator divisible by an odd prime
p to exponent h>=1. For p other than 3 and 5, the leading term has
p-adic valuation `-ell*h`, strictly below every other term. For p=3 or
5, its valuation is `s-ell*h`; a term of degree `2i+1`, with i<s, has
valuation at least `i-(2i+1)*h`. The difference from the leading
valuation is at least `(s-i)*(2h-1)>0`. Thus the leading term is again
unique of least valuation, and that valuation is negative. It cannot
cancel. But (1) makes P_ell(q) a dyadic rational. This contradiction
proves that **the denominator of q is a power of two**.

Write `q=p/2^h`, with h>=1 and p odd. The leading coefficient is odd,
so the same unique-lowest-valuation argument at two gives

```text
v2(P_ell(q))=-ell*h,
ell*h <= 2k-2 [odd],
ell*h <= 2k-3 [even].                             (2)
```

The possible numerator is bounded too. The identity

```text
P_ell(z)=(2/sqrt(15))*(-1)^s*T_ell(sqrt(15)*z/2)
```

follows from the same recurrence, where T_ell is the Chebyshev polynomial.
For real |x|>1, its elementary expression
`T_ell(x)=(t^ell+t^(-ell))/2`, with `t=x+sqrt(x^2-1)` for x>1,
proves |T_ell(x)|>1. Oddness covers x<-1. The nonpositive norm band is

```text
Delta=L^2-60r^2 >=0 [odd],
Delta=L^2-240r^2>=0 [even].
```

By (1), this gives `|P_ell(q)|<=2/sqrt(15)`. Therefore
`|q|<=2/sqrt(15)`; equality is irrational and cannot occur for rational
q. In particular no nonzero integer q is possible. Every noncentral
root has h>=1 and

```text
15p^2 < 4*2^(2h).                                 (3)
```

Equations (2)--(3) are a complete finite enumeration prescription.
At k=7 the budgets are 12 and 11, so no odd multiplier greater than
11 can have a noncentral rational root. A larger multiplier is excluded
algebraically, without constructing its polynomial or setting a cap.

## 3. The small denominators necessarily give split columns

For h=1 or 2, (3) allows only `q=+/-1/2` or `q=+/-1/4`.
In both cases `4-15q^2` is a rational square: respectively 1/4 or 49/16.
Choose rational v with `v^2+15q^2=4` and raise
`(v+sqrt(-15)*q)/2` to the odd power ell. Its two rational coordinates
give a rational G with

```text
G^2+15*P_ell(q)^2=4.
```

Substitution of (1) proves `Delta=(L*G/2)^2`. Delta is an integer;
an integer that is a rational square is an integer square. Hence every
such root is already in a rationally split column.

For k<=8, a nonsplit root would require h>=3. Inequality (2) then
forces ell=3, since the largest odd budget is 14 and `5*3>14`.
For ell=3, equation (1) becomes

```text
r=3L*p*(2^(2h)-5p^2)/(4*2^(3h))   [odd],
r=3L*p*(5p^2-2^(2h))/(8*2^(3h))   [even].          (4)
```

Integral r in (4) is divisible by three. The index condition `3|J`
also implies `3|U_J`: reducing the Lucas recurrence modulo three
gives the period `0,1,1,0,2,2`. Consequently `3|C_n` on the entire
index progression where this cubic factorization applies.

The frozen primitive conic theorem gives the necessary divisibility

```text
C_n divides 25*odd_part(abs(Q)),
Q=12r^2-27rw+18w^2-A_k,
A_k=8*16^(k-2) [odd], 2*16^(k-2) [even].
```

Here `Q=1 mod3`, so the right side is not divisible by three. Every
such cubic progression is already impossible. Together with the
small-denominator argument, this proves the full redundancy theorem
for all k from 2 through 8.

At k=7 the nonsplit cubic roots are exactly:

| Parity | r values | Applicable n |
| --- | --- | --- |
| Odd | `+/-{753,1416,1899,1965}` | `n=0 mod3` |
| Even | `+/-708` | `n=2 mod3` |

There are 318,051 odd and 35,527 even supported forms in those ten
columns. These numbers count affected columns, not newly excluded
forms. The certificate records every rational root and its exact support
column count. It also checks the corresponding forbidden residue using
the original C,D recurrence: C is zero and D is one modulo three.

## 4. The promising cubic bound and why it was discarded here

The cubic route initially appeared to extend the split-column theorem
to nonsquare discriminants. It does give an elementary growth bound.
Write `q=p/d`, d=2^h, on a cubic progression `J=3m`, and set
`H=2^(m-h)` and `A=U_m`. Inequality (2) and the canonical phase ensure
m>h for every nonnegative n on the progression, so H is integral.
Equation (4) gives the exact factorization

```text
C_n= X*Y [odd], C_n=-X*Y [even],
X=A-pH,
Y=15A^2+15pAH+(15p^2-3d^2)H^2.
```

Let `J0=3*(15p^2-d^2)`, which is nonzero because 15 is not a rational
square. Substituting A=X+pH yields

```text
Y=15X^2+45pXH+J0*H^2.
```

If `|C_n|<=B`, C is odd and nonzero, hence both integer factors are
nonzero and `|X|,|Y|<=B`. It follows that

```text
|J0|*H^2 <= B+15B^2+45*abs(p)*B*H.
```

Using `2uv<=u^2+v^2` to absorb the final term gives

```text
J0^2*4^(m-h) <= (30*abs(J0)+2025p^2)*B^2+2*abs(J0)*B.   (5)
```

This is a genuine all-index bound on the cubic progression. Combining
it with support endpoint bounds gave seven-edge maximum indices at
most 51. Nevertheless, all resulting progressions have C divisible by
three. The more elaborate bound proves no new arithmetic exclusion
there. No candidate classification or remaining-form reduction is
credited to it. The independent verifier checks the factor identities
and inequality at exact Lucas values; (5) itself follows from the
displayed algebra, not those finite controls.

## 5. A second failed route: the first unshifted doubling

For an odd numerator with `t=n+k+2=2s`, write `u=U_s`, `v=V_s`.
Duplicating the Lucas argument gives

```text
4L*C_n = r*(v^2+15u^2)^2-2L*u*v*(v^2-15u^2).
```

For r!=0, the corresponding monic polynomial in z=v/u is

```text
f(z)=z^4-(2L/r)*z^3+30z^2+(30L/r)*z+225.
```

Its quadratic-factor resolvent is

```text
R(y)=(y+30)*(y^2-60y+900-60L^2/r^2).
```

The second factor has the two irrational roots
`30 +/- (L/r)*sqrt(60)`, so the only rational resolvent root is -30.
If f factors into rational monic quadratics, their constant terms have
sum -30 and product 225, hence both are -15. Their linear coefficients
then have sum `-2L/r` and product 60. They are rational precisely when
`L^2-60r^2` is a rational square, equivalently an integer square.

A rational linear factor likewise forces that discriminant to be a
square: its rational z gives a rational root of the original quadratic
in the doubled Lucas coordinates. Thus this first unshifted quartic
factors over the rationals if and only if the column already splits.
This argument makes no assertion about arbitrary later doublings or
shifted phases.

## 6. Where the rational-root route first changes

At k=9 the denominator bound first permits ell=5 and h=3. The roots
`q=+/-1/8` give nonsplit columns:

| Parity | r values | Applicable n |
| --- | --- | --- |
| Odd | `+/-31810` | `n=4 mod5` |
| Even | `+/-15905` | `n=2 mod5` |

The other denominator-eight roots `q=+/-3/8` still give split columns,
because `4-15*(3/8)^2=(11/8)^2`. They are not additional nonsplit leads.

These are algebraic possibilities only. Their actual suffix support,
integer centers, and digit realizations have not been classified here.
Their factors contain five rather than the uniformly forbidden three;
the frozen target permits factors of five. No conclusion of feasibility
or new Lychrel behavior follows.

## Evidence and reproduction

```sh
python3 scripts/certify_suffix_odd_multiplier_obstruction.py
python3 scripts/validate_suffix_odd_multiplier_obstruction.py
python3 -m unittest tests.test_suffix_odd_multipliers
```

The producer uses integer polynomial recurrences and the proved rational
denominator bound. The independent validator uses a binomial expansion,
original canonical row coefficients, and exact rational arithmetic. Both
check the original guard checkpoint
`cd8bdb5f31f13395dd0383ea4e4a3b375356f410870701a67b03ce12314beae2`.
The complete non-overview checkpoint bindings remain unchanged. No large
divisor scan, new modular orbit search, or increased resource cap is used.
