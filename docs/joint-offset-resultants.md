# Removing projection factors from every joint-offset resultant

**English** · [简体中文](joint-offset-resultants.zh-CN.md) · [Topic index](topics.md)

## 1. Results

Keep the two-anchor family of [joint-core-insertions.md](joint-core-insertions.md),
with integer center equation

```math
C_{n,m}B+D_{n,m}=0,
```

where B is the numeral base. The two fixed-offset directions are

```math
\mathcal T_h:(n,m)=(k,k+h),\qquad
\mathcal E_h:(n,m)=(k+h,k),\qquad h,k\ge0.
```

[The previous offset proof](joint-core-offsets.md) established that every
fixed offset has a nonzero resultant bound. This note factors that
resultant, removes its large projection factors by a valid divisibility
argument, and obtains the much smaller all-offset necessary condition

```math
\boxed{C_{n,m}\mid5^{5+2\varepsilon_h}V_h,
\qquad \varepsilon_h=\begin{cases}1&h\equiv4\pmod5,\\0&\text{otherwise}.
\end{cases}}\qquad\text{(1)}
```

The integer sequence V_h depends on direction, is strictly positive,
and satisfies the same cubic recurrence in both directions:

```math
V_{h+3}=33V_{h+2}-528V_{h+1}+4096V_h.\qquad\text{(2)}
```

Its size has explicit uniform bounds

```math
23000000\,16^h<V_h<29000000\,16^h.\qquad\text{(3)}
```

Thus the possible coefficient magnitudes for an integer center are
bounded independently of the running index k by
`5^(5+2*epsilon_h)*29000000*16^h`. This is a bound on C, not a bound on k.
No growth assertion that would exclude oscillatory cancellation is used.

The new bound completely excludes all twelve lines with h=3,4,5,6,7,8
in the two directions. There are 300 signed divisor targets; 51 complete
modular orbits containing 915 states eliminate every one. Combined with
the earlier results, every additional accepting joint pair must satisfy

```math
n,m\ge3,\qquad |n-m|\ge9,\qquad n\equiv0\text{ or }2\pmod3,
\qquad B\equiv n\pmod3.\qquad\text{(4)}
```

These are only necessary conditions. The known origin remains valid.
The all-offset bound does not classify arbitrary offsets, and no new
ordinary Lychrel family is claimed.

## 2. Offset coordinates and the four projections

To distinguish the two indices, use (S,a,b) for the offset h:

```math
S=4^h,\quad (a_0,b_0)=(0,1),\quad
(a_{h+1},b_{h+1})=(b_h-7a_h,-16a_h).
```

The letter b in this coordinate pair is not the numeral base B. Set

```math
Q(a,b)=16a^2-7ab+b^2=S^2=16^h.\qquad\text{(5)}
```

The identity follows from the determinant of `H^h=a_h H+b_h I`, with
`H=[[-3,-2],[2,-4]]`. In particular no odd prime divides both a and b.

The running index k has the same type of coordinates
`(s,alpha,beta)=(4^k,a_k,b_k)` and quadratic vector
`(s^2,s*alpha,s*beta,alpha^2,alpha*beta,beta^2)`. Its C,D coefficient
rows are denoted c_h,d_h. Their construction from the frozen forms is
recalled here to make the symbolic calculation reproducible:

```text
c0 = (  27392,  -23939,  -27403)
d0 = ( 556288, -369786,   25238)
c1 = ( 123648,  606021,  -23939)
d1 = (-1751808,2184694, -369786).
```

These are the rows of the two form matrices A_0=(c0,d0) and B_0=(c1,d1).
For the terminal direction the offset transfer is

```math
(A_{h+1},B_{h+1})=(B_h,-16A_h-7B_h).
```

Consequently every component of c_h,d_h is a linear form in a,b,
obtained as `a*row_at_h1+b*row_at_h0`. For the early direction let

```math
U=\begin{pmatrix}4&0&0\\0&-7&1\\0&-16&0\end{pmatrix}.
```

Each initial row r=(r0,r1,r2) becomes

```math
rU^h=(r0S,\;(-7r1-16r2)a+r1b,\;r1a+r2b).\qquad\text{(6)}
```

If r0,r1 now denote the shifted rows for m=0 and m=1, their quadratic
coefficient row in the running index is

```math
(0,(r1)_0,(r0)_0,(r1)_1,(r1)_2+(r0)_1,(r0)_2).\qquad\text{(7)}
```

All resulting coefficients are integer linear forms in S,a,b.
Both directions retain the all-k recurrence

```math
X(k+4)=-11X(k+3)-36X(k+2)-2816X(k+1)-65536X(k),\qquad\text{(8)}
```

proved by row operator identities in the preceding offset package.

The four ordered projections used in this note are

```math
(c,d),\quad(d,c),\quad(c+d,d),\quad(c-d,d).\qquad\text{(9)}
```

Each changes the two row equations by an integer matrix of determinant
plus or minus one. If an integer center exists, C divides D, and all
four projected pairs vanish modulo C. They do not change the modulus C
to the coefficient of the new first row.

As already proved from the initial rectangle and the joint recurrences,
C is always five modulo eight. Modulo three, the pair (C,D) is (1,0),
(0,1), or (2,2) according to n modulo three. Thus any integer center has
C nonzero, odd, and coprime to three. These are the only global unit
assumptions made below.

## 3. The symbolic resultant factorization

For any projected pair of quadratic rows c,d, normalize the running
coordinates by the unit s=4^k modulo C and put x=alpha/s, y=beta/s.
Their conic is `y^2-7xy+16x^2=1`. Reducing the two row equations gives

```math
u(x)y+v(x)=0,\qquad w(x)y+z(x)=0\pmod C,
```

where ascending coefficient arrays are

```math
\begin{aligned}
u&=(c_2,c_4+7c_5),&v&=(c_0+c_5,c_1,c_3-16c_5),\\
w&=(d_2,d_4+7d_5),&z&=(d_0+d_5,d_1,d_3-16d_5).
\end{aligned}
```

The two univariate eliminants are

```math
F=wv-uz,\qquad G=v^2+7xvu+(16x^2-1)u^2.\qquad\text{(10)}
```

Both vanish modulo C. This construction multiplies by u^2; it does not
invert u. Let the projection cubic be

```math
J=u_1^2v_0-u_0u_1v_1+u_0^2v_2
       =\mathrm{Res}_x(u,v).\qquad\text{(11)}
```

For each of the four projections in either direction, exact symbolic
expansion of the 7-by-7 Sylvester determinant gives

```math
\boxed{\mathrm{Res}_x(F,G)
=-2^{112}3^2 5^5\,Q(a,b)^3\,J(a,b)^2\,V(a,b).}\qquad\text{(12)}
```

The early-direction calculation takes place in the integer quotient
ring `Z[S,a,b]/(S^2-Q(a,b))`; after reduction every displayed factor is
a polynomial in a,b alone. The terminal calculation needs no S.
The four cubics J are given explicitly in Appendix A. The quadratic
factor is

```math
\begin{aligned}
V_{\mathcal T}(a,b)&=430260736a^2-194976496ab+27908023b^2,\\
V_{\mathcal E}(a,b)&=432918391a^2-195735826ab+27908023b^2.
\end{aligned}\qquad\text{(13)}
```

In particular

```math
V_{\mathcal E}(a,b)=V_{\mathcal T}(a,7a-b).\qquad\text{(14)}
```

The raw projection resultants are much larger than V. Formula (12)
explains why: each contains the square of a cubic projection factor,
as well as the pure power of two Q^3. Merely cancelling J^2 from a
necessary divisibility relation would be invalid. Section 4 removes
these factors by combining four necessary divisibilities.

The producer proves (12) by exact polynomial arithmetic and a
subset-based determinant expansion, checking every coefficient. The
independent checker uses a different, finite but algebraically complete
method. In the terminal direction both sides are homogeneous of degree
14 in a,b, so equality at (a,b)=(1,t) for t=0,...,14 proves the polynomial
identity. In the early direction substitute the rational conic
parameterization

```math
S=t^2-7t+16,\quad a=7-2t,\quad b=16-t^2.\qquad\text{(15)}
```

Both sides have degree at most 28 in t. Equality at 29 distinct integers
therefore proves equality on the parameterized conic. For any rational
point with S nonzero and a nonzero the inverse parameter is
`t=(b-S)/a`; homogeneity supplies the scale. The points a=0 are checked
separately. Thus this verification covers every integer offset point.
This is interpolation with a proved degree bound, not a recurrence or
formula inferred from an unbounded sequence of experimental successes.

## 4. Removing all odd projection factors except a controlled five

Write J_0,J_1,J_+,J_- for the cubics in the order (9), and put

```math
g_h=\gcd(J_0(a_h,b_h),J_1(a_h,b_h),J_+(a_h,b_h),J_-(a_h,b_h)).
```

The integer Sylvester adjugate identity for F,G shows that C divides
each resultant in (12). Therefore C divides their greatest common
divisor:

```math
C\mid2^{112}3^2 5^5Q^3V_h\,g_h^2.\qquad\text{(16)}
```

No division by a possibly nonunit projection factor has occurred.

To control g_h, compute the three binary cubic resultants

```math
L_j=\mathrm{Res}_t(J_0(1,t),J_j(1,t)),\quad j=1,+,-.
```

Exact integer determinants give

```math
\begin{aligned}
\gcd(L_1,L_+,L_-)&=2^{215}3^3 5^7&&\text{in the terminal direction},\\
\gcd(L_1,L_+,L_-)&=2^{237}3^4 5^7&&\text{in the early direction}.
\end{aligned}\qquad\text{(17)}
```

Their full integers are saved in the certificate; no factorization of
an unverified large residual is used to establish these equalities.

Here is why (17) controls the prime factors of g_h. For two homogeneous
cubics P,Q, the Sylvester adjugate supplies polynomial identities for
`Res(P,Q)*a^5` and `Res(P,Q)*b^5` in the ideal generated by P,Q. At any
odd prime p, at least one of a_h,b_h is a unit, by (5). If p divided all
four J values, it would divide every L_j. Equation (17) then forces
p to be three or five. The same argument shows the four J values cannot
all be zero, so g_h is well defined and nonzero. Powers of two and three
in g_h are irrelevant because C is coprime to six.

It remains to bound its five-adic valuation. If a is divisible by five,
b is a unit and `J_0(a,b)=2b^3 mod5`, so five does not divide g_h. If a
is a unit modulo 25, set t=b/a modulo 25. Direct evaluation of the four
explicit cubic polynomials gives, in both directions,

```math
\{t\bmod25:\ J_0(1,t)=J_1(1,t)=J_+(1,t)=J_-(1,t)=0\}
=\{1,6,11,16,21\}.\qquad\text{(18)}
```

But these classes have t=1 modulo five, and
`Q(1,t)=(t-1)^2 mod5`. They would make Q(a,b) divisible by five,
contradicting Q=16^h. Thus `v_5(g_h)<=1`.

The complete (a_h,b_h) orbit modulo five has period ten and closes on
(0,1). Evaluating the four cubics on every state shows that five divides
them all exactly at h=4,9 modulo ten, equivalently h=4 modulo five.
Combining this complete cycle with (18) proves

```math
\text{the part of }g_h\text{ coprime to six}=5^{\varepsilon_h}.
\qquad\text{(19)}
```

Finally Q^3 is a power of two, so (16), the unit conditions, and (19)
give (1). This reduction is valid at every offset, without an offset
cutoff or a primality assumption on C.

## 5. Positivity, recurrence, and size of the remaining quadratic

Both quadratic forms in (13) have positive a^2 coefficient and

```math
4AC-B^2=10015072072701696>0.
```

They are therefore positive definite. The reflection in (14) preserves
Q and explains their equal determinant. Since (a_h,b_h) is nonzero,
V_h is strictly positive at every h.

The quadratic coordinate column `(a^2,ab,b^2)` evolves by

```math
N=\begin{pmatrix}49&-14&1\\112&-16&0\\256&0&0\end{pmatrix}.
```

Exact multiplication gives

```math
N^3-33N^2+528N-4096I=0,
```

which proves (2) for both quadratic rows. Initial triples are

```text
terminal: 27908023, 430260736, 6389862400
early:    27908023, 432918391, 6435042535.
```

The size bounds (3) follow from positivity of `V-23000000*Q` and
`29000000*Q-V`. Their exact `4AC-B^2` margins, in either direction, are
67906216701696 and 82993384701696, respectively; all four leading
coefficients are positive. The certificate saves those coefficient
rows, so no numerical eigenvalue approximation is needed.

## 6. Twelve entire offset lines are excluded

For each h=3,...,8, evaluate (1), remove factors of two and three,
factor the resulting positive integer exactly, and enumerate all signed
divisors that are five modulo eight. Each listed factor is independently
proved prime by trial division. The largest is 113094983584343.

| Direction | h | Necessary bound, factored after removing 2 and 3 | Targets | Complete states |
| --- | ---: | --- | ---: | ---: |
| terminal | 3 | 5^7 * 11 * 41 * 1061 | 32 | 43 |
| terminal | 4 | 5^7 * 157 * 601 * 2099 | 32 | 66 |
| terminal | 5 | 5^5 * 97 * 35200127 | 12 | 17 |
| terminal | 6 | 5^5 * 11 * 12227 * 424559 | 24 | 130 |
| terminal | 7 | 5^6 * 13 * 37 * 47 * 7898333 | 56 | 235 |
| terminal | 8 | 5^6 * 9091 * 292544929 | 14 | 49 |
| early | 3 | 5^6 * 11 * 1783395553 | 14 | 43 |
| early | 4 | 5^7 * 31 * 52012716121 | 16 | 17 |
| early | 5 | 5^5 * 27777135956023 | 6 | 105 |
| early | 6 | 5^5 * 11 * 101 * 420400269361 | 24 | 87 |
| early | 7 | 5^6 * 13 * 113094983584343 | 14 | 38 |
| early | 8 | 5^6 * 373 * 7673 * 62851 * 122029 | 56 | 85 |

The coefficient sequences obey (8) for all k, by the prior row operator
proof. Each target is absent modulo at least one prime from a complete
four-coordinate recurrence orbit. Every saved orbit has distinct
states before returning to its initial state. The certificate stores
every state, every eliminated target, and the remaining targets after
each orbit; all twelve final target sets are empty. Thus the exclusions
hold at every k, not just the saved finite arithmetic controls.

## 7. Discovery routes, limitations, and reproducibility

The initial raw determinant contained repeated large prime factors.
Computing `Res(u,v)` exposed them as its square. Dividing the raw
resultant by that square experimentally revealed a residual sequence
satisfying a cubic recurrence, but neither operation by itself proved
a necessary divisor bound. Symbolic quotient-ring determinant identities
then established (12), and the quadratic transfer operator established
the recurrence without fitting.

Using only the C and D projections was insufficient for a uniform
prime-factor proof. Their cubic resultant contains additional odd
factors. Adding the C+D projection still leaves an extra factor 11 in
the terminal direction; adding C-D removes it. Equation (17) records the
exact final gcd. An early attempt to infer `v_5(g_h)<=1` from primitive
coordinate pairs alone also fails: the 25-adic common zeros (18) exist.
The crucial additional condition is that Q(a,b)=16^h is a unit at five.

A separate reconnaissance of the full joint recurrences modulo 5,25,125
found simultaneous C,D zeros at each modulus. The complete basis periods
were 10,50,250; each square period table contained 20 common-zero index
pairs. This did not yield a uniform small bound on `v_5(C)` and is not
used in the proof. The working argument instead controls the projection
gcd and retains the five-adic valuation of V_h. The experimental modular
tables are not claimed to prove arbitrarily deep common-zero lifting.

The discovery and final coefficient scans consider increasing odd primes
below 500, at most 1000000 transitions per modulus, stopping as soon as
every target on that line is eliminated. The certificate lists every
actually visited prime, including those that remove no target. Exact
controls use k=0,...,32 on each of the twelve lines and h=0,...,32 for
the symbolic coefficient and quadratic formulas. The universal proof is
the polynomial, resultant, homogeneous-adjugate, and closed-cycle argument,
not these controls. No larger integer rectangle, GPU run, or base-1634
trajectory extension was performed.

Run from the repository root:

```sh
python3 scripts/joint_offset_resultants.py
python3 scripts/joint_offset_resultants_validate.py
```

The independent validator uses rational conic parameterization and degree
bounds to verify the factorization, Gaussian rational determinants instead
of the producer's symbolic subset expansion, the original joint recurrences
for line controls, and direct orbit and prime-factor checks. It also checks
all 704 non-overview bindings of the frozen sieve checkpoint. Old files
remain untouched; outputs use only the new `joint_offset_resultants` prefix.

## Appendix A. Projection cubics and their resultants

Each cubic row lists the coefficients of `(a^3,a^2*b,a*b^2,b^3)`.
The order is J_0, J_1, J_+, J_-. All constants below are exact.

### Terminal direction

```text
J_0 = (
    89121338318368021,
    -42795151542003865,
    8379217439117647,
    21083987846397
)
J_1 = (
    -1301232932362818216,
    918419433237870280,
    -193643039539996792,
    10546058328661528
)
J_+ = (
    -12060949830698719125,
    8867008616454329625,
    -2199877048798599375,
    198418782922783875
)
J_- = (
    -6314199609532923977,
    4484892338621278045,
    -1147353437217106219,
    109098195086440751
)
L_1 = -1431414728001713630149834782495055704404864279371651717498895515216402851828132897748062044160000000
L_+ = -947941097195532839819918466370840409604152683772180898779495024229571368240535793826162278400000000000
L_- = -68733855840902604414833858732507099276515452538067884731951119179900230926332063834658454896640000000
gcd = 111071557619181407845460419822621159086334670930266640776031109120000000
    = 2^215 * 3^3 * 5^7
```

### Early direction

```text
J_0 = (
    -124447800260842219,
    50641346586400615,
    -4968853722082993,
    21083987846397
)
J_1 = (
    9465009004959329624,
    -3791811414340569400,
    479247081542637448,
    10546058328661528
)
J_+ = (
    2010599981578528875,
    2710705573583033625,
    -1320405185531271375,
    198418782922783875
)
J_- = (
    -11573295666580865097,
    6785746863579752285,
    -1476046940782602539,
    109098195086440751
)
L_1 = 29027645886437162914986366206333685511972256166942855548522782063381488351035678602848223887360000000
L_+ = 1722418324795475064698509805367200130104893952775511551838574890425996002170217165456670720000000000000
L_- = -2398249906635973693411394308769464780258472283096341123864576215111601637274811380588074762240000000
gcd = 1397603635225089166955538062111097654121349566864503277420411155319357440000000
    = 2^237 * 3^4 * 5^7
```

## Appendix B. Complete modular exclusion summary

Each entry is `(modulus, complete period, remaining target count)`.
The full states and target lists are in the certificate.

```text
terminal h=3:
 (17, 8, 14), (19, 9, 7), (23, 11, 1), (31, 15, 0)
terminal h=4:
 (17, 8, 15), (19, 9, 11), (23, 11, 6), (31, 15, 1), (47, 23, 0)
terminal h=5:
 (17, 8, 4), (19, 9, 0)
terminal h=6:
 (13, 21, 17), (17, 8, 6), (19, 9, 3), (31, 15, 1), (43, 77, 0)
terminal h=7:
 (13, 21, 28), (17, 8, 16), (19, 9, 3), (23, 11, 2), (31, 15, 1), (37, 171, 0)
terminal h=8:
 (13, 21, 12), (17, 8, 3), (19, 9, 1), (23, 11, 0)
early h=3:
 (17, 8, 6), (19, 9, 4), (23, 11, 1), (31, 15, 0)
early h=4:
 (17, 8, 7), (19, 9, 0)
early h=5:
 (17, 8, 4), (19, 9, 3), (23, 11, 1), (43, 77, 0)
early h=6:
 (13, 21, 19), (17, 8, 8), (19, 9, 5), (23, 11, 3), (31, 15, 2), (47, 23, 0)
early h=7:
 (13, 21, 6), (17, 8, 1), (19, 9, 0)
early h=8:
 (13, 21, 42), (17, 8, 19), (19, 9, 7), (23, 11, 4), (47, 23, 1), (53, 13, 0)
```
