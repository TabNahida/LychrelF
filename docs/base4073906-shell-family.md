# An ordinary Lychrel family in base 4073906

**English** · [简体中文](base4073906-shell-family.zh-CN.md) · [Topic index](topics.md)

Let `b = 4073906`. This note specifies an infinite family of ordinary
reverse-and-add Lychrel numbers in this base, using a width-17 returning
core and a finite recursive outer word. The first displayed family member
has **1,583,958 base-b digits**. The complete digit sequence is stored in
`results/base4073906_seed_digits.txt.gz`, as decimal digit values, most
significant first, one digit per line. This is an exact integer
specification, not a large finite survival experiment.

The base is new to this repository. No literature novelty, globally
shortest seed, or decimal Lychrel existence is claimed. The core's
minimum width 17 concerns the specified four-half-step return equation
and follows from the [complete bounded-width search](terminal-core-centers.md).

## 1. A short arithmetic certificate for the long outer word

The [outer-base theorem](outer-base-arithmetic.md) uses powers of -2
modulo `m = 2b+7 = 8147819`. Put

```text
h = 3896772 = 2^2 * 3 * 11 * 53 * 557,
j = 3104802,
a = h-j = 791970.
```

Exact modular exponentiation gives `(-2)^h = 1 mod m` and
`(-2)^j = 3 mod m`. For the distinct prime divisors q of h, the
residues of `(-2)^(h/q)` are

| q | Residue modulo m |
| ---: | ---: |
| 2 | 7085059 |
| 3 | 2274126 |
| 11 | 7085061 |
| 53 | 5106875 |
| 557 | 6901910 |

None is one, so the order is exactly h. Because h is even, its cyclic
subgroup has one element of order two, at exponent h/2. That element
is 7085059, not `m-1 = 8147818`; hence -1 is absent from the subgroup.
The outer theorem therefore supplies a shortest prefix U of width a.
This certificate requires no assumption that m is prime; in fact
`m = 23*354253`.

The other new core base, 52866, fails this shell architecture. For
`m'=105739` and `h'=25780`, exact powers give

```text
(-2)^h' = 1 mod m',    3^h' = 54160 != 1 mod m'.
```

Every power of -2 has h'-th power one, so 3 cannot belong to its
subgroup. This is an all-exponent obstruction, not an unsuccessful
bounded logarithm search. It excludes only this outer architecture.

## 2. A finite recursion specifies every outer digit

Set `(d_0,e_0,c_0)=(1018476,0,0)`. For `i=0,...,a-4`, define

```math
\begin{aligned}
d_{i+1}&=(b/2)(1+c_i)-e_i-\lceil d_i/2\rceil,\\
e_{i+1}&=c_i,\\
c_{i+1}&=1-(d_i\bmod2).
\end{aligned}
```

Then, most significant first,

```math
U=[1,d_{a-3},d_{a-4},\ldots,d_0,b/2-1].
```

There are a-2 backward states. Their scalar values
`s_i=2d_i+4e_i-c_i` obey

```math
s_0=b/2-1,\qquad
s_{i+1}={2b-2-s_i+(2b+7)(s_i\bmod2)\over2}.
```

They remain in the legal interval and first reach `2b-2` at the final
state. The modular certificate in Section 1 and the scalar predecessor
theorem prove termination at the stated length. The digit construction
also checks every state explicitly, without using a huge integer.

Let u be the integer represented by U, and let fixed-width reversal
be denoted by `R_s`. Define

```math
p=b^a+b^{a-1}-1-u,\qquad
v=R_{a-1}((p-u-1)/b),\qquad t=v+R_a(u).
```

Let V, P, Q be the fixed-width digit words for v,p,t at widths a-1,a,a.
The outer theorem, independently checked here by base-b columns, gives

```math
\begin{aligned}
p&=u+1+bR_{a-1}(v), & t&=v+R_a(u),\\
p+R_a(t)+1&=b(u+1), & R_a(p)+R_a(u)&=b^a.
\end{aligned}
\qquad\text{(1)}
```

All digits are legal, and the four relevant endpoints are

```math
U_0=1,\quad V_{a-2}=b-3,\quad P_0=b-1,\quad Q_{a-1}=b-2. \qquad\text{(2)}
```

For efficient construction, P is the digitwise `(b-1)` complement of U,
with its first digit incremented. Subtracting `U+1` from P gives a
trailing zero; delete it and reverse the remaining digits to get V.
Add V to the reversal of U to obtain Q. All four checks in (1) use
linear-time column addition with an explicit final carry.

## 3. The returning core

The core W, most significant first, is

```text
[1018477,254618,3628322,3580581,3345852,748941,1454359,
 3835264,2018692,3835264,1454359,748940,3345853,3580581,
 3628322,254618,1018477].
```

Write `ell=17`, `w=value(W)`, and define

```math
\begin{aligned}
z&=w+bR_\ell(w)+b-1-b^\ell,\\
f&=z+R_{\ell+1}(z)+1,\\
y&=f+bR_{\ell+1}(f)+b-1-b^{\ell+1},\\
g&=y+R_{\ell+2}(y)+1.
\end{aligned}
```

The exact integer computation gives

```math
0\le z,f<b^{\ell+1},\quad 0\le y,g<b^{\ell+2},\qquad
g=(b-1)b^{\ell+1}+bw. \qquad\text{(3)}
```

Thus, with Z,F,Y denoting those fixed-width words, the last core word
is exactly `[b-1]+W+[0]`. The complete intermediate digit arrays are
saved in the family certificate. These small integer calculations and
their independent carry-path replay do not require constructing u.

## 4. Four literal phases and all-parameter induction

For every integer `k>=1`, use these words:

```math
\begin{aligned}
A_0(k)&=U\,(b-1)^k\,W\,0^k\,V,\\
A_1(k)&=P\,0^{k-1}\,Z\,(b-1)^{k-1}\,Q,\\
A_2(k)&=U\,(b-1)^k\,F\,0^k\,V,\\
A_3(k)&=P\,0^{k-1}\,Y\,(b-1)^{k-1}\,Q.
\end{aligned} \qquad\text{(4)}
```

Zero-length runs at k=1 are empty. To check the identities for every k
without expanding giant coefficients, set `X=b^k`, `C=b^(a-1)`,
`B=b^a`, and write `u*=R_a(u)`, `v*=R_(a-1)(v)`, `p*=R_a(p)`,
`t*=R_a(t)`. Direct concatenation and finite geometric sums give:

| Word | Value as a polynomial in X |
| --- | --- |
| A0 | `(u+1)b^ell C X^2 + (w-b^ell)C X + v` |
| reverse A0 | `v* b^(a+ell)X^2 + (R_ell(w)+1)B X + u*-B` |
| A1 | `p b^ell C X^2 + (z+1)C X + t-B` |
| reverse A1 | `(t*+1)b^ell C X^2 + (R_(ell+1)(z)-b^(ell+1))C X + p*` |
| A2 | `(u+1)b^(ell+1)C X^2 + (f-b^(ell+1))C X + v` |
| reverse A2 | `v* b^(a+ell+1)X^2 + (R_(ell+1)(f)+1)B X + u*-B` |
| A3 | `p b^(ell+1)C X^2 + (y+1)C X + t-B` |
| reverse A3 | `(t*+1)b^(ell+1)C X^2 + (R_(ell+2)(y)-b^(ell+2))C X + p*` |

Here the star after a letter is part of its defined reversal notation,
not multiplication. Equations (1) make each pair's quadratic and
constant coefficients match the next phase. The definitions in (3)
make its linear coefficient match as well. For the last phase, the
linear coefficient is

```math
(g-b^{\ell+2})C=b(w-b^\ell)C,
```

and the quadratic coefficient is `(u+1)b^(ell+2)C`; the constant is v.
This is exactly A0 with X replaced by bX. Therefore ordinary
reverse-and-add satisfies

```math
A_0(k)\longrightarrow A_1(k)\longrightarrow A_2(k)
\longrightarrow A_3(k)\longrightarrow A_0(k+1) \qquad\text{(5)}
```

for every k>=1. These are ordinary numeral reversals: (2) makes the
leading digit nonzero in every phase. The same endpoints are unequal
in every phase, so none of the words in (4) is a palindrome. Induction
on (5) proves that every A0(k) is a Lychrel number in base b.

The first seed A0(1) has `2a+ell+1 = 1583958` digits. This is the
first member of this specified family, not a global minimum seed.

## 5. Reproducibility and scale

```bash
python3 scripts/certify_base4073906_shell.py
python3 scripts/validate_base4073906_shell.py
```

The producer saves a deterministic gzip file containing the complete
first seed, plus fingerprints and endpoint samples of all outer words.
Its core words and the finite outer recursion specify every family
member. Eight full ordinary column transitions at k=1 and k=2 audit
the implementation. The all-k result follows from (1)--(5), not those
eight controls. The independent validator uses a scalar reconstruction,
the stored literal seed, modular exponentiation certificates, separate
column arithmetic, and symbolic concatenation identities.

The output avoids giant decimal conversion and quadratic-cost integer
reversal. This representation keeps the proof and its explicit seed
reproducible even though the outer prefix is much longer than the core.
