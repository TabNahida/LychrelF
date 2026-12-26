# Which bases allow a three-digit interior in six steps?

**English** · [简体中文](triple-spectrum.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** There is an exact arithmetic test in **all bases** for the following necessary part of a six-step return. It leaves **6/49 of the bases**. Base 10 passes this test, yet cannot supply the required exterior. [Base 197](triple-197.md) supplies both.

## 1. What is counted

Use $n=b-1$. Take a nonconstant three-digit block repeated in the middle. The steps are ordinary, growing, ordinary, growing, ordinary, growing. Require cyclic column carries, return of the periodic interior and the two digit-sum congruences below. There is no test of the finite ends here. Label each state by the sum $D$, the digit $m$ on the reflection axis, and its residue $j$ measured from the right. Returning fixes the entire triple once these data are specified.

When $9\nmid n$ the count is **18** if $n=49s$ with $s\bmod 9\in\lbrace 1,2,4,5,6\rbrace$, and **zero** otherwise. When $9\mid n$ use this table.

| $\gcd(n,81)$ | $49\nmid n$ | $49\mid n$ |
|---:|---:|---:|
| 9 | 18 | 36 |
| 27 | 42 | 114 |
| 81 | 78 | 510 |

The count has least period $3969=63^2$, since 510 occurs precisely at multiples of 3969. Positivity needs only the residue modulo 441. It holds for 49 multiples of 9 and five additional residues. Thus its natural density is $54/441=6/49$.

## 2. Two sums and two carries

Write the digit sum of the fixed words as $E$. Each addition doubles the value modulo $n$. Apply the six-step return with one more triple at two consecutive parameters. The coefficient of the parameter and the constant term give

```math
63D\equiv0\pmod n,\qquad 63E\equiv D\pmod n.
```

The second condition is solvable in $E$ exactly when $\gcd(63,n)\mid D$. Index a numeral of length $L$ from zero at the right. The fixed residue of reflection satisfies $2j\equiv L-1\pmod3$. A growing step changes $j$ to $j+2$ modulo three. The axis column has sum $2m$ and the next two columns both have sum $q=D-m$. If $2m=q$, the next periodic word is constant. Otherwise a unique cyclic carry is forced. The two adjacent off-axis columns send the same carry, since their shared map on a bit is constant or the identity.

Let $e$ be the outgoing axis carry and $f$ the outgoing off-axis carry. The outputs in carry order starting at the old axis are

```math
x=2m+f-be,\qquad y=q+e-bf,\qquad z=q+f-bf.
```

Require all three to lie between zero and $n$. The next sum is $D'=2D-n(e+2f)$. The next axis digit is $x$ on an ordinary step and $z$ on a growing step. This also explains uniqueness of the triple. After six steps the final three output digits specify its starting digits. The equations depend only on the old sum and axis digit.

## 3. Eliminate the initial digits

Index the six input phases by $i=0,\ldots,5$. Put $r=3m-D$ and $s_i=e_i-f_i$. On an ordinary step the new difference is $2r-(2b+1)s_i$. On a growing step it is $-r+ns_i$. Three pairs of steps give the following equations.

```math
\begin{aligned}
C&=\sum_{i=0}^5 2^{5-i}(e_i+2f_i),\\
A&=4s_0-2s_2+s_4,\qquad B=4s_1-2s_3+s_5,\\
63D&=Cn,\qquad 9r=(2n+3)A+nB,\\
189m&=(C+14A+7B)n+21A.
\end{aligned}
```

For fixed carries this gives one possible starting pair. The [C++ search](../scripts/six_interiors.hpp) uses $-7\le A,B\le7$ and enumerates the permitted digit sums directly. It checks the resulting cuts by passing a carry around the columns twice. The [independent verifier](../scripts/triple_spectrum.py) instead handles all $4^6$ carry patterns symbolically.

## 4. Why one period proves the formula

Multiply every expression by 189. Starting from the formulas in section 3, propagate the affine forms of $D,m$ in $n$. At every stage impose the digit bounds on $m,x,y,z$, the bounds $0\le q\le2n$ and $3m\ne D$. The inequalities give an integer interval, possibly unbounded, with at most six exceptions from equalities. Discard a branch if equality holds identically.

For each of the 510 remaining intervals the lower endpoint, any finite upper endpoint and every excluded positive integer are at most 3969. Integrality of $m$ depends only on the residue modulo 189. Integrality of $D$ together with the congruence for $E$ requires $63\gcd(63,n)\mid Cn$. These tests have common period 3969. Hence beyond the first period only the unbounded intervals contribute. For every pattern and every residue the verifier also checks that the first representative gives the same answer. Precisely 200 patterns contribute, and each contributes three possible axis positions wherever it works. The counts match section 1 in all 3969 classes.

In the [six-step census](six-returns.md), 12,246 bases from 9 to 100,001 pass this local test with 370,842 labelled states. Only base 197 connects a nonconstant triple to the exterior in that range.

```sh
python3 -B -I scripts/triple_spectrum.py
```
