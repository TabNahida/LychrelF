# Six-digit ancestors in every base

**English** · [简体中文](six-ancestors.zh-CN.md) · [Topic index](topics.md)

Let $b\ge2$ be an integer. The target and its incoming set are
```math
A_b=[1,0,b-1,b-2,b-1,0,0]_b,\qquad
E_b=\{n>0:T_b^t(n)=A_b\text{ for some }t\ge0\}.
```
Here $`T_b(n)=n+\mathrm{rev}_b(n)`$ continues through palindromes.
For six digits $`[u,v,w,p,q,r]_b`$ put
$(x,y,z)=(u+r,v+q,w+p)$. A class is the set of canonical splittings
of one triple. All have exactly the same next integer,
$x(b^5+1)+y(b^4+b)+z(b^3+b^2)$.

## The full table

Every base has the root R with sums $(b,b-1,b-2)$ at depth one.
**In even bases this is the entire six-digit table.**
In odd bases set $b=2d+1$. Add the rows below with positive
first coordinate. $\nu_2$ denotes the exponent of 2 in a positive
integer. Depth counts additions up to and including the first arrival
at $A_b$.

| Row | Sums | Indices | Depth |
| --- | --- | --- | ---: |
| A | $(x,2d,4d-x)$ | $x=(d+1)/2^i-1$ integral, $i\ge0$ | $i+2$ |
| B | $(x,3d+1,2d-1-x)$ | Same as A | $i+2$ |
| C | $(y,d,2d-y)$ | $d$ odd, $k=\nu_2(b+1)$, $y=((b+1)/2^k-1)/2$ | $k+2$ |
| D | $(x,2x,3x)$ | $d$ even, $k=\nu_2(b-1)$, $x=d/2^i$, $`1\le i<k`$ | $i+2$ |
| E | $(x,3x,5x)$ | Same as D | $i+2$ |
| F | $(y,b+2y+1,3y+1)$ | $d$ even, $k=\nu_2(b-1)$, $y=((b-1)/2^k-1)/2$ | $k+2$ |

Thus in an odd base the table has at most $2k+2$ rows. If $d$ is
even, A and B occur only at $i=0$. For $b=2^k-1$ there are $k-1$
A rows and $k-1$ B rows, and C is absent. For $b=2^k+1$ there
are $k-1$ D rows and $k-1$ E rows, and F is absent.

For example, in base 11 the full table is
$(11,10,9)$, $(5,10,15)$, $(5,16,4)$, $(2,10,18)$, $(2,16,7)$,
$(1,5,9)$ in order of increasing depth. A positive input in
the last class produces a palindrome immediately. Membership
and [palindrome timing](entrance-times.md) have different tests.

## Why the table is complete

The units digit zero of $A_b$ forces the outer input sum to be $b$.
This forces growth, excluding a seven-digit parent. A step grows by
at most one digit, so the parent has six digits. Its second sum
must be $b-1$ since the next output digit is zero with incoming
carry one. The central sum must be $b-2$. The alternative $2b-2$
would leave an extra carry and the next output digit would again
be $b-1$. The other three columns now give the required digits.
This proves the assertion about R in both directions. Earlier
inputs have at most six digits by strict increase.

For a six-to-six step let the output sums be $(X,Y,Z)$. The first
carry is zero. The carries out of the two middle columns agree,
since the same sum is used twice and the carry function is a
nondecreasing map on two elements. The carry out of the high
occurrence of the second pair is at least that of the low one.
The possible equations are therefore the following.

| $X$ | $Y$ | $Z$ | Additional requirement |
| --- | --- | --- | --- |
| $2x$ | $2y$ | $2z$ | |
| $2x$ | $2y+1$ | $2z+1-2b$ | |
| $2x+1$ | $b-1$ | $2z+1-2b$ | $y=b-1$ |
| $2x+1$ | $2y-2b$ | $2z+1$ | |
| $2x+1$ | $2y+1-2b$ | $2z+2-2b$ | |

In particular $x=\lfloor X/2\rfloor$. When $b$ is even, R
has no six-digit predecessor since $X$ and $Z$ are even and
$Y$ is odd. In odd bases, substitute a row into these equations
and require $1\le x\le2b-2$, $0\le y,z\le2b-2$.

* R has predecessors A$`(d)`$ and B$`(d)`$.
* A$`(X)`$ for odd $X$ has A and B at $(X-1)/2$.
  B$`(X)`$ for odd $X$ has none.
* When $X=d$ is even, A and B have respectively D and E at $X/2$.
  When $`X<d`$ is even in the A or B sequence, $d$ is odd.
  A has C at $X/2$, and B has none.
* D and E at an even $X$ continue to the same type at $X/2$.
  At an odd $X$, only D continues, to F at $(X-1)/2$.
  C and F have no predecessors.

Suppress a predecessor with first coordinate zero. These substitutions
can also be checked forwards. For example both A and B have
successor $(2x+1,2d,4d-2x-1)$, which is R when $x=d$.
The largest of the nonroot first sums is at most $d$, so the
outer columns cannot overflow on any of these steps. Induction
on the arrival time proves necessity. The forward transitions
and the explicit last step prove sufficiency. See
[`SixDigits.odd_rows` and `even_rows`](../formal/SixDigits.lean)
for a Lean proof with the exact time parameter.

## Counting integers

For a given sum $s$ the numbers of splittings with and without a
positive leading digit are
```math
H(s)=\min(s,2b-1-s),\qquad L(s)=\min(s+1,2b-1-s).
```
The row mass is $H(x)L(y)L(z)$. Put $R=b(b-1)^2$ for the mass
of the root. Denote the total six-digit mass by $S$. In addition
to $R$, sum the following entries over the applicable indices.

| Rows | Combined mass |
| --- | ---: |
| A and B at $x$ | $`Q(x)=x[(d+1)x+2d^2+2d+1]`$ |
| C | $y(d+1)(2d+1-y)$ |
| D and E at $i=1$ | $15x^3+11x^2+2x$ |
| D and E at $i\ge2$ | $21x^3+13x^2+2x$ |
| F | $y(2d-2y-1)(3y+2)$ |

For D and E the exception at $i=1$ is due to $`5x>b-1`$.
See [integer counts across bases](ancestor-counts.md) for
the full asymptotics and [tensor cuts](six-cuts.md) for an
application where the position of each splitting matters.

## Inverse search

The C++ [carry search](../scripts/short_ancestors.cpp) starts at R
and inverts each class. For an input of width $w$ consider output
width $w$ and $w+1$. Index columns from zero at the right, with
$c_0=0$ and $c_w$ fixed to zero or one according to growth.
Try the $2^{w-1}$ assignments of internal carries. Put
$`o_i=c_i-bc_{i+1}`$ and let $s_i$ be the sum of the two opposite
input digits. The candidate output digit is $`s_i+o_i`$.
Store twice the center digit when the width is odd.

Given target sums $r_i$, the same-width equations reduce to
$`2s_i=r_i-o_i-o_{w-1-i}`$. In the growth case work inwards,
```math
s_0=r_0-o_0-1,\qquad
s_i=r_i-o_i-s_{i-1}-o_{w-i}\quad(i>0).
```
For even input width with growth also check
$`r_{w/2}=2(s_{w/2-1}+o_{w/2})`$. Reject nonintegral sums, illegal
splittings, inconsistent digits and a leading zero. Every surviving
class determines its actual carries and successor, so distinct paths
cannot duplicate a class. The search terminates because the
represented positive integers decrease backwards. There is no
step cutoff. The native interval is bounded by $2^{60}$ for signed
intermediate arithmetic. The [halving program](five-chains.md)
uses GMP and has no such base bound.

| Width | Classes summed over bases 2 through 1,048,576 |
| ---: | ---: |
| 1 | 0 |
| 2 | 0 |
| 3 | 38 |
| 4 | 57 |
| 5 | 18,348,044 |
| 6 | 4,718,471 |

The [report](../results/short_ancestors.json) includes all short
rows and 184 complete controls. In bases 2 through 9 a descending
integer scan also checks the exact membership set. The
[three- and four-digit classification](mersenne-ancestors.md)
and the [five-digit classification](five-chains.md) complete the
description, together with the target itself. The formula for
the six-digit classes and their times is formalized. The inverse
program and the polynomial mass sums above are separate checks.
