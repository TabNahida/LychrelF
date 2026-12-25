# A doubling coordinate for five-digit ancestors

For $b\ge2$, put $`T_b(n)=n+\operatorname{rev}_b(n)`$ and
```math
A_b=[1,0,b-1,b-2,b-1,0,0]_b,\qquad E_b=\{n>0:\exists t\ge0,\ T_b^t(n)=A_b\}.
```
Here and throughout this calculation, iteration continues through
palindromes. Use a canonical five-digit word $`[u,v,w,p,q]_b`$ and set
```math
(x,y,z)=(u+q,v+p,w),\qquad a=2b^2-1,\qquad F(x,y,z)=ax+by+z .
```
Thus $z$ is the actual center digit. The valid triples are exactly
$1\le x\le 2b-2$, $0\le y\le2b-2$, $`0\le z<b`$. Call a triple
admitted if some splitting belongs to $E_b$. All splittings then
belong, since they have the same successor
$x(b^4+1)+y(b^3+b)+2zb^2$.

## Membership without an orbit search

Use the table below for the **last five-digit triple**, called a
root here. The next word has six digits. The basic root occurs
in every base. The other roots occur only for $b=2d+1$. Every
parameter $X$ is positive. A choice in each of the last two
columns of parameters is independent. Exclude nonintegral values.

| Next six-digit class | Condition | $x$ | $y$ | $z$ | Depth to $A_b$ |
| --- | --- | --- | --- | --- | ---: |
| R | All $b$ | $b-1$ | $b-1$ | $b-1$ | 2 |
| A | $d+1=(X+1)2^j$, $j\ge0$ | $2d+X$ | $2d-X$ | $d$ or $2d$ | $j+3$ |
| A | Same | $2d+X$ | $4d-X$ | $2d$ | $j+3$ |
| D | $d=X2^j$, $j\ge1$ | $2d+X$ | $X$ or $2d+X$ | $X$ or $d+X$ | $j+3$ |
| E | Same and $X$ even | $2d+X$ | $2X$ or $2d+2X$ | $3X/2$ or $d+3X/2$ | $j+3$ |

**Theorem.** A canonical five-digit input reaches $A_b$ at time
$t$ if and only if some root $(X,Y,Z)$ of depth $r$ satisfies
```math
F(X,Y,Z)=2^i F(x,y,z),\qquad t=i+r,\qquad i\ge0 .
```
In this equation $X$ refers to the first coordinate of the root.
The table above uses its own $X$ for the first sum of the next word.
The root and $i$ are unique. In particular no five-digit tree
branches backwards at the level of these triples.

For enumeration take every root and divide its code by all $2^i$
up to the following exact inclusive limit,
```math
i_{\max}=\min\big(\lfloor\log_2 X\rfloor,\nu_2(F(X,Y,Z))\big).
```
Decode each quotient $r$ as
$(\lfloor r/a\rfloor,\lfloor(r\bmod a)/b\rfloor,r\bmod a\bmod b)$.
Each decoded triple accounts for $H(x)L(y)$ integers, with $H,L$
as in the [six-digit table](six-ancestors.md#counting-integers).

For a **point query** only one scale can work. All roots have
$`b-1\le X<2(b-1)`$, so their codes lie in $`[a(b-1),2a(b-1))`$.
Scale the input code into this interval using the difference of
binary lengths and at most one correction by a factor of two.
Reject inputs already at or above its upper endpoint. Decode once
and test the table. The power-of-two quotient conditions can also
be checked by one shift and comparison. The number of integer
operations is bounded independently of the base. Their bit cost
depends on the base.

Example in base 10, with $a=199$. The triple $(4,14,9)$ of the
palindrome 27972 has code 945. Its double 1890 is the basic root
$(9,9,9)$. It reaches $A_{10}$ after three additions. Whether
time zero counts toward palindrome testing is a separate question,
explained in [the two conventions](positive-steps.md).

## Proof of the table

The [five-to-six equations](mersenne-ancestors.md#why-a-short-input-forces-a-mersenne-base)
have a unique solution above R. For another output $(X,Y,Z)$,
the outer sum must be $b-1+X$. Write $v=Y-X$ and $w=Z-v$.
The exceptional case $y=b-1$ in the middle line of those equations
would require $Y=X-1$, which never occurs. In the remaining cases
$y=v$ or $v+b-1$, and $2z=w$ or $w+b-1$.

* B and F have $v\ge b$. C has $w=d$ odd.
* A gives $v=2d-X$, $w=2d$. For the larger $y$, the choice
  $2z=2d$ would require $`2z+1<b`$, so it drops out.
* D gives $v=X,w=2X$ and E gives $v=2X,w=3X$.
  In both cases $X\le d/2$. All four integral choices
  satisfy the column tests.

Conversely each retained row produces the specified six-digit class.
Their exact depths follow from [the six-digit proof](../formal/SixDigits.lean).

## Why doubling works

For an addition preserving width five, use $j,l,m$ for the
outgoing carries from the lower occurrence of $y$, the center
and the upper occurrence of $y$. The outer sums do not overflow.
The output triple obeys
```math
X=2x+m,\qquad Y=2y+l-b(j+m),\qquad Z=2z+j-bl.
```
Here $`j=[y\ge b]`$ and $`m=[y+l\ge b]`$. If $j=m$, substitution
cancels all the carry terms in $F(X,Y,Z)-2F(x,y,z)$.
There is one possible obstruction, $j=0,m=l=1$. This would
give $X$ odd and at least three, $Y=b-1$, $Z=2z-b$.

In even bases, the [known classification](even-entrance.md)
forces $Z=b-1$, contradicting the parity of $2z-b$.
In odd bases the following simultaneous invariant holds for
every admitted triple. Write $D=2b-y$.

1. If $2D\le x+1$ then $x$ is even or $z=b-1$.
2. If $3D\le x$ then $z=b-1$ and either $D\ge3$ with
   $x\equiv D\pmod4$, or $x$ and $D$ have different parity.
3. If $y=b-1$ then $x$ is even or $x\le2$.

Check the roots first. For (1) the smaller $y$ in each pair of
rows is too small to satisfy the premise. The high A root has
maximal center, the high D row still fails the premise and the
high E root has even $x$. For (2) only a high A root with $`X<d`$
can qualify. There $D=X+2$, $x=b+D-3$, and $d$ is odd, so $b$
is 3 modulo 4. For (3) only the basic root is relevant.

For induction backwards put $D'=2b-Y$. Under either size
hypothesis, both $y$ carries equal one, so
$X=2x+1$ and $D'=2D-l$. The respective size inequality persists.
The successor has $Z=b-1$, forcing $l=1,z=b-1$ by parity.
In case (2), $X,D'$ are odd, so $X\equiv D'\pmod4$ and $x,D$
have different parity. For (3), suppose $y=b-1$ and $x$ is odd
and at least three. If $m=1$ the successor violates (3).
Otherwise $l=0$, $X=2x$ and $D'=2$, violating (2).
This proves the invariant and rules out the obstruction.

With the balanced carries the output digits are exactly
```math
[x+j,y+l-bj,Z,y-bj,x]_b .
```
Conversely, if valid triples have $F(X,Y,Z)=2F(x,y,z)$,
division with remainder first by $a$ and then by $b$ gives
bits $j,l$ such that
```math
X=2x+j,\qquad Y+2bj=2y+l,\qquad Z+bl=2z+j .
```
The displayed digits are legal by the bounds on the triples,
and give the ordinary sum in every splitting. Thus doubling
is sufficient, even without a promise about the output.
Necessity uses admission. In base five the triples $(1,4,3)$
and $(1,7,0)$ both go to $(3,4,1)$, outside $E_5$.
An unrestricted uniqueness or doubling claim would be false.

## Why halving has no gaps

For an admitted triple $(X,Y,Z)$ with even code and $X\ge2$,
the halved first coordinate is $\lfloor X/2\rfloor$. The new
remainder is
```math
\frac{a(X\bmod 2)+bY+Z}{2}.
```
The only way this can be at least $b(2b-1)$, producing a
forbidden middle sum, is $X$ odd and $Y=2b-2$. In even bases
$X+Y+2=2b$ rules this out. In odd bases $X\ge3$ and (1)
give $Z=b-1$. The code would then be odd. This proves that
each allowed halving yields a valid, admitted triple.
The converse depth bound follows by doubling the positive outer
sum at least once per step. This proves the exact depth limit.
Together with the ratio-two interval it also proves disjointness
of the chains.

## Evidence and reproduction

* [FiveChains](../formal/FiveChains.lean) proves the invariant
  and uniqueness, [FiveCode](../formal/FiveCode.lean) the single
  step, and [FiveDepth](../formal/FiveDepth.lean) the arbitrary
  iterate and existence tests.
* [FiveRoots](../formal/FiveRoots.lean) proves the rows in both
  directions. `FiveRoots.membership` includes arrival times.
  `FiveRoots.complete` combines widths three through six with
  $A_b$ itself, excluding all other widths. It expresses
  membership in $E_b$ entirely by digit shapes and integer equations.
* [The GMP program](../scripts/five_chains.cpp) enumerates the
  [five growth cases](mersenne-ancestors.md) and halves codes.
  Its point query uses the table directly. The [Python check](../scripts/verify_five_chains.py)
  uses the exact depth limit, ordinary additions and the independent
  [carry inversion](six-ancestors.md#inverse-search).

~~~sh
cmake -S . -B build/native -DCMAKE_BUILD_TYPE=Release
cmake --build build/native --target five_chains short_ancestors
printf '10 0\n7 1\n10 2 27972\n' | build/native/five_chains
python3 -B scripts/verify_five_chains.py --bin-dir build/native
~~~

Input is one query per line in decimal. Mode 0 prints summaries,
mode 1 adds each class and mode 2 takes an input integer and returns
its exact depth or $-1$ for nonmembership. An `H` line contains width,
depth, three sums (double the center here), first positive palindrome
time through the target or zero for none, multiplicity and least
input. `W` gives a width followed by class count, integer count,
least input and the counts of clear paths at positive times and
including step zero. `E` gives the totals including the target.
The two clearance counts concern only the incoming path.

The [detailed report](../results/five_chains.json) compares 120,823 rows
and their times in 4,137 bases, including all bases 2 through
4096. It checks 18 larger bases up to $2^{521}-1$ and 1,956,031
point queries. The latter include every integer from 0 to $A_b+1$
in bases 2 through 9. See [the counts](ancestor-counts.md)
for closed forms on both sides of powers of two. The separate
[interval audit](../results/inverse_interval.json) checks the
two C++ engines row by row for all 23,066,610 classes across
bases 2 through 1,048,576, including both times and independent
multiplicities.
