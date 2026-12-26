# Three- and four-digit ancestors characterize Mersenne bases

**English** · [简体中文](mersenne-ancestors.zh-CN.md) · [Topic index](topics.md)

For ordinary reverse-and-add $`T_b(n)=n+\mathrm{rev}_b(n)`$, fix
```math
A_b=[1,0,b-1,b-2,b-1,0,0]_b,\qquad
E_b=\{n>0:\exists t\ge0,\ T_b^t(n)=A_b\}.
```
The iteration in this definition continues through palindromes.
We count $A_b$ itself. Lists of digits run from most to least significant.

## The short-input theorem

For **every integer base $b\ge2$**,
```math
E_b\cap[1,b^4)\ne\varnothing
\quad\Longleftrightarrow\quad
b=2^k-1\quad\text{for some } k\ge2.
```
There is no primality condition. In these bases set $d=(b-1)/2$.
The least member of the entire $E_b$ is
```math
[1,d,b-2]_b=b^2+db+b-2.
```
It reaches $A_b$ after $k+4$ additions. There are exactly $b$
three-digit ancestors, $db+3d+1$ four-digit ancestors and no
shorter ones, giving $(b^2+4b-1)/2$ inputs below $b^4$.

Every three-digit ancestor has a palindrome at step zero or one.
This excludes them under the strict convention. For the positive-time
test the second three-digit row passes through $A_b$ without a
positive hit if $`b>3`$. See the [first-hit analysis](entrance-times.md)
and the [power-of-two criterion](even-entrance.md) for the strict test.

| $b$ | Least member of $E_b$ in decimal | Steps to $A_b$ | Three digits | Four digits | Total below $b^4$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 13 | 6 | 3 | 7 | 10 |
| 7 | 75 | 7 | 7 | 31 | 38 |
| 15 | 343 | 8 | 15 | 127 | 142 |
| 31 | 1,455 | 9 | 31 | 511 | 542 |
| 63 | 5,983 | 10 | 63 | 2,047 | 2,110 |

For orientation, the full base-three trajectory to the target is
$13,26,52,104,312,520,936$ in decimal. The first term is already
a ternary palindrome. The target is reached only because the
iteration is allowed to continue.

## The five short classes

Use $`[u,v,w]_b`$ or $`[u,v,w,z]_b`$ with $`u>0`$ and all digits below $b$.
The pairs in the table are **sums** of opposite digits, except for
an unpaired center where the digit itself is used. Every admissible
splitting has the indicated arrival time.

| Input | Pair of parameters | Required values | Multiplicity | Steps |
| --- | --- | --- | ---: | ---: |
| Three digits | $(u+w,v)$ | $(2d,d)$ | $2d$ | $k+4$ |
| Three digits | $(u+w,v)$ | $(4d,2d)$ | 1 | $k+3$ |
| Four digits | $(u+z,v+w)$ | $(d,2d)$ | $db$ | $k+3$ |
| Four digits | $(u+z,v+w)$ | $(2d,4d)$ | $2d$ | $k+2$ |
| Four digits | $(u+z,v+w)$ | $(3d,4d)$ | $d+1$ | $k+3$ |

The first row maps to $`[2d,2d,2d]_b`$, the second row's unique
palindrome. A leading one in the first row determines the least
member. Distinct input widths and distinct sums separate the rows.

## Why a short input forces a Mersenne base

The [even-base classification](even-entrance.md) already excludes
all shorter inputs in even bases. In odd bases write $b=2d+1$.
An addition preserves the width or increases it by one. Thus a
short input must pass through widths five and six.

For a five-digit word $`[u,v,w,p,q]`$ write $(x,y,z)=(u+q,v+p,w)$.
The alternating digit sum is $x-y+z$. A four-digit word and its
reverse are negatives modulo $b+1$. After a step from width four
the result is divisible by $b+1$. During all further five-digit
steps divisibility persists, since reversal preserves the residue.
By the digit bounds the alternating sum is in
$`\{-(b+1),0,b+1,2(b+1)\}`$.

One additional restriction matters. A five-digit state on this
path cannot satisfy all of
```math
x>b,\qquad x-y+z=b+1,\qquad x,y,z\ \text{all even}.
```
On the step from four digits the new leading digit is one, so
$x\le b$. For a preceding five-digit word with unchanged width,
the even outer sum forces zero carry into the leading digit.
Neither occurrence of the second pair then carries out. Its even
output sum forces zero carry from the center. The three parameters
of the parent must be $(x/2,y/2,z/2)$, with alternating sum
$(b+1)/2$, contradicting divisibility. Without this restriction,
the five-digit row $(6,2,2)$ in base five passes the residue test.

Call the combined test $K$. For a five-to-six-digit step let
$i,j,l,m$ be the carries out of the first four columns in order
from the right. The required outgoing carry from the fifth is one.
Writing the six-digit output sums as $(X,Y,Z)$ gives
```math
X=1+x-bi,\quad Y=x+y+i+m-b(1+j),\quad
Z=y+2z+j+l-b(l+m).
```
The [six-digit row classification](six-ancestors.md) describes every
possible $(X,Y,Z)$. For the root $(b,b-1,b-2)$ the only five-digit
input sums have $x=y=z=b-1$, failing $K$. Every other row has
$`X<b`$, so $i=1$. There are just five cases. In each case
$x=X+b-1$.

| Test on $y$ | Center test | $Y$ | $Z$ |
| --- | --- | --- | --- |
| $`y+1<b`$ | $`2z<b`$ | $x+y+1-b$ | $y+2z$ |
| $`y+1<b`$ | $2z\ge b$ | $x+y+1-b$ | $y+2z+1-b$ |
| $y+1=b$ | $`2z+1<b`$ | $x+y+1-2b$ | $y+2z+1$ |
| $y\ge b$ | $`2z+1<b`$ | $x+y+2-2b$ | $y+2z+1-b$ |
| $y+1\ge b$ | $2z+1\ge b$ | $x+y+2-2b$ | $y+2z+2-2b$ |

Substitution of the six-digit rows and $K$ leaves just
```math
(x,y,z)=(b,b-2,b-1),\qquad
(X,Y,Z)=(1,2d,4d-1).
```
This finite linear elimination is the `rise_unique` lemma in
[the Lean source](../formal/Mersenne.lean). The latter triple is
the $A(1)$ row of the six-digit table. Its scale equation is
$d+1=2\cdot2^i$, giving $b+1=2^{i+2}$.

For clarity, the elimination for the long $A$ branch uses
$`Y=2d,\ Z=4d-X`$. Its three possible five-digit rows have
$(y,z)=(2d-X,d),(2d-X,2d),(4d-X,2d)$ with $x=2d+X$.
The alternating sums are $2X+d,2X+2d,2X$ respectively. In
the first case $2X=d+2$ can occur only at $X=d=2$, excluded by
the even-parameter rule. The second gives $X=1$, and the third
never works. The same five linear cases handle the other branches.
The Lean proof allows larger sets of rows on several of them.

## Tracing the last few steps in both directions

The only five-digit rows satisfying $K$ that can occur between
a short input and the target are
```math
G=(b,b-2,b-1),\qquad H=(d,3d,2d).
```
To check necessity, solve the same-width equations for a parent
$(x,y,z)$ of $(X,Y,Z)$,
```math
X=2x+m,\qquad Y=2y+l-b(j+m),\qquad Z=2z+j-bl.
```
The low outer column has no carry. For the surviving $G$ or $H$,
the only parent obeying $K$ is $H$ leading to $G$. Solving the
four-to-five equations gives the middle and last four-digit
rows of the table. The other four-digit row leads to the middle
one. Solving the remaining three- and two-digit equations closes
the list. These are `five_closed`, `five_enter`, `backward_four`
and `backward_three`. Backward induction over any number of steps
uses `covers` and `short_only`. No maximum path length is assumed.

Conversely, at width four the first row goes to the second, the
second gives $G$ and the third gives $H$. The second three-digit
row gives the second four-digit row. The next steps are
$H\to G\to A(1)$. At width six the parameter goes from $x$
to $2x+1$ until $x=d$, followed by the root and then the target.
The resulting depths are exactly the five in the table.
Positive trajectories strictly increase, so a target cannot
be visited twice.

## Checks

The [joint export](formal-suite.md) includes `short_iff`, `least`,
`existence`, `early` and `exact_count`. The last builds a list,
proves that it is duplicate-free, proves an equivalence between
membership and the ordinary hitting condition below $b^4$, and
checks the exact length.

The [native inverse search](../scripts/short_ancestors.cpp) independently
covers all bases 2 through 1,048,576. It finds exactly 19 bases
with short ancestors, with 38 three-digit and 57 four-digit rows.
The [independent integer check](../scripts/verify_short_ancestors.py)
also compares all positive inputs through the target in bases
two through nine. See the [report](../results/short_ancestors.json)
and the [inverse search equations](six-ancestors.md#inverse-search).
