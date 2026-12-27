# The full ancestry of a 1,598-digit quinary target

**English** · [简体中文](quinary-basin.zh-CN.md) · [Topic index](topics.md)

The [1,592-digit start](../results/quinary_earlier.txt) $v$ reaches a
1,598-digit number $y=T^{14}(v)$. There are more than
$5.74\times10^{569}$ distinct **1,592-digit** inputs reaching $y$.
Every proper ancestor has 1,592 to 1,597 digits. All arrive within 14 steps.
All of these numbers avoid palindromes forever, including the starting value.
Here $T$ reverses the base-five digits and adds, with no padding.

The [smallest ancestor](../results/quinary_basin_min.txt) reaches $y$ in
12 steps. This minimum is local to $y$. The [1,590-digit start](../results/quinary_span.txt)
joins the same trajectory farther along.

## 1. Where the paths meet

Let $u$ be the 1,590-digit seed, $a$ the minimum above and
$z$ the earlier [1,595-digit seed](../results/quinary_short.txt).
All four enter the [same infinite family](quinary.md).

```math
T^{12}(a)=T^{14}(v),\qquad T^{28}(u)=T^{25}(v),\qquad T^{38}(v)=T^{30}(z).
```

```math
T^{64}(a)=T^{69}(u)=T^{66}(v)=T^{58}(z)=W(0).
```

The [length of the orbit from $v$](../formal/QuinaryEarlyTimes.lean)
increases by ten every 22 steps starting at step zero.
For $D=1592+10q+r$ with $q\ge0$ and $0\le r<10$, the first visit to $D$ digits
occurs at $22q+t_r$. The onset for $u$ differs, as the
[width table](quinary.md#2-lengths-step-counts-and-the-scope-of-the-result) explains.

| $r$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $t_r$ | 0 | 3 | 6 | 8 | 10 | 11 | 14 | 18 | 20 | 21 |

## 2. The first image has only one generation of ancestors

Write $h=T(v)$. Its first two digits are `13` and its last digit is `1`.
A 1,591-digit input would have outer sum $q\le8$ with $q\equiv1\pmod5$,
so $q\le6$. Its 1,589-digit middle $M$ contributes at most
$5(2\cdot5^{1589}-2)$. Thus its image is at most
$6(5^{1590}+1)+5(2\cdot5^{1589}-2)<8\cdot5^{1590}\le h$.
Smaller inputs cannot reach the required width, and larger ones cannot shrink.

At width 1,592 the output fixes a [unique list of opposite sums](quinary-fibers.md).
Of its 796 pairs, 118, 123, 183, 225 and 147 admit respectively one to five splits.
Of the sums, 349 sums are odd. Every split avoids a palindrome. In base five
$T(n)\equiv2n\pmod4$. Since $h\equiv2\pmod4$, every predecessor is odd
and has no predecessor itself. Hence the exact number of proper ancestors is

```math
2^{573}3^{183}5^{147}>3.56\times10^{362}.
```

[Lean](../formal/QuinaryEarlyRoots.lean) proves the width exclusion, depth and
bijection for this first image. Use `--index` below to retrieve a split in increasing order from index zero.

## 3. Fourteen inverse steps

The [complete table](../results/quinary_basin.json) stores $y$, every nonempty
history and exact decimal counts. A history reads backwards from the target.
A one means the input to that addition had one fewer digit than its output.
There are 18 histories. Their lengths give the following arrival times.

| Input digits | Steps | Proper ancestors, rounded |
|---:|---:|---:|
| 1592 | 12, 13, 14 | $5.74548\times10^{569}$ |
| 1593 | 9, 10, 11 | $9.14070\times10^{562}$ |
| 1594 | 7, 8, 9 | $2.64578\times10^{556}$ |
| 1595 | 5, 6, 7 | $6.70245\times10^{539}$ |
| 1596 | 4, 5, 6 | $7.04420\times10^{532}$ |
| 1597 | 1, 2, 3 | $7.22861\times10^{437}$ |

For each history a directed acyclic graph reads opposite sums from outside in.
Its last vertex specifies a set of possible center digits or the empty gap.
To prepend one addition with growth $`g\in\{0,1\}`$, write the interior constraint as

```math
S(X)+a\,5^{|X|}+c=[Y],\qquad |Y|-|X|=g,\qquad S(X)=[X]+[X^*].
```

Brackets mean value, star means fixed-width reversal. Initially $a=c=0$.
Given the next image pair with sum $r$, choose its high and low digits $H,L$,
and the new low carry $c'$. The source sum and new correction must be

```math
H+L=r,\qquad q=L+5c'-c,\qquad a'=q+5a-5^gH .
```

Require $0\le q\le8$, $-1\le a'<5^g$ and $`c'\in\{0,1\}`$.
These cut bounds follow from the remaining interior equation and
$0\le S(X)<2\cdot5^{|X|}$. At the outermost cut $q>0$ and growth forces $H=1$.
At the last zero or one digit, check the entire remaining equality directly.
Equal continuations share a vertex. Every other branch dies, including
both possible extensions of every leaf of the history tree.

**Why the counts add.** For a fixed input width, its sum list and center
determine its entire first image. That image fixes every later word and every cut.
So even if several arrows carry the same sum, no accepted full profile is counted twice.
Each arrow has the [split weight](quinary-fibers.md#1-why-the-output-fixes-every-opposite-sum)
for its position. Multiply along paths and sum at forks. Positive inputs increase
strictly, so the same input cannot hit $y$ at two times. For the minimum,
compare the high digit, then the rank of the shorter interior, then the low digit.
Each profile has at least 14 odd sums. This excludes palindromes at every
earlier time, and $y$ already lies on the certified orbit.

## 4. What is verified

[C++](../scripts/quinary_entrance.cpp) finds $v$ and $u$ with limited search.
The [forward proof for $v$](../formal/QuinaryEarlier.lean) and [the one for $u$](../formal/QuinarySpan.lean) need only the saved digits.
[Lean](../formal/QuinaryBasinMin.lean) also checks the minimum's forward orbit.
The exhaustive count and minimality for $y$ use a separate unpruned search.
[Python](../scripts/quinary_basin.py) reconstructs all allowed arrows from the
output digits, checks empty branches, evaluates the counts and compares the method
with direct enumeration of all 3,124 positive targets up to five digits.

```sh
xmake -b quinary_entrance
python3 -B -I scripts/quinary_earlier.py --search --lean
python3 -B -I scripts/quinary_earlier.py --index 0
python3 -B -I scripts/quinary_basin.py --small --audit
python3 -B -I scripts/quinary_span.py --search --lean
```
