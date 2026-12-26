# First palindromes on the way to the seven-digit target

**English** · [简体中文](entrance-times.zh-CN.md) · [Topic index](topics.md)

Fix $b\ge2$ and $`T_b(n)=n+\mathrm{rev}_b(n)`$. Write
```math
A_b=[1,0,b-1,b-2,b-1,0,0]_b,\qquad
E_b=\{n>0:T_b^a(n)=A_b\text{ for some }a\ge0\}.
```
All paths continue through palindromes. The arrival time $a$ is unique
because the orbit is strictly increasing. Say the incoming path is
**clear** if none of steps 1 through $a$ is palindromic. Step zero is
unrestricted. The predicate $L_1$ tests all positive steps, $L_0$
also tests step zero. See the [definition and minima](positive-steps.md).

| Width of a member of $E_b$ | How far to test for a positive hit on the incoming path |
| ---: | --- |
| 1 or 2 | No such member |
| 3 or 4 | Step 1 suffices |
| 5 | At most $\lceil\log_2 b\rceil+3$ steps, with unbounded delays over all bases |
| 6 | Steps 1 and 2 suffice |
| 7 | Only $A_b$ itself, at arrival time zero |

Cap the test at $a$. A clear path tells us precisely what remains to
be checked, via [`SixSteps.continue_iff`](../formal/SixSteps.lean).
```math
n\in E_b\quad\Longrightarrow\quad
L_1(n)\ \iff\ \text{clear path from }n\ \land\ L_0(A_b).
```
Indeed the path gives all positive times up to arrival, and the orbit
of $A_b$ gives the rest. This also works for $a=0$ since $A_b$ itself
is asymmetric. Under $L_0$ add the requirement that $n$ be asymmetric.

## Universal criteria

In every even base, all paths from $E_b$ are clear. The
[even-base classification](even-entrance.md) places any palindromic
member at the largest possible depth. No other input can reach it
at a positive time before $A_b$. In an odd base $b=2d+1$ take
$`[d,d,d,0,0]_b`$. Its first iterate $`[d,d,2d,d,d]_b`$ is a palindrome.
It belongs to the depth-two class of $E_b$. Thus in every base,
```math
\begin{aligned}
 (\forall n\in E_b,\ L_0(n)) &\iff b\text{ is a power of two},\\
 (\forall n\in E_b,\ L_1(n)) &\iff b\text{ is even and }L_0(A_b).
\end{aligned}
```
The strict statement is `EvenEntrance.all_safe_iff`. The second is
[`VanLandingham.all_iff`](../formal/PositiveSteps.lean).
The fate of $A_b$ for arbitrary even $b$ is left open.

In decimal, $A_{10}$ first produces a palindrome at step 10. The
positive first hit from any member of $E_{10}$ is exactly $a+10$
and its value is $4964444694$. Of the 921 inputs, 1, 810, 90 and 20
have positive first hits at times 10, 11, 12 and 13 respectively.
The only change on counting time zero is to move 27972 from 13 to 0.

## Three and four digits

The [five short classes](mersenne-ancestors.md) occur precisely at
$b=2^j-1$, $j\ge2$. With $d=(b-1)/2$, the following table gives
the positive test. At width three the second parameter is the
center digit. At width four it is the inner sum.

| Digits | Parameters | First positive step on the way to $A_b$ |
| ---: | --- | --- |
| 3 | $(2d,d)$ | 1, producing $`[2d,2d,2d]`$ |
| 3 | $(4d,2d)$ | 1 when $b=3$, otherwise clear |
| 4 | $(d,2d)$ | 1, producing $`[d,2d,2d,d]`$ |
| 4 | $(2d,4d)$ | Clear |
| 4 | $(3d,4d)$ | Clear |

In the second row the next word is $`[1,2d,2d,2d-1]`$ and has
the fourth row's sums. In the last two rows the next five-digit
word is asymmetric and enters the six-digit A rows through one
or two further asymmetric steps. [ShortSteps.lean](../formal/ShortSteps.lean)
checks the digit identities and the one-step criterion.

The number of short inputs clear at positive times is
$3d+2-\mathbf1_{b=3}$, by the multiplicities of the last two rows
and the second. For strict clearance the count is $3d$. Indeed one
splitting of the fourth row is palindromic, as is the only splitting
of the second. No fifth-row splitting is palindromic because $3d$
is odd. These are counts of clear paths, independent of the fate of $A_b$.

## Six digits

Use $(x,y,z)$ for the sums of the outer, middle and inner pairs.
Restrict attention to the [admitted rows](six-ancestors.md) and put
$d=\lfloor b/2\rfloor$. The path is clear exactly when
```math
y=b-1 \quad\lor\quad y=3d+1 \quad\lor\quad
(2x=d,\ y=3x,\ z=5x).
```
This selects R, all A and B rows, and the first E row if present.
All other admitted rows produce a palindrome at step 1 when
$`\max(x,y,z)<b`$, and at step 2 otherwise.

For a six-to-six step, all three output pair sums must be even
if the result is palindromic. In the five transition equations
only the carry-free one can do this. Conversely if all sums are
below $b$ the result is $`[x,y,z,z,y,x]`$. The selected rows send
a nonpalindrome to the target or to another selected row. Among
the other rows the only one that can pass the first test is F.
Its next sums belong to D and lie below $b$. The proof
[SixSteps.lean](../formal/SixSteps.lean) also covers even bases,
where R is the entire list.

## Five-digit membership

The [integer coordinate](five-chains.md) gives the full set of
five-digit inputs and their arrival times. It also explains why
the six-digit rule cannot be used one width earlier. As long as
the width stays five on a path to $A_b$, the next word is a
palindrome exactly when both new pair sums are even. Indeed the
two digit differences equal the two carry bits in the doubling
formula. These bits can vanish together only after several steps
in the following family.

## A five-digit family with two prescribed hits

Let $k\ge0$, $h=2^k$, and
```math
b=(2h-1)(8h^2+1),\qquad
n=[1,b+1-8h,8h-3,b-1,0]_b.
```
Then $n$ has five digits, and
```math
T_b^{4k+6}(n)=A_b,\qquad
P_b(T_b^i(n))\iff i\in\{2k+2,3k+3\}\quad(0\le i\le4k+6),
```
where $P_b$ means palindrome. These are the only two palindromes
through the target. The first one still has five digits. Starting
instead at any step $`0\le i<2k+2`$ gives a nonpalindromic five-digit
input whose first positive hit is at $2k+2-i$. In a **single** base
this realizes every delay from 1 through $2k+2$.

| $k$ | $b$ | First | Second | Arrival |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 9 | 2 | 3 | 6 |
| 1 | 99 | 4 | 6 | 10 |
| 2 | 903 | 6 | 9 | 14 |
| 3 | 7,695 | 8 | 12 | 18 |
| 4 | 63,519 | 10 | 15 | 22 |
| 5 | 516,159 | 12 | 18 | 26 |

**Proof.** For this paragraph change coordinates. For a five-digit
word $`[u,v,w,p,q]`$ put $(X,Y,Z)=(u+q+1,2b-v-p,w+1)$.
All splittings have the same next word. The three identities
used in [FiveDelay.lean](../formal/FiveDelay.lean) follow by carrying
the sums from the units digit.

| Conditions | Next digits or action | Next triple |
| --- | --- | --- |
| $`X<b,\ Y\le b,\ 2Z\le b`$ | $`[X,b-Y,2Z-1,b-Y,X-1]`$ | $(2X,2Y,2Z)$ |
| $`X<b,\ Y\le b,\ 2Z>b`$ | $`[X,b-Y+1,2Z-b-1,b-Y,X-1]`$ | $(2X,2Y-1,2Z-b)$ |
| $`X\le b,\ Y>b,\ 2Z\le b+1`$ | Palindrome $`[X-1,2b-Y,2Z-2,2b-Y,X-1]`$ | $(2X-1,2Y-2b,2Z-1)$ |

At $2Z=b+1$, the last two rows use disjoint conditions on $Y$.
The first two produce different endpoints. A run of $j$ doublings
is certified by $`2^jX<b,\ 2^jY\le2b,\ 2^jZ\le b`$.

Start at $(2,8h,8h-2)$. Double $2k$ times, then use the second
and third rows in sequence. Put $W=8h^2-4h$. The first palindrome
has triple $(8h^2-1,16h^2-4h,W+1)$. Double $k$ more times and
use the third row, obtaining $(b+W,W+2,b)$ at the second palindrome.
Substitution of $b=16h^3-8h^2+2h-1$ and $1\le h\le h^2\le h^3$
checks each inequality, including the empty doubling runs at $k=0$.

The next word is $`[1,W,b-W-1,b-1,b-W-1,W-1]`$. Its sums are
$(W,b-1,2b-2-W)$ in six-digit coordinates. The relation
$(b+1)/2=(W+1)2^k$ places it in row A at depth $k+2$.
It is asymmetric and the six-digit criterion applies. This completes
the path and the exact timing proof.

## The logarithmic bound

For $b\le2^m$ an orbit starting with at least four digits gains at
least one digit within $m+1$ additions. During each step of constant
width the outer sum at least doubles. It starts positive and is
always less than $2b$, so $m+1$ such steps are impossible.
This is formalized using the existing carry walk in
[EntranceBound.lean](../formal/EntranceBound.lean).

Suppose an incoming path is longer than $m+3$. The three- and
four-digit cases are already settled. Starting with at least five
digits, at time $m+1$ the input must have six digits. Every strict
predecessor of $A_b$ has at most six. The next two steps suffice
by the six-digit criterion. Hence the whole path is clear if and
only if its first $\min(a,m+3)$ steps are clear.

In the example family $`2^{3k+3}<b<2^{3k+4}`$. Thus the largest
positive first-hit time through the target, maximizing over bases
up to $B$ and all their ancestors, grows as $\Theta(\log B)$.
For the lower bound take the largest $k$ with $2^{3k+4}\le B$.
Nothing here assigns a uniform logarithmic bound to trajectories
after they have passed $A_b$.

## Independent finite checks

The [native inverse search](../scripts/short_ancestors.cpp) constructs
the actual next digits for each carry assignment. A child inherits
its successor's first positive time plus one unless the successor
is a palindrome or no hit is present. Modes 2 and 3 emit individual
times and histograms. Zero in the output means clear through $A_b$.
The input $A_b$ itself is excluded from these counts.

The [report](../results/entrance_times.json) counts **23,066,610
classes** over bases 2 through 1,048,576. The unique class with a
first hit as late as 12 is the displayed family at $k=5$. Counts
here are of distinct reflected sums, before multiplying by the
number of digit splittings. A [second implementation](five-chains.md)
agrees on every class and time in this interval. The
[weighted histogram](../results/inverse_interval.json) counts 255
inputs in that single class. See [the exact difference](ancestor-counts.md#aggregating-the-convention-change)
between the two conventions. In 184 selected bases the
[Python verifier](../scripts/verify_entrance_times.py) independently
replays integer trajectories for each row. In bases 2 through 9 it
also compares the first hits of individual integers. It checks the
family at 24 parameters through $k=100$, using unrestricted integer
arithmetic beyond the fixed-width radix limit. The separate
[GMP replay](../results/five_chains.json) includes the long examples
at $k=24,32,48,64,100$ in the complete inverse sets.

~~~sh
python3 -B scripts/verify_short_ancestors.py
python3 -B scripts/verify_entrance_times.py
~~~
