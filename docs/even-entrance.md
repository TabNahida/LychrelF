# When does the entire inverse orbit avoid palindromes?

**English** · [简体中文](even-entrance.zh-CN.md) · [Topic index](topics.md)

For **every** integer base $b\ge2$, let
```math
A_b=[1,0,b-1,b-2,b-1,0,0]_b,\qquad
E_b=\{n>0:\exists t\ge0,\ T_b^t(n)=A_b\}.
```
Here $`T_b(n)=n+\mathrm{rev}_b(n)`$ continues even through a
palindrome. This note uses the **strict** test from time zero.
Under [VanLandingham's convention](positive-steps.md), which tests
positive steps only, the universal criterion instead requires an
even base and an infinitely avoiding target.

**Theorem.** The following three conditions are equivalent.

1. $b$ is a power of two.
2. $E_b$ contains no palindrome.
3. Every member of $E_b$ is a strict Lychrel number in base $b$.

The equivalence is specific to this target. It places no restriction
on the existence of Lychrel numbers outside $E_b$. For instance,
base three has [explicit Lychrel numbers](formal-suite.md).
The [full classification in all bases](five-chains.md) and
[positive-time analysis](entrance-times.md) extend this result.

### A witness in every other base

Write $b=q2^m$ with $q$ odd and $m\ge0$. If $q=1$, the
[power-of-two proof](power-entrance.md) gives condition 3, which
implies 2 by taking time zero. If $`q>1`$, put $u=(q-1)/2$ and
$v=b-1-u$. The integer
```math
[u,v,b-1,v,u]_b
```
is a canonical palindrome. Its outer digit sum is $q-1$ and its
second sum is $2b-1-q$. From the five-digit row with parameter $t$
in the power-of-two proof, those sums give the next parameter $2t$
when $`t<b`$. This elementary addition is valid also for odd $t$.
After $m$ doublings one reaches the row $t=b$, which takes two
more additions to reach $A_b$. For odd $b$ the initial row already
has $t=b$. Thus condition 2 implies 1.

### Full classification in even bases

Now let $m\ge1$. The seven- and six-digit cases of the
[inverse proof](power-entrance.md#entire-inverse-orbit) use only that
$b$ is even. For the five-digit row one needs a parity argument
that also works when the parameter is odd.

For a five-digit parent, the target's middle output $b-1$ forces
incoming carry one because the uncarried middle sum is even and
$b$ is even. Thus the second low column carries out. The low outer
column did not carry, since the parent and target have the same width.
The second pair of input digits must therefore sum to at least $b$.
The high second column also carries out. This forces $H=1$ into
the leading column and hence $2q_0+1=t-1$, where $q_0$ is the outer
sum of the parent. In particular $t$ must be even. The earlier proof
then gives the preceding parameter $t/2$. The argument excluding
four-digit parents uses only $t=b$ or $2t\le b$, both valid here.

Consequently the entire inverse orbit consists of $A_b$, the
$b(b-1)^2$ six-digit parents and all five-digit rows with
$t=q2^i$, $0\le i\le m$, $t\ge2$. The row $t=1$ would be empty.
At time $m-i+2$ the number of inputs is $t(t-1)$. The minimum
is $b^4+b^3-2$ by the same leading-digit comparison. Summing the
geometric series gives
```math
F_b=\sum_{i=0}^{m}q2^i(q2^i-1)=\frac{4b^2-q^2}{3}-2b+q,
\qquad
|E_b|=1+b(b-1)^2+F_b
     =\frac{3b^3-2b^2-3b+3+3q-q^2}{3}.
```

When $`q>1`$ the witness above is the **only** palindrome in $E_b$.
The other five-digit rows have odd outer sum and the six-digit row
has odd second sum. In the exceptional row both pairs must split
equally, forcing the witness. It occurs at depth $m+2$, the greatest
possible depth, so no other member can encounter it en route to
$A_b$. Consequently for $n\in E_b$,
```math
n\text{ is Lychrel}\quad\Longleftrightarrow\quad
n\ne\mathrm{rev}_b(n)\ \text{ and }\ A_b\text{ is Lychrel}.
```

### Decimal application

$A_{10}=1098900$ has exactly **921** ancestors including itself.
The least is $10998$. The sole initial palindrome is $27972$.
After ten additions $A_{10}$ reaches $4964444694$ with no earlier
palindrome. Thus the distribution of **first** hits is completely
determined.

| Time to $A_{10}$ | Inputs | First palindrome, counting time zero |
| ---: | ---: | --- |
| 0 | 1 | Step 10 |
| 1 | 810 | Step 11 |
| 2 | 90 | Step 12 |
| 3 | 20 | Step 13 for 19 inputs and step 0 for 27972 |

This calculation has no bearing on whether 196 ever reaches a palindrome.

### Verification

The [classification](../formal/PowerAncestors.lean) and
[closed count](../formal/PowerCount.lean) include every even base.
[EvenEntrance](../formal/EvenEntrance.lean) proves the equivalence in
all bases, the exception in even bases and the exact decimal statements.
The [formal suite](formal-suite.md) exports these results. The
[integer scan](../scripts/verify_power_ancestors.py) uses the same
terminal criterion as for powers of two. It [checks](../results/power_ancestors.json)
39 even bases, including all through 64, with 387,673,225 sum vectors
covering 342,365,507,003,417 positive starts below seven digits.
Every positive integer up to $A_b$ is also checked directly in bases
2, 4, 6, 8 and 10. See [entrance tensors](entrance-tensor.md) for
a use of the exact five-digit classification.
