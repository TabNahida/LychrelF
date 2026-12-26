# An exact entrance and its full inverse orbit in every power-of-two base

**English** · [简体中文](power-entrance.zh-CN.md) · [Topic index](topics.md)

## Statement

Take $b=2^m$ with $m\ge1$. Reverse the canonical base-$`b`$ numeral
of a positive integer, retaining zeros for digit comparisons. Write
$T(n)=n+\mathrm{rev}_b(n)$ and $\ell(n)$ for the digit count.
All digit lists below are most significant first. Put
```math
s=b^4+b^3-2=[1,0,b-1,b-1,b-2]_b,\qquad
A=[1,0,b-1,b-2,b-1,0,0]_b.
```

1. The orbit of $s$ never contains a palindrome, including at time zero.
   It reaches $A$ after two additions. At every $t\ge0$ its width is

   $$\ell(T^{2+t}(s))=7+\left\lfloor\frac{t}{m+1}\right\rfloor.$$

   Thus the lower asymptotic growth bound $1/(m+1)$ from
   [one pair of digits](universal-exterior-growth.md) is attained by
   an actual Lychrel trajectory in each of these bases.
2. The set $`E=\{n>0:\exists t\ge0,\ T^t(n)=A\}`$ contains exactly

   $$\frac{3b^3-2b^2-3b+5}{3}$$

   distinct integers. Its least member is $s$. The longest time to
   reach $A$ is $m+1$. Every element of $E$ avoids palindromes forever.
   The definition includes $A$ itself and has no bound on $t$.

| $b$ | $s$ | $A$ | Cardinality of $E$ | Members by first arrival time, starting at 0 |
| ---: | ---: | ---: | ---: | --- |
| 2 | 22 | 84 | 5 | 1, 2, 2 |
| 4 | 318 | 5,040 | 51 | 1, 36, 12, 2 |
| 8 | 4,606 | 294,336 | 463 | 1, 392, 56, 12, 2 |
| 16 | 69,630 | 17,821,440 | 3,911 | 1, 3,600, 240, 56, 12, 2 |

The minimum concerns the displayed seven-digit word. A smaller
integer might enter the trajectory later or belong to a different
family. The counts include different seeds whose orbits merge. No
priority claim is made. The binary and base-four seeds and the
underlying [power-of-two family](power-of-two-family.md) have been
studied previously.

## Forward orbit

The first intermediate word is $`[1,0,0,b-2,b-1,b-1]_b`$. Its second
and penultimate digits differ, and its image is $A$. These two
additions work in every base $b\ge2$.

Use the $`A_k,P_{k,t},H_k,D_k,Q_{k,t}`$ words from the
[phase proof](power-of-two-family.md#2-the-complete-phase-words).
Their digit identities extend to $k=1$ because a run of length
$k-1=0$ is empty and its place-value factor is one. The comparisons
of the first or second digits with their opposite digits still apply.
Our $A$ is $A_1$. In binary the $P$ chain is empty.

Starting at $A_k$ the first $m+1$ states, through $H_k$, have length
$2k+5$. The next $m+1$ states, from $D_k$ through $Q_{k,b/2}$,
have length $2k+6$. Next comes $A_{k+1}$. This proves the exact
width formula and avoidance.

## Entire inverse orbit

For a word of width $w$, let $q_i$ be the sum of the digits at
offset $i$ from its two ends, starting with $i=0$. Count the
central digit twice for odd $w$. The image depends only on these
sums. In the following table the first row is a singleton. All
other rows specify **every** canonical splitting of the given sums.

| Width | Condition | Time to $A$ | Count |
| ---: | --- | ---: | ---: |
| 7 | $A$ itself | 0 | 1 |
| 6 | $`(q_0,q_1,q_2)=(b,b-1,b-2)`$ | 1 | $b(b-1)^2$ |
| 5 | $`(q_0,q_1,q_2)=(t-1,2b-1-t,2b-2)`$, $t=2^i$, $1\le i\le m$ | $m-i+2$ | $t(t-1)$ |

In the last row the middle digit is $b-1$. At $t=b$ every
splitting produces the six-digit intermediate word above. For
$`t<b`$ the image is
```math
[t,b-t,b-1,b-1-t,t-1]_b,
```
a member of the row with parameter $2t$. In each row either the
first digits disagree with their opposites or an opposite sum is
odd. This proves avoidance before arrival. Positive trajectories
are strictly increasing, so a visit to $A$ is unique.

To prove completeness, a parent of a $w$-digit target has width
$w$ or $w-1$, as both summands are below the next power of $b$
and the sum never decreases. In one column a sum $q$ with incoming
carry $c$ gives digit $q+c-bC$ with $`C\in\{0,1\}`$. We use $H$
for the carry entering the leading column. In every case
$1\le q_0\le2b-2$.

* **Target $A$.** A seven-digit parent would require a low zero,
  hence $q_0=b$ and an extra output digit. From six digits the low
  zero forces $q_0=b$, the next low zero gives $q_1=b-1$, and
  the third low digit $b-1$ gives $q_2=b-2$. The high columns agree.
* **A six-digit target in the table.** With a six-digit parent
  there is no overflow. The target outer sum $b$ gives
  $2q_0+H=b$, so $q_0=b/2$ and $H=0$. The next pair has target
  sum $b-1$. The high column cannot carry out, so $`q_1<b`$
  and the low column cannot carry out either. Odd parity forces
  $q_1=b/2-1$ with incoming high carry one. The two central
  columns then have zero incoming low carry and high outgoing
  carry one. This requires $q_2\ge b$, giving central output
  sum $2q_2+1-2b$, of the wrong parity for $b-2$.
  From a five-digit parent the new leading one and target outer
  sum force $q_0=b-1,H=1$, producing high digit zero. The second
  target sum gives $q_1=b-1$ with another incoming high carry
  one, again producing high digit zero. The central output must
  be $b-2$ with a carry, so the center digit is $b-1$.
* **A five-digit target of parameter $t$.** For equal width,
  $2q_0+H=t-1$ forces $H=1$ and $q_0=t/2-1$. This is positive
  only for $`t>2`$. The middle output $b-1$ is odd, so the second
  low column carries. Both second columns now carry out. The odd
  target sum $2b-1-t$ forces high incoming carry one, giving
  $q_1=2b-1-t/2$ and center digit $b-1$. These are precisely
  the preceding parameter $t/2$.
* **Four-digit parent.** The extra leading one requires
  $q_0=b+t-2$. The high digit next to that one is $t-2+H$.
  When $t\le b/2$ the second target sum is at most $b+t-2$,
  smaller than $2b-1-t$. Otherwise $t=b$, and the second low
  digit $X=(q_1+1)\bmod b$ satisfies $H+X=1$. For $H=0$
  only $q_1=0$ works, since $q_1=b$ forces a high carry.
  For $H=1$ one needs $q_1=b-1$. In both cases the middle output
  is zero, contradicting $b-1$.

This gives backward closure. Induction on arbitrary arrival time
proves the table exhaustive.

For length six the three independent choices have sizes $b-1,b,b-1$.
For length five the leading digit has $t-1$ choices and the next
digit has $t$ choices. Summing $t(t-1)$ over $t=2,4,\ldots,b$
gives $(4b^2-6b+2)/3$. Adding the first two rows proves the
cardinality. The smallest possible first two digits are $1,0$.
For length five these force $t=b$, hence exactly $s$. The layer
$t=2$ has two elements, attaining the maximum depth.

## Verification

The [forward proof](../formal/PowerBases.lean) uses $r=m-1$ and
the index $n=k-1$. Its arithmetic conclusions are `power_avoidance`
and `exact_width`. The [inverse proof](../formal/PowerAncestors.lean)
proves the arrival-time equivalence `ancestors`, avoidance `safe`
and `minimum`. The [counting proof](../formal/PowerCount.lean)
constructs an explicit duplicate-free list. `exact_count` gives
its membership equivalence and cardinality over natural numbers.
See the [formal replay](formal-suite.md).

For an independent finite check run

~~~sh
python3 -B scripts/verify_power_ancestors.py
~~~

The [C++ scan](../scripts/power_ancestors.cpp) enumerates all attainable
sum vectors of lengths one through six in the eight power-of-two bases
through 256. Each vector is weighted by the number of canonical inputs
and followed by integer reversal until the first state of length at
least seven. The code also excludes equal-width parents of $A$.
The [Python verifier](../scripts/verify_power_ancestors.py) compares
the complete set of successful vectors, their depths, weights and
least splittings against the formulas. In bases 2, 4 and 8 it additionally
compares every individual ancestor and arrival time against a descending
scan of the integers from $A$ to one. The power-of-two cases in the
[report](../results/power_ancestors.json) cover 228,692,986 vectors
representing 285,942,833,483,832 positive starts below seven digits
across the eight bases. The [extension](even-entrance.md) covers
the additional even bases and the exceptional palindromic seed.
