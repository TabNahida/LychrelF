# Complete finite reverse trees for particular ordinary targets

**English** · [简体中文](ordinary-ancestry.zh-CN.md) · [Topic index](topics.md)

## 1. Results

For a nonpalindromic word $v$ call $x$ an ancestor if
$T_b^j(x)=v$ for some $j\ge0$ and none of the words up to that
time is a palindrome. Count $v$ itself. This is the ordinary map
on positive integers. Every edge strictly increases the integer,
so every reverse tree here is finite and an ancestor has a unique
distance. The same profile may represent many integers.

**Theorem, with two computations.** The least ancestor of the
[ternary word](ternary-lychrel.md) $W(5)$ has **63 trits** and is

    100000010001120000000000100002202221112100220121122200120120100

There are exactly 18,267,418,322,944 ancestors of length 63, and
12,333,350,320,579,436,910,640,357 of all lengths. The largest
distance is 55. The least ancestor occurs at that distance.
It also minimizes among the ancestors of $Z$, the unpadded
phase-four word in the Lean proof. This earlier target reaches
$W(5)$ in 16 steps. Its own maximum distance is 39, with
582,972,763,270,334,523,007 ancestors in all.

The following table adds the other first representatives for the
empty codes of the [ternary](ternary-lychrel.md) and
[base-six](base6-orbits.md) families. A and B use the indicated
padding parameter. The [data](../results/ordinary_ancestry.json)
give every target, least representative and count by length.

| Target | Target length | Least length | Distance from least | Maximum distance |
| --- | ---: | ---: | ---: | ---: |
| W(0) | 86 | 67 | 31 | 32 |
| W(1) | 88 | 72 | 26 | 27 |
| W(2) | 90 | 71 | 31 | 32 |
| W(3) | 92 | 71 | 34 | 35 |
| W(4) | 94 | 73 | 35 | 36 |
| W(5) | 96 | 63 | 55 | 55 |
| A(0) | 110 | 106 | 9 | 10 |
| A(1) | 112 | 106 | 13 | 14 |
| A(2) | 114 | 108 | 13 | 14 |
| B(0) | 112 | 107 | 11 | 12 |
| B(1) | 114 | 108 | 13 | 14 |
| B(2) | 116 | 109 | 15 | 16 |

All these ancestors are Lychrel by their finite entrance and the
infinite return theorem for the target. Targets of the same base
in the table have disjoint forward trajectories, so their ancestor
sets are disjoint too. Their union sizes are
14,813,192,573,051,818,532,382,920 for base three and
1,080,983,949,972,858,829,649,950,022,474,813,372,698,366 for base six.

**Scope.** A seed may join a trajectory later without ever hitting
the target word. No global minimum or minimum for such later
entrances follows. The infinitude proofs themselves do not depend
on the reverse searches.

## 2. The reverse recurrence

At width $s$, a profile lists the $\lfloor s/2\rfloor$ opposite
sums $q$ from outside in, then the center digit if present or
an even gap. A profile determines the image word, including whether
there is a new leading position.

For a fixed output word try both possible input widths. Given
low carry in $c$, high carry out $h$, and the aligned output low
and high digits $x,y$, the next carries $C,H$ satisfy
```math
q=x+bC-c=y+bh-H,\qquad C,H\in\{0,1\}.
```
Here $H$ is the high carry from deeper inside. The two values on
the right are consecutive, so at most one matches the residue of
$x-c$. For growth use $h=1$ initially, skip the required leading
one on the high side and read $x$ from the very end as usual.
Otherwise begin with $h=0$. The outside sum must be positive.
At an even gap require $c=h$. At a final digit $d$ require
$2d+c=x+bh$. This proves that at most two profiles feed the exact
target directly. Exclude width one throughout since it is palindromic.

To continue, store a finite language of profiles by sharing
identical suffixes. A node has a mask of accepted centers and
arcs labelled by sums. Now the desired output is specified by such
a language, so its individual high and low digits must also be
recovered. The two solvers align the growing case differently.

* The [first solver](../scripts/certify_ancestry.cpp) tries input
  sums. The low digit is $(q+c)\bmod b$. On growth, store a
  pending high offset $z$ starting at zero. Try the outgoing high
  carry $h$, initially forced to one. The output high digit paired
  with the current low digit is $z+h$. The next offset is $q-bh$
  and must be between $-1$ and $b-1$. Ordinary steps instead
  use $y=q+H-bh$. Require legal digits and follow the arc of
  label $x+y$. Record whether the output has shown a mismatch.
  For an even input with growth, the final output center is $z+c$.
  For an odd input with growth, use
  $2d+c=x+bh$ and finish by matching the final pair $x,z+h$
  and an even gap.
* The [second solver](../scripts/audit_ancestry.cpp) chooses
  output digit splits. In the growing case it consumes the leading
  one paired with the last digit and saves that **low** digit.
  For each next output pair, match its high digit with the saved
  low digit by the displayed equations, saving the new low digit.
  An odd output ends with a final high digit to match and $C=H$.
  An even output ends with a saved low digit and the equation for
  $2d$. This solver also handles the first literal target by the
  same method, locking every split to the actual digits.

Both require a nonzero leading digit on each complete word and
at least one mismatch in the output. Both test all possible
centers. The first solver allows multiple arcs of the same label.
Each complete accepted input profile has only one path, since its
ordinary addition uniquely fixes the output, its width, digits
and carries, then its output profile has a unique path by induction.
The second solver merges suffix languages by exact set union and
has at most one outgoing arc of each label.

## 3. Counting, ranking and checking exhaustion

For every arc of sum $q$, the high digit ranges from
$\max(f,q+1-b)$ to $\min(b-1,q)$ with $f=1$ at the outside and
zero elsewhere. The first solver multiplies by this interval's
length and subtracts palindromes. A palindromic split requires
the unique high digit $q/2$ and a palindromic suffix. It keeps the
least unrestricted and least nonpalindromic word separately.
If the least high digit gives equal digits and no asymmetric suffix
exists, try the next high digit where available. The other solver
explicitly tries **every** high digit, counting suffixes with or
without the need for another mismatch. Fixed-width lexicographic
order combined with shortest length gives the least integer.

Stop only at an empty level, which precludes any deeper word with
a palindrome-free path. Node or depth limits abort the proof.
The [driver](../scripts/verify_ancestry.py) compares all output
rows byte for byte, checks each least word by integer addition and
binds every per-distance, per-length row with a digest. It also
cross-checks the solvers and a [Python implementation](../lychrelf/ancestry.py)
against literal forward enumeration at **all 3,305** nonpalindromic
targets below $3^7$ and $6^4$ in their respective bases.

~~~sh
python3 -B scripts/verify_ancestry.py
~~~

Reproduction requires a C++20 compiler and the GMP C++ development
library. The scripts stop on an incomplete computation. The finite
minimum and counting assertions in this note are separate from the
Lean verification of the return identities and the 63-trit entrance.
