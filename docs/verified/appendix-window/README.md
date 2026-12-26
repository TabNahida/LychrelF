# The first seven offsets after a binary scale

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

This supplement extends the local proof and source archives. All times
refer to ordinary integer reverse-and-add in the indicated base. Put
$`T_b(n)=n+\mathrm{rev}_b(n)`$ and
$`A_b=[1,0,b-1,b-2,b-1,0,0]_b`$. The input $A_b$ is never palindromic.
Let $a$ denote the number of additions needed to reach $A_b$ from a
positive ancestor. In defining ancestry, continue after any palindrome.

## Exact first times

Let $`u=2^m<b<2u`$. The main archive already proves infinite avoidance
from $A_b$ when the base itself is a power of two. For any other base,
the following table classifies **every possible first palindrome from
the target through time** $m+7$. Here $b$ and $u$ are ordinary integers.

| First time | Necessary and sufficient condition |
| --- | --- |
| $m+3$ | $4u+2\le 3b$ and $2b\le 3u$ |
| $m+5$ | $u=4$ and $b=5$ |
| $m+6$ | $5b=8u+3$ |
| $m+7$ | $`u=8,\ b=10`$, or $9b=16u+5$, or all three inequalities $`u+3\le b,\ 48u+26\le43b,\ 8b\le9u+4`$ |

All other first times up to this cutoff are impossible. In particular
there is a gap at $m+4$. Missing the table leaves later steps open.
See `Offsets.full_window` and `Offsets.seventh` in
[Offsets.lean](Offsets.lean). The two singletons five and ten are
written in decimal. For $m=5$ the first row gives exactly the five
bases from 44 to 48. For $m=6$ the third gives 103. The latter row
has one solution exactly when $m\equiv2\bmod4$.

**Ancestors.** Every hit in the table also gives a positive-time
palindrome from every member of the incoming set, at time $a$ plus
the tabulated time. If the base is even, none of steps 1 through
$a$ can be palindromic, and only the first and last rows can occur.
Thus the time just given is the exact first positive time, including
for initially palindromic inputs. This is `Offsets.even_full_window`.
If the base is odd, an earlier palindrome before arrival is possible.
With the strict convention a palindromic input already hits at zero.

In decimal the target 1,098,900 is the isolated $m+7$ case at $m=3$.
All 921 ancestors hit the same palindrome 4,964,444,694 at their
respective positive first times $a+10$. The general theorem gives
the time again without a special decimal trajectory computation.
The count and the common value are also verified in the main archive.
The strict first time at 27972 is zero, its positive first time is 13.
This specific inverse orbit does not contain 196.

## Direct proof for the first interval

The [direct Lean argument](Earliest.lean) starts from $A_b$. At step
$j=1,\ldots,m$, put $t=2^{j-1}$. The digit list is
```math
[t,t,b-t,b-1-2t,b-1-t,t-1,t].
```
The second digits from opposite ends differ by one. At $m+1$ the
digits instead become
```math
[u,u,b-u-1,2b-2u-1,b-u-1,u-1,u].
```
Put $`h=2u-b,\ y=2b-2u-1`$ and $`c=[2y\ge b]`$. Both $h,y$ are
positive and $b=h+y+1$. The next word is
```math
[1,h+1,h-1,y-1+c,2y-cb,y,h,h].
```
It has a fixed mismatch at the second pair. When $c=0$ the next
addition overflows at the second pair, forcing unequal outer digits.
Even when the most significant digit also overflows, the new high
digit one is smaller than the last digit $h+1$. When $c=1$ the
reflected sums from the ends inward are
$h+1,2h+1,b-2,3y-b$. Only the center can overflow. Overflow there
breaks symmetry, while otherwise the result is
```math
[h+1,2h+1,b-2,3y-b,3y-b,b-2,2h+1,h+1].
```
Hence $2y\ge b$ and $`3y<2b`$ are necessary and sufficient. Substituting
and using evenness of $u$ gives the first row.

In each interval $`u<b<2u`$ this selects exactly
$\lfloor(u+2)/6\rfloor$ bases. The set of bases up to $2^N$ attaining
this first possible time therefore has size $\lfloor2^N/6\rfloor$.
Theorems `Earliest.interval_iff`, `bases_iff`, `no_duplicates` and
`exact_count` check the enumeration and the count.

## Checking the other rows without a bound on the radix

Set $v=b-u$ and $w=2u-b$. Then $`v,w>0`$ have the same parity,
$u=v+w$ and $b=2v+w$. At time $m+1$ the seven digits are
```math
[u,u,v-1,2v-1,v-1,u-1,u].
```
For each parity, start with $(v,w)=(e+2s,e+2t)$ for $e=1,2$ and
arbitrary nonnegative integers $s,t$. A subdomain uses affine forms
$C+Xs+Yt$ for digits and the base. A carry or a fixed mismatch can
be certified with componentwise inequalities on the coefficients,
using a strict inequality for the constant term where needed.

[The C++ generator](offset_plan.cpp) splits undecided domains
and proposes the label of every leaf. A split either separates
one parameter at zero or splits at a diagonal. For instance the
two substitutions $(s,t)=(i+j,j)$ and $(i,i+j+1)$ exhaust the
cases $s\ge t$ and $`s<t`$. The second diagonal split moves equality
to the other branch. The two [generated trees](OffsetPlan.lean)
contain 1,228 leaves of maximum depth 83. A leaf can describe
infinitely many bases.

[AffineAudit.lean](AffineAudit.lean) proves that every split covers its
parent and that each column computation is exact integer addition.
It checks canonical digits, agreement or a uniform mismatch and all
earlier times. [OffsetRules.lean](OffsetRules.lean) interprets the
proposed labels. For instance label 5 means a first hit five steps
after the word at $m+1$, and label 7 denotes clearance through six
more steps. The generated plans are checked by `decide +kernel`.
The C++ output has no authority to assert coverage, the labels, or a
palindrome. The proof in [Offsets.lean](Offsets.lean) finally imposes
$u=2^m$. This removes $u=14$ and the possibility $9b=16u+6$.
The general classification uses no extrapolation from sampled bases.

## Counts outside the formal audit

The following deductions describe the density of **this finite-window
event**. The integer conditions, the first-row count and the offset-six
residue theorem are part of the formal proof. The additions of counts,
limits and density statements here are separate derivations.

The isolated line $9b=16u+5$ occurs once per $m\equiv4\bmod6$,
as the powers of two modulo nine have period six. Write
```math
Q(u)=\max\left(0,\left\lfloor\frac{9u+4}{8}\right\rfloor
          -\max\left(u+3,\left\lceil\frac{48u+26}{43}\right\rceil\right)+1\right).
```
The other two offset-seven alternatives are disjoint from that line
and each other. Counting all the rows for $2\le b\le2^N$ gives
```math
\left\lfloor\frac{2^N}{6}\right\rfloor+[N\ge3]+
\left\lfloor\frac{N+1}{4}\right\rfloor+[N\ge4]+
\left\lfloor\frac{N+1}{6}\right\rfloor+
\sum_{m=1}^{N-1}Q(2^m).
```
Here $N\ge1$. Since $Q(u)=(9/8-48/43)u+O(1)=3u/344+O(1)$, the
limiting fraction at these dyadic cutoffs is
$c=1/6+3/344=181/1032$. At arbitrary cutoffs this event has no
natural density. For $u=2^m$ and $1\le x\le2$ the count through
$\lfloor xu\rfloor$, divided by $xu$, equals
```math
\frac{c+(x-48/43)_+-(x-9/8)_++(x-4/3)_+-(x-3/2)_+}{x}
+O(m/u).
```
Here $(r)_+=\max(r,0)$. Each completed dyadic block contributes
$c$ times its length up to a bounded rounding error and a bounded
number of exceptional bases. The final block contributes the lengths
of its two clipped intervals with the same error bound. The expression
is monotone between endpoints. Its minimum at $4/3$ is $95/688$,
and its maximum at $3/2$ is $181/774$. These are the lower and
upper natural densities of bases with a target hit in the specified
window. They do not give the density of all bases with eventual hits.

## Reproduction

Keep the proof ZIP in the parent directory. Use an installed Lean 4.35.0
toolchain including leanchecker, leanexport and Nanoda 0.4.19, Python
3.10 or later, and a C++20 compiler. No Mathlib is needed.

~~~sh
python3 -I verify_window.py --saved
python3 -I verify_window.py
python3 -I verify_target.py
python3 -I verify_target.py --compiler clang++ --ubsan
~~~

The first two commands check saved terms and reproduce the entire
export including the C++-generated partition. Both run a missing-axiom
control and five damaged exports. The [formal report](formal_audit.json)
lists checked declarations and source digests. The extension shares
declarations with the main proof package, so those totals overlap.

The last commands compare [direct C++ columns](target_scan.cpp) against
independent Python integer arithmetic and the predicted first times.
Every base from 2 to 1,048,576 is checked, including the full final
integer, plus 495 larger integer controls near boundaries. The
[report](target_scan.json) records 183,914 hits in the window, of which
91,965 are in even bases. The 20 powers of two are tracked separately.
The other 864,641 bases only have a finite no-hit result from this
window test. The check makes no conclusion about later steps.
