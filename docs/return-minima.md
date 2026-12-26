# Least bases for returns in eight, nine and ten steps

**English** · [简体中文](return-minima.zh-CN.md) · [Topic index](topics.md)

Consider reverse-and-add on words with two fixed finite ends and a
growing run of one repeated digit between them. The ends and digit can
change during a period. After $p$ steps they return and the run has
gained $g$ digits. The least bases for $p=8,9,10$ are **426, 3921 and
13**, respectively. These minima allow arbitrary end widths. They apply
only to this form of return.

| Steps | Least base | Growth there | What the search establishes |
|---:|---:|---:|---|
| 8 | 426 | 4 | The least odd base is 2313. The least with growth two is 802. |
| 9 | 3921 | 3 | Repetition of the [three-step return](one-run-period-three.md). With growth one the minimum is **15718074**. |
| 10 | 13 | 3 | The [base-13 return](base13-one-run.md) realizes the minimum. |

A specified return length may be a multiple of the shortest return.
In particular, the nine-step minimum does not give a new primitive
period in base 3921. Growth one forces a primitive return because an
integer growth of one cannot be divided among identical shorter cycles.
For the [earlier minima](short-period-minima.md) and [period seven](period-seven.md)
the conventions are the same.

## 1. Explicit starts

Take each seed from the [digit table](../results/return_seeds.json) or the
[supplement for the final row](../results/nine_seeds.json), most significant digit first, and insert $k\ge0$ copies of $d$ at the midpoint.
The schedule uses 1 for a length increase. The last column is a
**zero-based** index of a mismatched pair, one for each phase.

| Base | Seed digits | $d$ | Schedule | Mismatches |
|---:|---:|---:|---|---|
| 426 | 1610 | 85 | `01010101` | 0 0 0 0 0 0 0 0 |
| 802 | 232 | 534 | `00010001` | 0 1 0 0 0 1 0 0 |
| 802 | 396 | 267 | `00010001` | 0 1 0 0 0 1 0 0 |
| 2313 | 582 | 408 | `00010001` | 0 1 0 4 0 1 0 4 |
| 21387 | 224 | 17612 | `00010001` | 0 2 1 0 0 2 1 0 |
| 95660 | 2880 | 78778 | `00010001` | 0 0 2 3 0 0 2 3 |
| 15718074 | 24030 | 6736317 | `000000001` | 0 0 1 3 3 1 3 2 2 |
| 134216195 | 238 | 133690886 | `000000001` | 0 5 2 2 1 4 0 1 5 |
| 146866329 | 22362 | 20980904 | `000000001` | 0 4 0 0 1 1 3 0 1 |

To check an entire family, perform a period with no insertion. At
phase $i$, insert copies of the current digit $d_i$ in the middle,
with $d_0=d$ and $d_{i+1}=2d_i\bmod(b-1)$. Both the word value and its
fixed-width reversal are affine functions of $b^k$ by the geometric
sum formula. Ordinary reversal gives the same integer even when
trailing zeros disappear. Check each addition for $k=0,1$ and check
that the final seed is the original with $g$ more copies. Two distinct
values determine both affine coefficients. The mismatches lie outside
the insertions. This proves avoidance forever, under both
[starting conventions](positive-steps.md).

The [first kernel replay](../results/return_lean.json) and its
[nine-step supplement](../results/nine_lean.json) check the first
listed seed of each base. The two base-802 rows give different
trajectories. A meeting requires a phase difference divisible by four,
while the two middle digits alternate in opposite order. In base
21387 the other [shortest witness](../results/return_ranges.json)
has middle digit 3774. Its middle aligns with the first one only at
phase difference four, when the 39th pair differs. In both bases the
two central length parities for each row give four disjoint classes
in total. For families with arbitrarily many choices of the ends, see
[the return codes](return-codes.md).

## 2. What the finite searches cover

* **All growth rates at eight steps through base 2313.** The only
  bases are 426, 802, 2076 and 2313. The return in 2076 repeats a
  [four-step construction](period-four.md).
* **Growth two at eight steps through 100001.** The list is 802,
  2313, 11176, 21387, 41576, 49201, 73999, 94951 and 95660.
  Five of these already admit a return in four steps with growth one.
* **Growth two at nine steps through 1000001.** No base qualifies.
* **Growth one at nine steps through one billion.** The [complete list](../results/nine_census.json)
  is 15718074, 134216195 and 146866329. The two methods each cover 20,591,986
  possible bases and 137,614,050 choices of the middle digit.

See the [minimum search](../results/return_minima.json) and the
[longer even-growth searches](../results/return_ranges.json).
The table below gives a further [single-overflow census](../results/single_census.json)
through **10,000,001**. The first two counts are after the arithmetic
filter, before trying to realize the carries. Only one shortest
witness per accepting base and schedule is needed for these counts.

| Steps | Eligible bases | Middle choices | Accepting bases | Odd | Least |
|---:|---:|---:|---:|---:|---:|
| 4 | 1466667 | 4177774 | 48 | 26 | 11176 |
| 6 | 566893 | 2887342 | 11 | 5 | 6022 |
| 8 | 1496194 | 4962574 | 6 | 3 | 4501 |
| 10 | 1193746 | 3644712 | 0 | 0 | — |
| 11 | 20163 | 530794 | 0 | 0 | — |
| 12 | 997803 | 6008330 | 0 | 0 | — |
| 13 | 0 | 0 | 0 | 0 | — |

Of the 65 entries, 11 bases were already in the archived catalogue.
The [54 additional seeds](../results/single_seeds.json) include 29
odd bases. [Lean and Nanoda](../results/single_lean.json) checked all
54 explicit statements. Combined with Section 1 this adds 62 bases to
the [project index](bases.md). This comparison concerns the previous
catalogue and makes no claim about international priority.

## 3. Arithmetic and schedule coverage

Write $n=b-1$ and $M=\gcd(n,2^p-1)$. The
[extreme-digit exclusion](one-run-boundary-dynamics.md) and
[digit sum argument](one-run-reverse-automaton.md) require

```math
0<d<n,\qquad n\mid(2^p-1)d,\qquad M\mid gd.
```

Put $Q=\gcd(M,g(n/M))$. Writing $d=jn/M$ shows that the survivors
are exactly $d=in/Q$ with $1\le i<Q$. One implementation generates
this progression, the other tests the original congruence for each $j$.

At growth one, if a prime $r$ occurs to exponent $e$ in $2^p-1$,
a reduced denominator containing $r^j$ for $1\le j\le e$ requires
$r^{e+j}\mid n$. This follows by taking the valuation of $Q$.
Count multiples of the resulting product over distinct primes and
weight by the number of coprime numerators. Inclusion–exclusion over
the thresholds $r^{e+1}$ counts bases once. For example at period
nine, $511=7\cdot73$, so one need only check multiples of 49 or
5329 for $n$, counting the overlap once.

The [endpoint bound](universal-exterior-growth.md) gives $2g\le p$
for $b\ge5$ and $3g\le2p$ for $b=4$. Bases 2 and 3 have no admissible
middle. Generate every binary schedule in range, retaining the least
cyclic rotation. This puts a growth step last. Rotating time preserves
the middle tests because the digit doubles modulo the odd number $M$.
When filling the remaining even bases from 428 through 2312 at growth
four, [equality forces alternation](one-run-alternating-obstruction.md).

### Periods through thirteen

The [extended census](../results/return_periods.json) combines the preceding
searches with the following checks. Bounds on the base are inclusive.
Except in the first row, the conclusions cover every possible growth.

| Steps | Bases through | Result |
|---:|---:|---|
| 8 | 20,000 | No return with growth three. |
| 9 | 10,000 | Only 3921 and 9213, each repeating a three-step return three times. |
| 10 | 5,000 | Only 13. |
| 11 | 10,000,000 | No return. |
| 12 | 4 | The least base is 4. Repeat the [six-step return](short-period-minima.md) twice. |
| 13 | 1,000,000,000 | No return. |

At eleven steps, $2^{11}-1=23\cdot89$ and $1\le g\le5$ for $b\ge5$.
The denominator test therefore requires $23^2$ or $89^2$ to divide $n$.
At thirteen steps $2^{13}-1=8191$ is prime and $1\le g\le6$.
A middle fraction strictly between zero and one requires $8191^2\mid n$.
This leaves just 14 bases through one billion, with 8,190 middle digits
in each. Base four has no admissible digit at either odd period.
Every nonconstant binary schedule of length thirteen has thirteen distinct
rotations. The resulting counts are

```math
\sum_{g=1}^{6}\frac{\binom{13}{g}}{13}=315,\qquad
14\cdot315=4410,\qquad 4410\cdot8190=36\,117\,900.
```

Both searches exhaust those targets. The wide executable uses a 256-bit
cut label for period thirteen and for growth five at period eleven.
The [paired census](paired-short.md) uses a different family. For example,
base 295 admits a seven-step return with two distinct growing digits.

## 4. Why there is no width cutoff

Move the two cuts equally far into the constant run until the remaining
middle is stable at every phase. Work from the exterior towards this
cut, one opposite pair at a time. Each layer tracks all $p$ times
cyclically. At one time let $q$ be the current input sum and $c,C$
the outer and inner low carries. The low output digit is
$x=q+c-bC$. For the high output $y$ use

```math
\begin{array}{ll}
\text{ordinary} & y=q+H-bh,\\
\text{growth} & y=z+f,\qquad Z=q-bf.
\end{array}
```

Here $h,H$ are the outer and inner ordinary high carries. On growth
the outward high carry is $f$. The digit displaced by the new leading
one uses a deferred offset $z$ from the previous layer. Pass $Z$,
between $-1$ and $n$, to the next layer. At the exterior start with
zero carries and offsets, require $f=1$ on growth and positive high
digits throughout. All digits must be in range. The next input sum is
$x+y$, closing cyclically after $p$ rows. At a stable middle the carries
come from doubling the repeated digits. See the
[deferred column equations](base13-one-run.md).

The [native searches](../scripts/return_cuts.hpp) represent each ordinary
row by two bits. On growth use $U=Z+C$ and a nonempty set of possible
low bits $C$. Inward states are singletons. For an outward move, fix
the inner choices and let $a$ denote the required next sum minus
$q-bC$. The two digit constraints become

```math
0\le q-bC+c\le n,\qquad 0\le a-c\le n,\qquad z+c=a-f.
```

The last quantity is independent of $c$. The permitted bits therefore
form an exact Cartesian product for this choice of rows. Different
products are kept separate. At a meeting, every bit of the singleton
must belong to the corresponding set. The path is then lifted back to
ordinary digits and checked.

The interval method propagates an affine sum in the initial sum, with
digit inequalities narrowing its interval. The other method packs
ordinary carry bits into integers and handles unequal outgoing bits
separately at the forced sum $n$. In the outward direction the methods
undo ordinary steps individually or solve a whole block at once.
Breadth-first expansion of complete distance layers gives a shortest
connection. Exhaustion on either side excludes every finite width.
A resource stop is retried and never counts as an exclusion.

For [equally spaced growth steps](../scripts/return_orbits.cpp) a second
reduction rotates complete groups and complements digits and carries.
Complementation sends $U$ to $n-U$. Both operations preserve interior
equations and the **set** of allowed stable middles. No symmetry is
assumed of the exterior. Start with the actual first layer, and test a
meeting against all symmetry images. The path is lifted from that actual
layer. For example, the outward search in base 1676 exhausted
743,305,458 representatives of the alternating eight-step schedule.

## 5. Reproduction

```sh
xmake -j 4 return_search return_orbits check_return_search
xmake test check_return_search/default
python3 -B -I scripts/return_minima.py
python3 -B -I scripts/return_ranges.py
python3 -B -I scripts/single_census.py
python3 -B -I scripts/return_nine.py
python3 -B -I scripts/return_periods.py
python3 -B -I scripts/return_seeds.py --base 21387
python3 -B -I scripts/single_census.py --base 106642
```

The default commands check saved data. Regeneration and independent
kernel replay are separate, heavier operations.

```sh
python3 -B -I scripts/return_seeds.py --search --lean
python3 -B -I scripts/single_census.py --lean
python3 -B -I scripts/return_nine.py --lean
python3 -B -I scripts/return_minima.py --scan
python3 -B -I scripts/return_ranges.py --scan
python3 -B -I scripts/single_census.py --scan
python3 -B -I scripts/return_nine.py --scan
xmake -j 4 return_search_wide
python3 -B -I scripts/return_periods.py --scan
```

The proofs of individual seeds do not depend on the searches. The
exclusions are exhaustive native graph calculations with independent
coverage and witness checks in Python. They have not been replayed
as Lean proofs.
