# Formal checks for ordinary reverse-and-add

**English** · [简体中文](formal-suite.zh-CN.md) · [Topic index](topics.md)

## Arithmetic interface

The [arithmetic module](../formal/Ordinary.lean) starts with division
and remainder. For $`b>1`$, repeat the following until the quotient is
zero, starting at $n$ and $r=0$.
```math
(n,r)\longmapsto(\lfloor n/b\rfloor,br+(n\bmod b)).
```
The final $r$ is `Ordinary.rev b n`. The number of divisions is
`Ordinary.width b n`. The orbit starts at $x_0=n$ and satisfies
$`x_{t+1}=x_t+\mathrm{rev}_b(x_t)`$.

The original [word proof](../formal/CodedLychrel.lean) instead
computes a list of digits, least significant first. A lemma carries
an arbitrary initial accumulator through the remaining divisions.
The two reversals agree. The arithmetic test $n=\mathrm{rev}_b(n)$
is equivalent to equality of the list with its reversal, even when
$n$ ends in zeros. In this last step both lists have the same width,
so leading zeros cause no ambiguity. The strict predicate includes
time zero. The [positive-time predicate](positive-steps.md)
starts at time one. `VanLandingham.strict_iff` and `next_iff`
connect the definitions, and `of_strict` applies in particular
to each concrete catalogue theorem.

For example, `Ordinary.ternary` states that at every time the
base-three orbit from 381698223879930462812214215217 differs from
its own reversal. The theorems `Ordinary.six_a` and `Ordinary.six_b`
do the same for the two explicit base-six starts. The statements
use ordinary arithmetic with natural-number time. The same module
translates the [digit-growth estimate](dyadic-growth.md) into this
interface.

## Certified counts at the same length

A list of positive integers satisfies `OrbitCounts.Describes b d`
if each entry has width $d$ and avoids palindromes forever, and
entries at any two distinct positions never meet at any two times.
This implies the starting values are all distinct by taking both
times zero.

The [counting proof](../formal/OrbitCounts.lean) gives the following
list sizes for each $n\ge0$. Put $`U_0=V_0=1`$, with all negative
indices zero, and for $`k>0`$ let
```math
U_k=U_{k-1}+2U_{k-22},\qquad V_k=V_{k-1}+V_{k-3}+V_{k-4}.
```

| Base | Exact width | Size of constructed list | Proved lower bound |
| ---: | ---: | ---: | ---: |
| 3 | $86+2n$ | $U_n$ | $1.136405^n/15$ |
| 6 | $112+2n$ | $`V_{n+1}+V_n`$ | $1.618033^n$ |

These are lower bounds on the number of trajectories having an
entry of the stated width. They do not measure the total number of
Lychrel integers of that width. One orbit can contribute at other
widths. In particular the list does not attempt to count an orbit
only at its first appearance.

| $n$ | Ternary list | Base-six list |
| ---: | ---: | ---: |
| 0 | 1 | 2 |
| 3 | 1 | 6 |
| 22 | 3 | 54,288 |
| 44 | 51 | 2,149,991,425 |
| 64 | 1,011 | 32,522,920,134,770 |
| 100 | 98,051 | 1,085,786,860,162,753,449,802 |

**Proof.** The code letters add $1,22,22$ pairs of digits in base
three and $1,3,4$ in base six. Splitting an explicit list of codes
by first letter proves the recurrences with no duplicates. The
comparison of aligned orbits in the word proof forces equal padded
codes. For two codes at the same total weight, equality after padding
forces equal padding lengths since each added zero has weight one.
Removing this common prefix gives the original codes equal. This
argument permits any initial number of zero letters. The base-six
shells have different initial widths, 110 and 112, and never meet
one another. At width $112+2n$ we may thus add the list of weight
$n+1$ from the first shell to the list of weight $n$ from the second.

For either sequence $F_n$ in the size column write $a,c$ for the
two larger letter weights minus one and $m=\max(a,c)$. Then
$`F_{n+1}=F_n+F_{n-a}+F_{n-c}`$ for $n\ge m$. For a rational $r=x/y$
with $`x,y>0`$, check
```math
x^{m+1}\le yx^m+y^{a+1}x^{m-a}+y^{c+1}x^{m-c}.
```
It follows by induction that $x^n\le K y^n F_n$ if this holds
through $m$. The formal proof checks the inequality with $y=10^6$,
using $x=1136405,K=15$ or $x=1618033,K=1$. The decimals are exact.
No real root finder, floating-point approximation or enumeration of
a list at $n=100$ is involved.

## Scope and reproduction

| Module | Named theorems | Main content |
| --- | ---: | --- |
| CodedLychrel | 17 | Explicit seeds, all words, separation, return identities |
| [EndpointGrowth](../formal/EndpointGrowth.lean) | 5 | Outer pair sums and the first infinite band |
| [DyadicGrowth](../formal/DyadicGrowth.lean) | 6 | Wider ranges and the half-step improvement |
| Ordinary | 10 | Arithmetic interpretation and individual seeds |
| OrbitCounts | 6 | Recurrences, list sizes and exponential lower bounds |
| [RunCertificate](../formal/RunCertificate.lean) | 6 | Symbolic transitions, reversal and finite prefixes |
| [PowerBases](../formal/PowerBases.lean) | 9 | All power-of-two bases, a five-digit seed and exact growth |
| [PowerAncestors](../formal/PowerAncestors.lean) | 5 | Full inverse orbit, avoidance, depth bound and minimum |
| [PowerCount](../formal/PowerCount.lean) | 8 | Distinct inputs, completeness and count for every even base |
| [EvenEntrance](../formal/EvenEntrance.lean) | 7 | Palindromic ancestors, power-of-two criterion and decimal first hits |
| [EntranceTensor](../formal/EntranceTensor.lean) | 8 | Indicator, paired factorization, identity minor, block rule and row independence |
| [Mersenne](../formal/Mersenne.lean) | 9 | Short inputs, Mersenne criterion, minimum and exact count below $b^4$ |
| [SixDigits](../formal/SixDigits.lean) | 12 | Exact six-digit membership, depths, rank witnesses and factorization |
| [PositiveSteps](../formal/PositiveSteps.lean) | 8 | VanLandingham convention, transfer, all-ancestor test and decimal times |
| [Repdigits](../formal/Repdigits.lean) | 9 | Maximal repdigits of every length in power-of-two bases |
| [FirstMinimum](../formal/FirstMinimum.lean) | 5 | Least binary and positive-time quaternary examples, strict bounds |
| [SixSteps](../formal/SixSteps.lean) | 6 | Two-step test for six-digit incoming paths |
| [ShortSteps](../formal/ShortSteps.lean) | 7 | First positive hits on short inputs |
| [FiveDelay](../formal/FiveDelay.lean) | 6 | A five-digit family with two prescribed hits and unbounded delays |
| [EntranceBound](../formal/EntranceBound.lean) | 6 | Logarithmic horizon through the target |
| [FiveChains](../formal/FiveChains.lean) | 5 | Carry invariant and uniqueness of five-digit predecessors at the level of sums |
| [FiveCode](../formal/FiveCode.lean) | 6 | Injective coordinate, doubling and inversion |
| [FiveDepth](../formal/FiveDepth.lean) | 4 | Exact depth from the leading sum and divisibility |
| [FiveRoots](../formal/FiveRoots.lean) | 9 | Growth classes, unique scaling and complete all-base ancestor description |

See [the power-of-two case](power-entrance.md) and its
[even-base extension](even-entrance.md). The statement
`FiveRoots.complete` characterizes membership in the entire
inverse orbit for every integer base. It combines [short inputs](mersenne-ancestors.md),
[five-digit chains](five-chains.md), [six-digit rows](six-ancestors.md)
and the target itself. [Checking a finite incoming path](entrance-times.md)
leaves a separate infinite question about the target.
The [five-digit](entrance-tensor.md) and [six-digit](six-cuts.md)
tensor results include additional linear algebra beyond the
formal rank witnesses. The computational catalogue uses the common
`RunCertificate` checker in twelve further exports.

Use an installed Lean 4.35.0 toolchain with elan, leanchecker,
leanexport and Nanoda 0.4.19. No Mathlib is required.

~~~sh
python3 -B scripts/verify_formal_suite.py --keep build/formal-export
python3 -B scripts/verify_formal_suite.py --saved build/formal-export
~~~

The first command compiles and replays the 24 modules, then exports
all 179 theorems in one dependency closure. The second uses saved terms.
Both check that the export contains each selected theorem and only
the allowed axioms `propext`, `Classical.choice` and `Quot.sound`.
Lean and Nanoda check 6,915 declarations including shared dependencies.
In 24 temporary copies the [driver](../scripts/verify_formal_suite.py)
replaces one proof term per copy by a sort, covering all 24 modules.
Both kernels must reject each damaged export. Nanoda also rejects
the original terms when permission for `Quot.sound` is removed.
The [report](../results/formal_suite.json) records files, hashes,
tool versions and the tested statements.

The checks certify the named statements. They do not cover the general
finite searches, the ternary least-ancestor calculation, optimality of the
trajectory bounds, priority, the coverage-density calculation following the
finite growth bound, the [closed forms and asymptotics](ancestor-counts.md),
real approximation estimates or any conclusion about decimal 196.
