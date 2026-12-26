# Certified local growth bounds for unrestricted trajectories

**English** · [简体中文](growth-means.zh-CN.md) · [Topic index](topics.md)

For every positive initial integer, continue ordinary reverse-and-add
after any palindrome. If $\ell_t$ is the length of the numeral after
$t$ additions, the limits inferior and superior of $\ell_t/t$ lie
in the intervals below. The bounds apply to nonperiodic trajectories.
The intervals are exact for the indicated **local graphs**. There is
no claim that their endpoints are attained by full trajectories.

| Base | Pairs | Lower | Upper | Final vertices | Carry-labelled edges |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 24 | 1/2 | 7/10 | 1,892,258 | 3,784,497 |
| 3 | 4 | 5/9 | 5/8 | 197 | 394 |
| 4 | 2 | 1/3 | 3/5 | 39 | 78 |
| 5 | 6 | 3/8 | 1/2 | 41,181 | 82,352 |
| 6 | 7 | 3/8 | 1/2 | 1,394,438 | 2,788,866 |
| 9 | 6 | 1/4 | 3/7 | 2,010,751 | 4,021,495 |
| 10 | 4 | 1/4 | 1/2 | 47,980 | 95,960 |
| 11 | 5 | 7/23 | 1/2 | 907,899 | 1,815,798 |
| 12 | 3 | 2/7 | 1/2 | 7,912 | 15,824 |
| 14 | 4 | 2/7 | 1/2 | 212,969 | 425,938 |

These improve the earlier [one-pair](universal-exterior-growth.md)
or [short-block](periodic-local-obstructions.md) intervals in bases
2, 5, 6, 9, 11, 12 and 14. Bases three, four and ten are controls.
For example the base-six lower bound now excludes growth 10 at
period 28 and growth 15 at period 44, independent of the number of
growing regions. The binary upper bound holds without any assumption
on the [cluster order](binary-three-cluster-normal-form.md).
A separate [infinite-base theorem](two-pair-growth.md) uses just two
outer pairs and has a Lean proof.

## 1. Sums of reflected digits

For a width $m$ use the sums $`q_0,\ldots,q_{m-1}`$ of the first $m$
pairs from outside to inside, with $1\le q_0\le2b-2$ and
$0\le q_j\le2b-2$ otherwise. Put
```math
L=\sum_{j=0}^{m-1}q_j b^j,\quad H=\sum_{j=0}^{m-1}q_j b^{m-1-j},\quad B=b^m.
```
Both values include all carries within their blocks. They may
exceed $B-1$. For each possible incoming high carry $h$ from the
center, the output blocks are
```math
L'=L\bmod B,\quad \delta=[H+h\ge B],\qquad
H'=\left\lfloor(H+h)/b^\delta\right\rfloor.
```
Form the next sums by adding the digits of $L'$ from the low end
to those of $H'$ from the high end. Distinguish the two values
of $h$ even if they give the same destination and overflow bit.
The output digits are determined by the input sums and $h$.
Consequently a closed walk of sums lifts to a closed walk of
local digit blocks by using each step's output at the next step.
The freedom in $h$ may include walks impossible for complete numerals.

For an actual positive trajectory the length eventually exceeds
$2m$ by strict increase. Its outer sums then give a walk in this
graph. When appending one new sum $q$ at the inside, $L$ becomes
$L+Bq$ and $H$ becomes $bH+q$. The old high carry must be
$\lfloor(q+h)/b\rfloor$ and the overflow bit is unchanged.
Only edges surviving in the preceding graph need to be lifted.

## 2. What the certificates check

The [C++ engine](../scripts/growth_means.cpp) computes successors by
local columns. For an ordinary step it records the outgoing high
carry at the inner cut with negative sign. For a growing step it
stores the deferred high digit minus a carry. The low side uses
a bit at every cut. The [Python verifier](../scripts/verify_growth_means.py)
uses the two whole-block sums above. It checks the following from
binary arrays emitted by the engine.

1. At each width a nonincreasing integer rank is checked on every
   projected edge. Only **strictly decreasing** edges are deleted,
   followed by vertices with no remaining edges. Such an edge can
   occur only finitely often on any infinite walk. In the construction
   the ranks are component indices from Tarjan's algorithm. The
   verifier requires no correctness assumption on the algorithm.
   Induction on width shows that every actual trajectory has a tail
   in the retained graph. Every closed local walk also survives.
2. For a proposed mean $p/q$ with $`q>0`$, the potential $D$ satisfies

   $$D(v)-D(u)\ \ge\ \sigma(q\delta-p)$$

   on every retained edge $u\to v$, with $\sigma=1$ for the upper
   bound and $-1$ for the lower. Sum along a tail, divide by its
   length and use boundedness of $D$. This gives the claimed
   one-sided bounds on every limiting growth ratio.
3. A closed walk for each endpoint must have exactly that mean.
   The [report](../results/growth_means.json) includes the starting
   block sums, carry and overflow words, and graph sizes at each width.
   This last condition checks sharpness in the local graph.

The native search improves its candidate mean whenever predecessor
edges contain a better cycle. If it finishes, both its cycle and
its integer potential must pass the independent tests. Any limit
or failed check gives no result. Across the ten rows the verifier
checks 34,413,968 candidate edges before the rank deletions.

~~~sh
python3 -B scripts/verify_growth_means.py --keep build/growth
python3 -B scripts/verify_growth_means.py --read build/growth
~~~

The first run builds the engine unless `--bin-dir` is supplied.
The second needs only Python and the saved native-endian arrays
on the same architecture. Omit `--keep` to use temporary files.
The binary arrays are reproducible and are not required in the source tree.
