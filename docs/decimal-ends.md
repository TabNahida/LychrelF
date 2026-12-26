# When can both ends of a decimal number return?

**English** · [简体中文](decimal-ends.zh-CN.md) · [Topic index](topics.md)

## 1. A sharp threshold

Iterate ordinary decimal reverse-and-add $T$, including after a palindrome.
Write $q_j(x)$ for the sum of the two digits at distance $j$ from
the ends of $x$, counting from zero. Compare $d$ disjoint pairs, so
$x$ has at least $2d$ digits.

**Theorem with finite computations.** Fix $1\le p\le33$ and $d\ge435$.
The following three conditions are equivalent.

1. Some $x$ and $T^p(x)$ have the same first $d$ and last $d$ digits.
2. Some $x$ satisfies $q_j(x)=q_j(T^p(x))$ for every $0\le j<d$.
3. The number of additions $p$ is **8, 11, 12, 16, 22, 24, 32 or 33**.

The threshold is sharp for both comparisons. With the
[873-digit input](../results/decimal_434.txt), step 29 changes only
the gap between the same two 434-digit ends. Leading zeros inside
the gap count.

```math
X\,00351\,Y \longmapsto X\,311219610602211\,Y,
\qquad |X|=|Y|=434.
```

The next opposite sum changes from 1 to 4. Thus even an exact
two-ended match hundreds of digits deep need not repeat indefinitely.

**Consequence for growing families.** No decimal
[return with any number of growing words](word-exterior.md) has period
at most **33**. The words can be nonconstant and the finite pieces between
them have no length bound. All eight possible end matches fail the extra
conditions for a growing return. The fate of 196 remains open.

At each of the eight periods above, [the same ends can return repeatedly](end-recurrence.md). One can prescribe both the depth and the finite number of rounds. The 11-step formula uses a shrinking central string of nines.

## 2. How the positive examples work

A row gives an outside pair $Y,X$ and two blocks $U,V$ of equal length.
All four are written most significant digit first. Put

```math
F_i(k,M)=Y_i U_i^k M V_i^k X_i.
```

Here $M$ is a word, possibly empty. The
[rows and all middle words](../results/decimal_ends.json) use zero-based
phase numbers. The first two rows in the table below allow any $M$.

| Steps per round | Outer width on each side | Block width | Starting phase | Initial middle | Final middle |
|---:|---:|---:|---:|---|---|
| 8 | 39 | 20 | 0 | arbitrary | variable |
| 12 | 34 | 9 | 0 | arbitrary | variable |
| 11 | 29 | 1 | 7 | `02` | `715518` |
| 22 | 29 | 1 | 2 | `000713` | `07858644695879` |
| 33 | 29 | 1 | 0 | `755857808859658` | `999999605156211265161590000` |

For $p=8,12$, fix any $k,n\ge0$ and start with
$F_0(k+np,M)$. For each $0\le j\le n$, the word at step $jp$ is
$F_0(k+(n-j)p,M_j)$ for some $M_j$. The same prescribed ends
survive all $n$ rounds. This covers 16, 24 and 32 as well. For 11, 22 and 33
the table gives one passage with $k$ unchanged for every $k\ge0$.
The three examples use different phases of the same 11-step exterior.

### Checking one addition

Let $H,L$ be the two ends with all copies included, with common
length $w$. Use a prime for the next phase, square brackets for
value, and a star for fixed-width reversal. Write $g$ for the
overflow bit. From the table check

```math
[H]+[L^*]=10^g[H']+a,\qquad
[L]+[H^*]=[L']+10^w d.
```

Each difference is affine in $10^{k|U|}$, so checking zero and one
copy suffices. Here $d$ denotes the low carry, independent of the
depth notation in Section 1. The new middle has length $|M|+g$ and
must have value

```math
[M]+[M^*]+a\,10^{|M|}+d.
```

For the two free constructions move one pair of blocks into the
middle at each step. Let $B=10^{|U|}$ and $s=[U]+[V^*]$.
The table gives $0\le s+aB$ and $s+aB+2\le 10^g B$.
For $M=UZV$, the unknown interior contributes less than two units
of the place immediately below the leading block, after including
the trailing blocks and carry. More precisely, after division by
$10^{|Z|}B$ the expression above lies in
$[s+aB,s+aB+2)$. This proves the new middle fits for **every** $Z$.
The remaining three rows instead compute the given middle exactly.

## 3. Why all other steps fail

A repeated exterior sum vector gives a path in the
[exterior graph](paired-periods.md#2-why-a-finite-graph-suffices-at-the-outside)
even if none of the intermediate phases is repeated. At each depth
write the $p$ input sums in temporal order. Each produces the next
by ordinary column arithmetic and the last produces the first.
The leading digits are nonzero throughout. Rotation to start just
after an overflow only changes the order of these equations.

Let $g$ now count the overflows in all $p$ steps. Between overflows
the end sum at least doubles. The closed
[endpoint inequalities](universal-exterior-growth.md) give
$p\le4g$ and $2g\le p$. The upper growth bound uses only three
opposing sums returning to their initial values, as in the
[decimal potential](verified/appendix-orbit/README.md). Therefore
there is no period-one case. Both odd and even growth are included.

Each surviving temporal segment ends at one overflow. Both programs
may discard the prospective next cut if a further radial layer is
impossible even with the temporal closing condition relaxed.
Consequently a genuine agreement of $D$ pairs leaves at least
$D-1$ edges in either pruned search.

* [Depth-first search](../scripts/decimal_ends.cpp) enumerates the
  schedules by first sums and computes segment images forwards.
  It uses time rotations preserving the schedule and simultaneous
  complementation of all digits and carries on interior cuts.
  It records edges to active ancestors and finds the longest retained
  paths on acyclic graphs.
* [Breadth-first audit](../scripts/audit_decimal_ends.cpp) starts from
  actual end digits and solves columns backwards. Outside the nine
  candidate schedules in the table it expands whole layers without
  cross-layer duplicate suppression. The maximum retained depth is
  **433**, attained at $(p,g)=(29,10)$. The two algorithms prune at
  opposite ends of the time sequence and their depths may differ by
  one. The independent bound gives $D\le434$.

Both methods check 285,297 cyclic schedules across 152 period and
growth pairs. The [full table](../results/decimal_ends.json) also
gives the counts for each pair. Lengths below three pairs are
irrelevant to this upper bound.


## 4. Why no growing word return survives

Suppose a fixed number of nonempty words grow between arbitrary fixed separators.
As in the [exterior test](word-exterior.md#2-an-exterior-test-that-allows-different-words),
absorb the increment of the parameter into the words themselves, so that

```math
W(k)=X_0U_1^kX_1\cdots U_m^kX_m,\qquad T^pW(k)=W(k+1),\qquad
g=\sum_{i=1}^m |U_i|.
```

The two outside streams have individual periods at most $g$.
After a bounded margin the carry across a period is constant or passes through
unchanged. Applying this observation for each of the $p$ phases gives a closed
walk in the inward direction. For a single growing word its primitive length
divides $g$. Otherwise it divides the least common multiple of the outer block widths.
It suffices to test walks through length

```math
B(g)=\max\bigl(\{g\}\cup\{\mathrm{lcm}(a,z):a,z\ge1,\ a+z\le g\}\bigr).
```

In particular $B(16)=63$. The table lists all cyclic exterior schedules up
to rotation. “Neutral” means a stationary cut forcing opposite sum nine. A dash
means that no walk meets the two period requirements.

| $p$ | $g$ | Growth bits | Surviving cut |
|---:|---:|---|---|
| 8 | 4 | `01010101` | — |
| 11 | 4 | `00001110001` | Neutral |
| 12 | 3 | `000100010001` | Neutral |
| 16 | 8 | `0101010101010101` | — |
| 22 | 8 | `0000111000100001110001` | Neutral |
| 24 | 6 | `000100010001000100010001` | Neutral |
| 24 | 12 | `010101010101010101010101` | — |
| 32 | 16 | `01010101010101010101010101010101` | — |
| 33 | 12 | `000011100010000111000100001110001` | Neutral |

### Testing actual walks

In the depth-first search, order the reachable classes by first completion.
Every edge examined on the first visit leads either to an active ancestor
or to a vertex completed earlier. A cycle must use an edge of the first kind.
Continue from its actual target, looking for a return to the actual source.
The breadth-first audit checks walks from every repeated productive class
it suppresses. Otherwise one could follow the cycle forever despite the
queue emptying. Hash collisions can cause extra work only. Each suppression
requires a match of the full key.

At $(p,g)=(32,16)$ the only schedule alternates. The
[forward computation](../scripts/decimal_ring.cpp) expands complete layers
and identifies complements as well as rotations. The
[independent audit](../scripts/audit_decimal_ring.cpp) solves the column
equations backwards, explores 24 layers at a time per job and only identifies
rotations. Both check every class actually suppressed, in the original labels
without any symmetry reduction. Thus the answer is independent of cache
placement and thread scheduling.

For each nonstationary walk the forward program decodes the low digits at
every phase. The audit independently reconstructs the high digits by testing
all initial sums from 0 to 18. In both cases no phase admits a period at most
$g$ on the side tested. A cyclic shift of the starting phase cannot evade this check.

### Passing the separators

For the five neutral schedules, the [separator argument](word-exterior.md#3-why-a-finite-separator-cannot-start-a-different-pattern)
tests all integer slopes $1\le j<g/2$. The 12 tests visit 109,962 vertices in total.
After removing the neutral loop at the root, no path has more than five edges.
Therefore no fixed separator can introduce another pattern. With odd growth
the middle of one block would have to be both zero and nine. With even growth,
[realign the centre](paired-periods.md#3-realigning-at-the-center) and test both
parities of the remaining finite gap. None can close. For 33 steps the two centre
graphs have 3,260 and 2,256 edges. The [temporal argument](temporal-center.md)
also treats all multiples of the underlying neutral signals.

Earlier [dew-web results](https://github.com/dew-web/lychrel-self-similar#readme)
left the alternating schedule at 24 steps open in the two-run model.
The calculations here allow arbitrary repeated words.

## 5. Reproduction and proof scope

The exclusions use finite computations. The two C++ traversals compare
their cyclic schedules and depth bounds. Python independently checks the
[separator counts](../scripts/decimal_layers.cpp) and the two 33-step centre
searches. Shorter centres have an independent C++ audit.
Lean covers the [positive constructions at arbitrary depths](../formal/EndExamples.lean)
and [sharpness](../formal/EndSharp.lean). The [export report](../results/decimal_ends_lean.json)
records both kernel checks and a deliberately rejected proof.

```sh
xmake -j 2 decimal_ends
xmake -j 2 audit_decimal_ends
xmake -j 2 decimal_ring
xmake -j 2 audit_decimal_ring
xmake -j 2 decimal_layers
xmake -j 2 paired_periods
xmake -j 2 audit_paired_periods
python3 -I -B scripts/decimal_ends.py --bin-dir build/native
python3 -I -B scripts/decimal_ends_lean.py
```
