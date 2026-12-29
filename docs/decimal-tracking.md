# How much of a decimal integer can return every twelve steps?

**English** · [简体中文](decimal-tracking.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Suppose a decimal integer keeps almost all its digits at both ends after every twelve additions. How fast must the unchecked part grow? **The largest gap must grow at least linearly in the number of rounds**, even if each check can use a different depth and compare only sums. The first three exact minima are **0, 4 and 10**.

## 1. Comparing successive terms

Let $T$ be decimal reverse-and-add, continued through palindromes. Start from any positive integer $x$. At round $j$, compare $x_j=T^{12j}(x)$ with $x_{j+1}$. Write $W_j$ for the decimal width of $x_j$. Choose a depth $d_j$ with $71\le d_j\le\lfloor W_j/2\rfloor$. The first $d_j$ digits and the last $d_j$ digits must agree between the two words. In the weaker version only the $d_j$ opposite sums, ordered from the outside in, must agree.

Measure the gap on the **earlier** word in each comparison. For $R$ consecutive successes starting at $j=0$, either version implies

```math
M=\max_{0\le j<R}(W_j-2d_j),\qquad R\ge3\quad\Longrightarrow\quad M\ge R+7 .
```

Thus even gaps that grow sublinearly with time cannot suffice forever. Indeed their running maximum is still sublinear. The same argument applies after any finite initial segment. A **fixed** depth is a different question. Here $W_{j+1}=W_j+3$, so a fixed depth would leave a gap growing by three per round. The estimate alone does not rule that out, or settle the fate of 196.

One can also [bound the depth itself](decimal-ceiling.md). In an infinite sequence of these comparisons, no subsequence of depths could tend to infinity.

For the nine-pair type, a [sharp bound on the peak](decimal-peaks.md) gives $M\ge\lfloor5R/2\rfloor+1$ once $R\ge4$.

The [exact minima for rounds four to seven](decimal-caps.md) are 16, 21, 24 and 29 digits, for either comparison.

At [fixed depth](decimal-fixed.md), minimizing the initial gap gives a different sequence, with a first distinction between total widths for digits and sums at round nine.

## 2. Sharp minima and counts

For each number of rounds the least possible $M$ is the same for both tests. The last column counts integers at **each** stated starting width, requiring literal digit equality. In the table $k\ge0$. No other widths attain these minima.

| Rounds | Minimum gap | Starting width | One choice of depths at the first width | Integers |
|---:|---:|---:|---:|---:|
| 1 | 0 | $146+6k$ | 73 | 1 |
| 2 | 4 | $145+6k$ | 71, 72 | 1 |
| 3 | 10 | 150 | 71, 72, 73 | 2,340 |
| 3 | 10 | $156+6k$ | 73, 75, 76 | 13,632 |

The one-round row follows from [the insertion of 747](decimal-halves.md). To increase a width by six, add three to every depth and apply the phase rotation there. For the two-round example below the widths are 145, 148 and 151. The two gaps are 3 and 4. The first match can even be extended to 72 pairs.

```text
1047637120779094817036597818588678482540568482540568482540568482540569396993855055185855055185855055185855055185866995807806520718501976921735750
```

At 156 digits keep the outer 73 pairs from one of the [six seeds](../results/decimal_tracking.json) in `short.cases`. Each central pair of sum $q$ can be split in $\min(q+1,19-q)$ ways, independently. Every split gives the same first image within a row. The widths 156, 159 and 162 therefore allow gaps 10, 9 and 10. The shorter boundary at width 150 requires a separate test.

| Phase at 156 | Central sums from outside in | Width 156 | Width 150 |
|---:|---|---:|---:|
| 0 | 10, 17, 2, 16, 17 | 324 | 36 |
| 1 | 1, 15, 6, 13, 16 | 1,008 | 504 |
| 1 | 4, 0, 7, 8, 14 | 1,800 | 0 |
| 2 | 4, 10, 14, 7, 14 | 9,000 | 1,800 |
| 2 | 9, 0, 9, 18, 4 | 500 | 0 |
| 2 | 9, 0, 14, 17, 9 | 1,000 | 0 |

At width 150, leaving ten digits would check only 70 pairs. The 71st sum must also match. Only three rows pass. Taking the split of that pair from the image at step 12 forces the digits `5,5`, `1,0` or `2,2` respectively. The remaining four sums are still free to split. At width 144 even the sums fail the extra requirements.

## 3. Why the enumeration covers arbitrary widths

The [exterior calculation](decimal-lifetime.md) checks the 22 possible twelve-step growth schedules. Once 71 pairs return, only rotations of `000100010001` survive. The first 53 sums identify one of two types and one of twelve phases. These sums persist between rounds, so neither the type nor the phase can switch.

**Neutral type.** Fix the least depth used in the comparisons. The initial gap at that depth is at most $M$, since widths only increase. Strip successive outer pairs summing to nine from that gap. Let $m$ be the remaining width and $L$ the number of additions possible under the fixed exterior. The [refined partition](../results/decimal_tracking.txt) uses 155,412 leaves, 94,980 short inputs and 257,638 transitions in the same score inequality as the earlier proof. At auxiliary width nine the largest root score is $-74$, giving

```math
12R\le L\le12\max(m,9)-74,\qquad m\le M .
```

This implies the claimed bound when $R\ge3$. The [earlier two-round minimum](decimal-lifetime.md) is seven. A separate check of $m=10$ excludes a neutral contribution to the three-round count.

**Nine-pair type.** The path through the first 53 pairs enters a unique continuing cycle at depth 34. At each of its nine vertices a departure can add at most 5, 2 or 7 pairs in that order, repeated three times. Thus all but the last seven pairs follow the reference path. Increasing the depth by three and reducing the phase by four modulo twelve leaves the terminal arithmetic unchanged. The checker verifies this rotation for every seven-edge continuation, including paths that leave the cycle.

To test a gap cap $B$, shorten every comparison to depth $d=\lceil(W-B)/2\rceil$ at the current width $W$. The remaining gap has size $r=B-1+f$ with $f\in\lbrace0,1\rbrace$. Next round $f$ flips and $d$ advances by $1+f$. This relaxation may temporarily check fewer than 71 pairs. The actual comparisons still guarantee the exterior and phase, and a truncated path still has at most seven exceptional pairs. We only use this calculation when $d\ge53$.

Use the nine depth residues and twelve phases, keeping every possible final seven-edge path. There are 8,568 cases. Connect two if their overlapping sums agree and the newly exposed sums at the outer side of the seven pairs follow the reference. This gives 60,462 transitions. For the initial round just three consecutive representative depths suffice by rotation.

## 4. Small gaps

Start at the last comparison. Work backwards from the required new sums, allowing both carries from the unknown middle. Keep every possible prefix, then fill any single center digit and replay the whole middle as an integer, preserving its width even with leading zeros. In a round with offsets $(a,b)$ at the cut and current middle length $w$, compute

```math
Y=X+X^*+a10^w+b,\qquad 0\le Y<10^{w+e}.
```

The star reverses exactly $w$ digits and $e$ is the growth bit. After twelve steps remove the required new pairs, passing the remainder to the next round. Each number in the last column counts sum lists with their phase, terminal path and any center digit. All hits were replayed on full literal integers.

| Cap | Required rounds | Full middle tests | Hits |
|---:|---:|---:|---:|
| 3 | 2 | 14,064 | 0 |
| 4 | 2 | 22,238 | 1 |
| 9 | 3 | 318,809 | 0 |
| 10 | 3 | 439,364 | 6 |
| 11 | 4 | 1,033,152 | 0 |
| 13 | 6 | 1,883,872 | 0 |
| 15 | 8 | 3,367,875 | 0 |

A smaller cap can use the same impossibility test as a larger one. This proves the bound through $M=15$. At equality for two or three rounds the relaxed initial depth is congruent to 71 or 73 respectively modulo three. To count literal matches, use the outer split from the first image after twelve steps. The middle splits are precisely the ones in Section 2.

## 5. An upper bound with no width limit

For $M\ge16$ take the odd cap $B=2\lfloor M/2\rfloor+1$. Skip the first $J=\max(0,\lfloor(M-33)/3\rfloor)$ rounds if necessary. From $W_0\ge142$ and growth by three, the remaining widths satisfy $W\ge B+106$, so $d\ge53$. If $R\le J$ the desired bound is automatic.

**Move the cut.** Start each round two pairs outside the chosen cut, leaving $r+4$ digits. On an ordinary step (`O`) keep the cut. On a growth step with even middle width (`H`) also keep it. With odd width (`L`) advance by one pair, subtracting the high and low output digits of that pair from $a,b$ respectively. Both digits are known since there are at most two such advances. This gives the correct cut for the next round.

Write $l,h$ for the indicators of `L` and `H` in a single step. With the adjusted offsets, the input and output words now satisfy

```math
10^lY=X+X^*+a10^w+b,\qquad |Y|=w+h-l .
```

A complete group runs through `LOOOHOOO`, always starting with $2s+1$ digits, where $s=\lfloor M/2\rfloor+2$. Drop at most seven steps at each time boundary. The number $N$ of complete groups then satisfies $12(R-J)\le8N+14$. A group can straddle two rounds. Join compatible rounds from Section 3 and emit all groups starting in the first round. Include a final edge for a group lying wholly within the last round. The resulting graph has 11,491 vertices, 24,774 edges and 231 distinct eight-step labels.

**Remove a pair in every group.** The `L` offset determines the first sum $D(u)$ of the group labelled $u$. For more than one digit, use the following equations for sum $q$, high and low output digits $y,x$, and inner offsets $A,C$. The new sum is $y+x$. For one digit use twice its value as the sum and test the group directly.

```math
A=q+10a-10^h y,\qquad 10C=q+b-10^l x,
\qquad -1\le A<10^h,\quad 1-10^l\le C\le1 .
```

At `L`, the divisibility condition and the high digit range leave just one $q$. Split each vertex by the demands on its outgoing edges. For an edge $i\to j$ labelled $u$, try each demand $z$ at $j$. Propagate the pair for eight steps from $D(u)$ to $z$. Each possible sequence of inner offsets gives a new edge from $(i,D(u))$ to $(j,z)$. Drop a candidate label only if it cannot handle either a single center or one more pair. The final group has no next demand, so removing a pair preserves at least $N-1$ groups.

At width one keep the same split vertices and connect them when the actual final sum is $z$. In every checked layer this graph is acyclic and any path has at most three vertices. A run with $N$ groups needs $N$ vertices even though the last group has no outgoing constraint.

**Repeat four layers.** Merging vertices is safe for this upper bound since every original path still has an image. After removing pairs 11, 15, 19, 23 and so on, delete all sources and sinks once, at a cost of at most two more groups. Layers 22 and 26 coincide **including the edge labels**, with 588 vertices and 52,616 edges. Their four intervening transitions can therefore be reused indefinitely. Removing all $s$ pairs gives

```math
N\le 3+s+2\left\lfloor\frac{s-7}{4}\right\rfloor,
\qquad 12(R-J)\le8N+14 .
```

Combining the two integer inequalities gives $R\le J+\lfloor M/2\rfloor+2$ and $R+7\le M$. The first inequality also holds with $J=0$ whenever $W_0\ge B+106$.

## 6. Reproduction and proof scope

```sh
xmake -b decimal_lifetime
xmake -b decimal_tracking
python3 -I -B scripts/decimal_tracking.py --keep build/tracking
python3 -I -B scripts/decimal_tracking.py --read build/tracking --lean
python3 -B -m unittest tests.test_decimal_tracking
```

[C++](../scripts/decimal_tracking.cpp) solves the carry equations backwards and proposes vertex maps. [Python](../scripts/decimal_tracking.py) constructs the outer paths, joins forward digit tables, checks all 7,079,374 short candidates and reconstructs every graph edge. It accepts a deleted vertex only at a paid layer and only if the vertex had no incoming or no outgoing edge before deletion. The second run reads the retained tables and maps without running the C++ searches.

Lean proves [the return criterion](../formal/DecimalTracking.lean), [the outer identities](../formal/DecimalTrackFrames.lean) and [24 families](../formal/DecimalTrackExamples.lean), including nonpalindromicity throughout the two or three rounds. It also proves the [layer induction and arithmetic bounds](../formal/DecimalTrackBound.lean) under explicit finite hypotheses. The [two-checker replay](../results/decimal_tracking_lean.json) covers 3,635 declarations. The actual tables, search completeness and counts are verified outside Lean.
