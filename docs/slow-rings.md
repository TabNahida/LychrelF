# Seven affine tests give exactly the same starts

**English** · [简体中文](slow-rings.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** For every $b=2^r$ with $r\ge1$, every width $D\ge4$ and every index $1\le h\le7$, the [affine test](slow-returns.md) at $h$ is equivalent to the test at one. A search restricted to these indices therefore needs only $2(r+1)$ additions per input. In binary the result holds [at every index](half-cycles.md). For larger bases the computation below gives no exclusion above seven.

The [exact counts](slow-graph.md) now also count the union of all seven tests. For example, at 200 digits in any of the bases $4,8,16,\ldots$, the union contains **142,792,925,317,411,823,944** starts. They are strict Lychrel numbers with pairwise disjoint forward trajectories. Other certificates can cover other inputs.

## 1. One layer around a time cycle

Use the [equal-width reduction](slow-periods.md) and index cyclically modulo $h$. The active inputs start as the $V_i$. The next inputs are the $U_{i+1}$, then the $V_{i+1}$, and so on. For each active input store $(H_i,L_i,t_i,w_i)$ in the [single-index notation](slow-graph.md). Here $H_i$ is its high input digit, $L_i$ its low output digit, $t_i$ its current carry cut and $w_i$ the cut of the next input. Initially every coordinate has the same root.

Choose a low input digit $E_i$ and solve the local equations for the high output $Y_i$ and new cut $Q_i$. The next vector is

```math
(H'_i,L'_i,t'_i,w'_i)=(Y_i,E_{i+1},w_i,Q_{i+1}).
```

The offset matters. The high digit goes to the next input. That input must emit the low digit of the following active input, so the low digit and the cut being saved for later come from the next coordinate. At the center each waiting cut is symmetric, $E_i=H_i$, $Y_i=L_i$, and $Q_i$ is the reflection of $t_i$. All coordinates must close together.

## 2. Eliminate every first departure

Call a vector diagonal if it consists of $h$ copies of **one of the 44 live states** of the index-one graph. A path staying on the diagonal has identical digits at each coordinate. Both $Y_i$ and $E_{i+1}$ are recorded in the next vector, so even the chosen low digits agree. Thus all $U_i$ coincide. The [contraction theorem](../formal/SlowRing.lean) proves the index-one test on the original integer. The converse follows by repetition.

Take all successors of all diagonal vectors, removing diagonal results **only at this first step**. Check at each later layer that no vector closes. Keep every successor, including reentries. The table gives the first empty layer when a coordinate with no possible next local move is discarded immediately. This deletion is safe because closing itself requires a move.

| Index | First empty layer | Peak states | Peak labelled edges |
|---:|---:|---:|---:|
| 2 | 14 | 53 | 93 |
| 3 | 15 | 326 | 787 |
| 4 | 15 | 3,368 | 8,407 |
| 5 | 18 | 31,938 | 92,402 |
| 6 | 19 | 363,458 | 1,205,188 |
| 7 | 19 | 4,385,421 | 14,618,828 |

## 3. Why this covers unbounded exponents and widths

Each vector is a word consisting of one header followed by $r\ge2$ bit columns, least significant first. In every column read the bits of all $h$ coordinates together. The [bit rules](slow-bits.md) process one coordinate at a time. At the end permute the low digits and new cuts cyclically. Finite automata represent whole sets of such words. Their loops allow arbitrary $r$. Extinction after a first departure rules out every input width, regardless of how long the initial diagonal path was.

The [native calculation](../scripts/slow_rings.cpp) uses two symmetries at the first exit. Cyclic rotation relabels the coordinates. Complementing every digit and carry preserves the addition equations and the center conditions, and pairs the 44 templates. One representative per orbit therefore suffices. The engine merges states only after the acceptance flags and sets of labelled edges into each class are stable. Hash matches alone never justify merging.

The [Python check](../scripts/slow_rings.py) uses direct digit arithmetic in selected bases and a second symbolic traversal without symmetry or quotienting at $h=2,3$. The optional audit adds $h=4$. Without the early deletion it takes one extra layer to become empty. The [saved calculation](../results/slow_rings.json) is a finite computational proof. The [kernel replay](../results/slow_rings_lean.json) covers the arithmetic and equal-width reduction. The automata themselves are checked by the programs.

```sh
xmake -b slow_rings
python3 scripts/slow_rings.py --search --lean
python3 scripts/slow_rings.py --audit
```
