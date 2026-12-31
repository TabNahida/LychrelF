# Removing false palindrome times by looking back

**English** · [简体中文](decimal-refine.zh-CN.md) · [Topic index](topics.md)

The [104 sums at step 120,461,000 of 196](decimal-chain.md) exclude palindromes at all of the **next 599 steps**. The same conclusion holds for every decimal completion of these sums. A direct forward calculation stalls after 578 steps. Three passes over a graph of possible additions settle the longer interval. Whether any completion can hit at step 600 remains undecided here.

## Why the first pass stops too soon

At each time retain $d$ sums $q_i$ of opposite digits, indexed from zero at the ends. Read the full integer in both directions, padding with zero only beyond its width. For $h=0,1$ form

```math
R_d(h)=h+\sum_{i=0}^{d-1}q_i10^{d-1-i},
\qquad
L_d=\sum_{i=0}^{d-1}q_i10^i.
```

Read the first $d$ digits of $R_d(h)$ and the last $d$ digits of $L_d$ in reverse order, retaining zeros in the latter. Add these streams position by position to get the next word. Mark the choice of $h$ if the two streams agree. A real palindrome forces a mark, but a mark might come from an impossible sequence of inner carries.

There is a separate state for each retained word at each time. To keep at most 262,144 states in a layer, truncate all words in that layer to a common depth and merge equal prefixes. Some distinct histories then have the same successor. For example, with a limit of just ten states and seed `HH668I6` the first pass marks step 18. A second pass removes that mark and proves that all 20 tested steps are clear.

## What survives a pass

1. Start from the original sums. Build every reachable layer up to the horizon. Keep a mark for an immediate match and a separate edge to continue. The same carry can have **both**.
2. Work backwards from all marks. Delete a continuation if its destination cannot reach any later mark. Keep immediate marks even at a dead end.
3. Restart from the original sums. With fewer paths, more columns often fit in the same space. At each time use at least the previous pass's depth. Within each pass the depth never increases along time.
4. Map each new carry back to the old cut. Retain a continuation only if its old continuation survived. Require a new mark to have an old mark as well.

For a new depth $d$ and previous depth $m\le d$, the bit seen at the old cut is

```math
\left\lfloor\frac{R_d(h)}{10^{d-m}}\right\rfloor -
\sum_{i=0}^{m-1}q_i10^{m-1-i}.
```

It need not equal $h$. For any actual palindrome, take the true incoming carries along its path. The formula gives precisely the true carries of the preceding pass. Every prefix on this path is reachable, and every remaining suffix leads to the actual mark. Forward construction and backward deletion therefore preserve it. This argument works for each possible time separately, including visits after an earlier palindrome.

## The 104-sum calculation

| Pass | Layers visited | States before pruning | States kept | Steps with marks |
|---:|---:|---:|---:|---|
| 1 | 599 | 57,901,514 | 16,096,024 | 579, 585, 586, 588, 595 |
| 2 | 595 | 56,300,380 | 4,485,585 | 585, 586, 595 |
| 3 | 574 | 51,689,434 | 0 | None |

The later passes stop when no continuation survives. Since a real hit must have survived every preceding pass, even the shorter final pass settles the original horizon. There are **165,891,328** states in total before pruning. The [report](../results/decimal_refine.json) gives the mark counts per step and fingerprints of the layer summaries.

## What was proved and what was computed

[Lean](../formal/RefineGraph.lean) proves conservation of actual paths under each pass, including the [carry projection](../formal/RefineColumns.lean), and the exclusion rule when no marks remain. A separate [exactness theorem](decimal-horizon.md) shows how much information suffices to recover all possible times for a given starting integer. The [kernel report](../results/decimal_refine_lean.json) includes the statements and the negative control.

The specific graph counts and the link to 196 are computational. [C++](../scripts/decimal_refine.cpp) adds individual columns, reads the carry at the old cut, sorts prefixes and merges them. [Python](../scripts/decimal_refine.py) adds whole decimal integers, uses the quotient above and merges in encounter order. The two checks agree on every layer's depth, vertex count, mark count, surviving vertex count and surviving edge count.

```sh
xmake -b decimal_tail
xmake -b decimal_refine
python3 -m unittest tests.test_decimal_refine
python3 -I -B scripts/decimal_refine.py --verify
python3 -I -B scripts/decimal_refine.py --lean
```
