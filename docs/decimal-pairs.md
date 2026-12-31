# Decimal periods with two more flat steps than gains
**English** · [简体中文](decimal-pairs.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Record 1 when decimal reverse-and-add gains a digit and 0 when it does not. Suppose these bits eventually repeat a block of length $p$ with two more zeroes than ones. Continue even at palindromes. We ask which patterns could still have palindromic outputs arbitrarily late.

**For $p\ge54$, infinitely many visits require a multiple of eight at least 96.** On the tail, two visits are at least $p-9$ steps apart. A stronger restriction identifies the whole growth block and three possible positions. This is a necessary condition. We do not know a positive integer sustaining any of the listed cycles forever.

## 1. The surviving patterns

A marked position $t$ means that the addition from $x_t$ to $x_{t+1}$ gives a palindrome. Count positions from zero in the displayed growth block, allowing rotation. All phase restrictions below apply sufficiently far into the repeating part.

For odd $k$, put $B_k=0(01)^{(k-1)/2}$, where the power means concatenation. Write $S_k(p)=B_k B_{p-k}$. Its two double zeroes start at 0 and $k$. For $p\ge54$ the following list is exhaustive as an upper bound.

| Block | Possible lengths | Possible late marks |
|---|---|---|
| $S_3(p)$ | 64, 88 | None |
| $S_3(p)$ | $p\ge96$, $p\equiv0\pmod8$ | $-6,-2,3$ modulo $p$ |
| $S_{19}(p)$ | $p\ge256$, $p\equiv0\pmod8$ | None |
| $S_{21}(p)$ | $p\ge162$, $p\equiv2\pmod8$ | None |

At most **one** of the three positions around any one occurrence of `00100` can be marked. The distance to the next cluster is at least $p-9$. More generally any $r$ late visits span at least $(r-1)p-9$ steps. Thus the upper density is at most $1/p$.

For shorter **primitive** blocks the [period census](decimal-periods.md) gives the following possibilities. Here a block is primitive if it does not consist of repetitions of a shorter word.

| $p$ | Block | Phases | Additional restriction |
|---:|---|---|---|
| 4 | `0001` | 2 | Gaps are multiples of 12 and at least 24 |
| 14 | $S_3(14)$ | 0, 8 | |
| 18 | $S_3(18)$ | 3, 12 | Gaps are multiples of 9 and at least **288** |

For period 18, test both source phases at each distance $9,18,\ldots,279$. The 62 two-mark windows all become empty. We do not claim a pair at distance 288 exists. If a block is a repetition, its deficit two forces exactly two copies of a [deficit-one block](decimal-deficit.md), which has no late marks.

## 2. Reduce all sufficiently long periods to 72 cases

Use the [six transitions](decimal-deficit.md) that cost one unit each. Their count in a repeating block is $p-2g$, where $g$ is the gain. There are exactly two such steps. Rotate to put them at 0 and $d$ with $d\le p-d$. The same steps recur on every turn, since nine growth bits determine the outer sum.

* If $d\ge13$, both transitions must be $4\to8$. [Each intervening segment](../formal/DeficitFar.lean) has odd length and consists of a single zero followed by pairs `01`. The [isolated-transition exclusion](../formal/DeficitNeighbour.lean) gives $d\le131$, since a step with 120 preceding and 131 following free steps is impossible. This leaves 60 odd distances.
* If $d\le12$, read from twelve steps before the first transition through the second one. The initial outer sum must be 8 or 17. The second transition ends at 8. [Exhausting the one-column rules](../formal/DeficitEnds.lean) leaves twelve strings. Append the next zero, then keep only the portion from the start of the first equal pair to the end of the last equal pair. The rest alternates. For `00100`, the distance between payments is **5** and the first double zero starts two steps after the first payment. The distance between double zeroes is **3**.

For each of the 72 strings try 120 alternating bits on either side. [Two independent readers](decimal-periods.md) eliminate 69. These tests apply whenever the alternating gap between copies supplies 120 bits. The two sides need not be disjoint modulo the period. At length at least 256 this always works, since the longest string has length 133.

A hit requires a payment within the current and next eleven steps. For each of the three remaining strings try every such position with 90 alternating bits on either side. There are 62 exclusions beyond the three possible positions listed above. Three more tests rule out two marks around the same `00100`, at distances 4, 5 and 9. The [window data](../results/decimal_pairs_windows.json) specify the tests.

## 3. Why the residue restrictions have no upper cutoff

For lengths 54 through 254 there are 2,083 cases needing a cyclic test, including the two small survivors requiring their own mark test. With vertex budgets 470,000, 5,500,000 and 60,000,000 the two programs retain 19, then 7, then 2 words. The last two have lengths 64 and 88 and no marked phase. Exceeding a budget always preserves the preceding layer.

For each $k\in\{3,19,21\}$ take the six excluded even residue classes modulo 16 with representatives in $[256,270]$. There are 18 base tests. Each empties within nine digit pairs. To cover the entire progression, repeat rows 120 through 135 any number of extra times. These rows lie in the alternating part.

Here is the induction. A row stores the prefixes at one phase, with arcs numbered relative to the next row. Initially the two boundaries have identical masks of allowed sums. Scan once around the cycle, deleting sums without incoming support. Check that the updated masks at 120 and 136 agree entry by entry. The block receives and returns the same boundary state, so any further copy makes exactly the same changes. Check this on **every** sweep, including the last one, and also in the reverse direction for outgoing support. The extended rows are built in the same order from these masks. Thus each further column again consists of the original rows and the extra copies. An empty row stays empty in every longer case. The tests omit the additional carry filter used in the fixed-length search.

## 4. Scope and verification

[Lean proves](../formal/DeficitTwo.lean) the two shapes for $p\ge26$ without a graph assumption. [The sweep lemma](../formal/DeficitInsert.lean) proves the general copying argument for deterministic scans. The concrete carry graphs, equality of the boundary masks and mark exclusions are checked by C++ outside Lean. The [late-visit theorems](../formal/DeficitScreen.lean) explicitly take `NoBreak`, `PairScreen` and `Separate` as hypotheses. In particular a cycle with $p\ge54$ and either $p<96$ or $p$ not divisible by eight would yield a Lychrel tail under both [conventions](positive-steps.md), shifting by one term if needed.

[Python driver](../scripts/decimal_pairs.py) · [finite results](../results/decimal_pairs.json) · [Lean replay](../results/decimal_pairs_lean.json)

```sh
xmake -b decimal_exclusion
xmake -b decimal_periods
xmake -b audit_decimal_periods
python3 -B -m unittest tests.test_decimal_pairs
python3 -I -B scripts/decimal_pairs.py --native --threads 3
python3 -I -B scripts/decimal_pairs.py --lean
```
