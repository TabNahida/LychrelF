# Five possible starts of a decimal palindrome
**English** · [简体中文](decimal-templates.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Write 1 when adding the decimal reversal increases the width, 0 otherwise. Suppose a stretch of **at least 492 additions** has least growth period **at most 15**. Consider a palindrome produced by an addition with at least **118 earlier and 236 later additions** in that stretch. Its **first digit alone** determines the growth block and the position of the producing addition within that block.

| First digit | Required prefix | Growth block | Phase | Depth | Remaining prefixes |
|---:|:---|:---|---:|---:|---:|
| 5 | `52333` | `0001` | 2 | 14 | 1,283 |
| 1 | `1477` | `000100011` | 4 | 11 | 2,270 |
| 9 | `970155` | `00001110001` | 3 | 11 | 151 |
| 3 | `3597894` | `00100101010101` | 0 | 9 | 18 |
| 8 | `882676` | `00100101010101` | 8 | 9 | 27 |

Start from a positive integer and continue even through palindromes. Count phases from zero in the printed block. The interval may start at any rotation and end in a partial copy. The last column counts input sum prefixes in a relaxation. **These are necessary conditions.** We do not know that any of the five types occurs with these margins.

For example, if a visit begins with 3 and a later one with 8, the difference of their times is 8 modulo 14. In reverse order it is 6. Visits with the same leading digit differ by a multiple of the corresponding period. For the first three rows there are also [joint spacing bounds](decimal-recurrence.md). On an eventually periodic record of least period at most 15, all sufficiently late visits therefore share a first digit or use only 3 and 8.

## 1. From the growth record to the digits

The [period census](decimal-periods.md) leaves nine blocks. Its 355-step windows test the phases through period 13. For period 14 the four sums below leave just phases 0 and 8 with equal output pairs. Every remaining phase is flat. On a flat step, a palindromic output forces each input sum below ten. Its high and low output digits are both that sum, by the [carry criterion](../formal/GuardFirst.lean).

Anchor the producing addition at time zero. Start with the additions in $[-118,237)$, require matching outputs at the anchor, and extend the sum prefixes one place inward at a time. At some depths we discard outer time rows to limit the graph size. The [schedule](../scripts/decimal_templates.py) gives every cut. The last layer retains the anchor. The two programs agree on the surviving counts at every depth and find just one prefix of the displayed length in each case.

## 2. The literal ends also repeat

For $N$ additions write $x_t$ for the input at time $t$ and $x_N$ for the last output. At each $L\le t\le N-R$, take the first $k$ sums of opposite digits, starting at the ends. Continue through the centre and pad with zeros only beyond the full digit word. The allowed labels follow one cycle in the [list of 125 labels](decimal-sampling.md). For rows with fewer columns, truncate each label to $k$ sums. For `0001` the four-sum row has an additional condition explained below.

| Block | $k$ | Depth | $L$ | $R$ | Cycles × length |
|:---|---:|---:|---:|---:|:---|
| `01` | 3 | 3 | 15 | 24 | 1 × 8 |
| `0001` | 2 | 5 | 10 | 36 | 1 × 4 |
| `0000111` | 4 | 16 | 60 | 304 | 1 × 7 |
| `000100011` | 3 | 11 | 151 | 88 | 2 × 9 |
| `000100011` | 4 | 13 | 155 | 117 | 2 × 9 |
| `001010101` | 4 | 8 | 99 | 68 | 1 × 9 |
| `00001110001` | 4 | 14 | 22 | 361 | 1 × 11 |
| `00010010111` | 4 | 10 | 29 | 74 | 2 × 11 |
| `000100100011` | 4 | 19 | 283 | 280 | 2 × 12 |
| `00100101010101` | 4 | 8 | 58 | 63 | 1 × 14 |
| `0001`, before a visit | 4 | 14 | 200 | 367 | 1 × 12 |

Each consecutive pair of labels determines the actual outside digits of the output. The input sums determine the low digits by ordinary addition. Subtract each low digit from its output sum to get the high digit. Consequently the same period works for both literal ends one step after the left margin and up to the right margin. For instance, `01` has a two-step growth cycle but an eight-step cycle of three literal digits at each end. The [full table](../results/decimal_templates.json) lists the input sums, output prefix and output suffix in ordinary reading order.

**The two branches of `000100011`.** The four-sum cycles cannot switch. The one starting with `16A7` has an odd sum in every label, so no input on that cycle can be a palindrome. The other starts with `16B7`. Two actual integers in the [result file](../results/decimal_templates.json) follow the latter and former growth records for 395 and 440 additions respectively. Starting at time zero their four sums agree with the corresponding cycles for 371 and 412 consecutive inputs. These examples leave the pattern.

**History of `0001`.** Put $I=[200,N-367]$. At depth 14 all eligible leaves are among the 5,946,767 fully surviving vertices, which give 31 four-sum labels. Trace backwards from the sources of all possibly palindromic edges. Only 12 labels remain, with a unique next label along a history and just `5233` at the source of a possible visit. If the step from $x_j$ to $x_{j+1}$ produces a palindrome and both times are in $I$, the 12-cycle is compulsory on $[200,j]$. There is no condition on the destination of that last edge from this backwards test.

In particular, if `0001` continues forever, observing any other label from time 200 on rules out every later palindrome. Under the [positive-step convention](positive-steps.md) that input would be Lychrel. Its successor also passes the convention that tests time zero. No integer is known here to satisfy this infinite hypothesis.

## 3. Certifying the margins

A prefix belongs to a phase. Extend it by all sums from 0 to 18 and repeatedly delete children lacking a predecessor or a successor. A deleted child stays in the proof as a leaf. Extend surviving children to the chosen depth. The surviving leaves there share a saturated score.

Give each internal prefix an entry and an exit, and each leaf a single point. Entry to child entry and child exit to exit cost zero. Join a possible source exit to a target entry at cost one whenever either child is deleted. A real addition goes up to the first depth at which one of its endpoints was deleted, crosses this edge, then goes down to its actual destination. If both survive at full depth, it stays at the saturated point. For every arc $u\to v$ of cost $w$ verify

```math
P(v)\ge\min(65535,P(u)+w),\qquad F(u)\ge\min(65535,F(v)+w).
```

Thus the leaf at time $t$ has scores at least $\min(65535,t)$ and $\min(65535,N-t)$. Read every leaf with $P\ge L$ and $F\ge R$. For `0001` at four sums the total equals the number of fully surviving leaves. Since all of these qualify, no early deletion can contribute an additional case.

The [signed calculation](../scripts/decimal_periods.cpp) solves the score inequalities. The [ordinary-carry reader](../scripts/audit_decimal_periods.cpp) reconstructs the graphs in reverse vertex order and checks the inequalities directly. Across the eleven tests it reads 116,967,549 pairs of scores and checks 181,928,975 unit transfers, plus the zero-cost links. The time windows also have [two](../scripts/decimal_exclusion.cpp) [implementations](../scripts/audit_decimal_periods.cpp).

[Lean](../formal/TemplateScore.lean) proves the score argument and [how to recover literal pairs](../formal/TemplateStep.lean). The large graphs, the coverage by the nine blocks, the reverse search and the five prefix projections use finite computation outside Lean. The [sparse sampling results](decimal-sampling.md) have independent Lean proofs.

```sh
xmake -b decimal_exclusion
xmake -b decimal_periods
xmake -b audit_decimal_periods
python3 -I -B scripts/decimal_periods.py --windows
python3 -I -B scripts/decimal_templates.py --search --threads 2
python3 -I -B scripts/decimal_templates.py --lean
```
