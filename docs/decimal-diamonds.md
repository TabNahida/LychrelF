# Twelve-step sampling leaves at most one palindrome
**English** · [简体中文](decimal-diamonds.zh-CN.md) · [Topic index](topics.md)

**Read the label of the starting integer. It tells you the only step worth checking.** This theorem uses the 26 labels marked ◆ in the [decimal table](decimal-sampling.md). Each label specifies the first three or four sums of opposite digits. The eight three-sum labels allow any fourth sum.

## 1. Finite theorem

Start at any positive decimal integer $x_0$. Form $x_{t+1}=x_t+\mathrm{rev}(x_t)$ with ordinary unpadded reversal. Continue even after a palindrome. Assume that $x_0$ and $x_n$ have ◆ labels and that the gaps between successive ◆ labels never exceed **12 additions**. Count palindromes in $x_1,\ldots,x_n$.

| Initial label | Only possible step | Example $x_0$ | $n$ | Palindrome |
|:---|---:|---:|---:|---:|
| `455A` | 4 | `100119553` | 7 | `8944444498` |
| `7GHC` | 8 | `17832199996` | 11 | `89446611664498` |
| `GI8D` | 9 | `79049399899` | 12 | `894410484014498` |
| `8946` | 10 | `100041996497` | 13 | `8944775555774498` |
| Other 22 ◆ labels | None | | | |

All four rows occur for actual integers. In the last row with a hit the observations at times 0, 1, 2 and 13 are `8946`, `GI8D`, `7GHC` and `6ABC`. This proves the cutoff at 10 is sharp. A possible hit always begins with `8944` and ends with `4498`. For a shorter interval ignore steps outside the interval.

**The initial label also determines every growth bit and the phase at each ◆ observation.** Advance along its row in the table once per addition, even while the orbit leaves the table. A gap of 13 fails for this prediction. The integer `140479597` starts at label 2, returns at step 13 with label 6 instead of 7 and gains no digit at step 12 despite a predicted gain. This example concerns prediction alone.

## 2. Where the cutoff comes from

Digits `A` through `I` denote 10 through 18. At a cut after four sums, try each possible high carry from the interior. Leave the low carry zero at the outer edge. [Ordinary column addition](../formal/TemplateStep.lean) gives the growth bit and four new sums. For every real palindrome all four output pairs must agree. This test can also accept a nonpalindrome.

[Stop at the first return](../formal/SpacingCheck.lean) to a ◆ label within 12 steps. Identify choices giving identical observations, growth and alignment. The [independent enumeration](../scripts/decimal_diamonds.py) gives 183 returning paths from 170 starting quadruples. Only two paths have any four-pair alignment. The bold step counts below refer to outputs, starting at one.

- **Step 4** on a seven-step return

```text
455A 8AB0 H131 8944 GI88 7GHG FDGE 6ABC
```

- **Step 8** on an eleven-step return

```text
7GHC FDG6 6ABD D148 455C 8AB4 H13A 8944 GI88 7GHG FDGE 6ABC
```

In both cases the input sums `8944` become `GI88`. If the result is a palindrome, halving those even sums gives its four outer digits. The event cannot be moved arbitrarily far from the start. The following [two obstructions](../formal/SpacingBlocked.lean) use the actual carries in wider windows.

1. **Before `455A`.** If this label occurs after the start, the preceding term must be `D146`. Append the next four terms of the first path. No choice of the fifth sum and the interior carries can follow all five transitions. Hence this path can give a palindrome only from time zero.
2. **Before `7GHC`.** With three earlier terms their labels or four sums must be `H133` or `H13C`, then `8946`, then `GI8D`. Continue from `7GHC` through `D148`. Starting at `H13C` fails already at five sums. Starting at `H133` forces `H1339` at depth five and `H13399` at depth six. No seventh sum works. The second path must therefore start by time 2. Its eighth output has time at most $2+8=10$.

## 3. Infinite implication and verification

If the observations continue forever with gaps at most 12, then **$x_{11}$ and all later terms avoid palindromes**. For the [positive-step definition](positive-steps.md) the initial integer itself qualifies if its one indicated output, when applicable, is clear. With gaps at most 10 only step 4 from `455A` needs checking. With gaps at most 7 the later observations may use **any of the 125 labels**. The [seven-step forecast](decimal-sampling.md) then forces those observations to stay in the ◆ subset.

The [finite classification](../formal/SpacingBound.lean), [conditional infinite theorems](../formal/Spacing.lean) and [integer examples](../formal/SpacingExamples.lean) have Lean proofs. **No integer has been shown here to satisfy the infinite sampling hypothesis.** Neither the examples nor a long run of predicted growth bits proves that condition.

[Enumeration](../results/decimal_diamonds.json) · [Kernel replay](../results/decimal_diamonds_lean.json)

```sh
python3 -I -B scripts/decimal_diamonds.py
python3 -I -B scripts/decimal_diamonds.py --lean
```
