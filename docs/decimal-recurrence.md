# How far apart must decimal palindrome visits be?

**English** · [简体中文](decimal-recurrence.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Count palindromic outputs of decimal reverse-and-add. Along intervals of increasing length, if the average gain in width approaches one digit per four additions, the upper limit of the fraction of visits is **at most $1/156$**. This also holds along a subsequence and for intervals starting at different points. No periodicity assumption is needed for this conclusion.

The proof uses three finite bounds. Lean checks the passage from those bounds to arbitrary lengths. The finite searches have separate arithmetic checks. None of these estimates rules out a first palindrome for 196.

## 1. Visits on a repeated growth pattern

Write 1 for gaining a digit and 0 otherwise. An interval may start at any rotation of a block and end in a partial copy. A visit is indexed by the addition producing the palindrome. Phases start at zero in the printed block. Count the earlier and later additions **inside the same interval**, excluding the tested step. Apply both margins to every visit being compared.

| Growth | Earlier | Later | Phase | Two visits | Three visits | Four visits |
|:---|---:|---:|---:|---:|---:|---:|
| `0001` | 78 | 90 | 2 | 48 | — | — |
| `0001` | 195 | 189 | 2 | **156** | — | — |
| `000100011` | 205 | 242 | 4 | 9 | 36 | **108** |
| `00001110001` | 290 | 345 | 3 | 66 | **264** | — |

Every span is a lower bound on the last time minus the first. The visits can be nonconsecutive. For example, the last line allows at most two visits in any 264 successive eligible outputs. This gives upper densities $1/156$, $1/36$ and $1/132$ on the three respective periodic tails. Attainment is open. The [period census](decimal-periods.md) shows why these are the three relevant blocks through least period 13.

## 2. Why two sets of prefixes help

The [open interval test](decimal-exclusion.md) reads one more pair of opposite digits in every row. A vertex records a whole prefix of input sums. At each chosen time require equal output digits at every pair so far. At other times impose only the arithmetic and width changes. Prune in both time directions. Shortening the time interval after a layer may admit extra paths. It cannot discard the actual one.

On a flat step producing a palindrome there are no carries. At the outermost pair the two incoming carries must agree, and the low one is zero. The high outgoing carry is also zero. Hence the sum is at most nine, the next low carry vanishes, and induction continues inward. Thus each sum at such a marked input fits in one decimal digit.

For `0001`, suppose two visits are 108 steps apart. Use both visits in every pass. First retain the 34,952 possible prefixes of 40 sums at the earlier input. Restart around the later input, enforcing those prefixes at the earlier time. Keep 17,165 prefixes of length 27 at the later input. Return to the earlier origin with **both** restrictions. The 34th pair has no path.

Every saved prefix set comes from the preceding calculations. A real path would have to belong to each projection, so intersecting the restrictions is safe. Recentring moves both time coordinates by the same amount. The relative phase stays fixed since the gap is a multiple of four. If a row has already been trimmed away, it supplies no further restrictions in that pass.

For three or four visits, check subsets as well. A gap of 66 is still possible under the pair test for `00001110001`. The triple $0,66,132$ is already impossible at pair 22. Enumerating the allowed phase positions and removing every configuration containing a forbidden subset gives the table.

## 3. A local result without a search hypothesis

For $t$ additions let $g$ be the gain in width, $H$ the number of palindromic outputs and $A_i$ the sum of the two outer digits before addition $i+1$. Use the [quarter-rate potential](decimal-quarter.md) $P$ and the nonnegative integer cost

```math
U=4g-t+P(A_0)-P(A_t).
```

**If $U\le2$, remove six additions from the start and twelve from the end. Every four consecutive additions left gain exactly one digit.** Subtracting the equations for two overlapping groups of four shows that the remaining growth is a rotation of `0001` repeated whenever at least four steps remain.

It suffices to track the two outer sums. For each of $18\cdot19=342$ states and each budget from zero to two, record the maximum reachable lengths on the left and on the right, capped at 6 and 12. Extend one step in each direction using the two choices of the inner carry. Whenever both caps can be reached with total cost at most two, the first sum is in $\lbrace1,2,5,10\rbrace$. A move inside this set costs zero and follows $1,2,5,10,1$. [Lean checks](../formal/QuarterStripe.lean) the inequalities on all 684 moves and their implication for actual integers.

## 4. A uniform inequality for all positive starts

With the first two lines of the table and the [105-term bound](decimal-window.md),

```math
156H\le t+4121+4276\lfloor U/3\rfloor .
```

First suppose $U\le2$. At $t\ge402$, take the first and last 105 outputs. Each contributes at most 12. The next 96 on each side have the margins for spacing 48, so each side contributes at most two more. In the middle $m=t-402$ steps the margins give spacing 156 and hence $156H_{\mathrm{mid}}\le m+155$. This gives $156H\le t+4121$. For $210\le t<402$, just keep the two ends of 105 and apply spacing 48 to the rest. For $t<210$, two pieces of at most 105 suffice.

In general, cut just before the cost first reaches three or more. Charge that single step at most one hit and restart the argument afterwards. The step itself adds at most 155 to $156H-t$, giving $4121+155=4276$ per cut. Additivity of the cost permits at most $\lfloor U/3\rfloor$ cuts. Since $P$ lies between 0 and 4, this also gives

```math
468H+4273t\le17104g+29467.
```

Divide by $t$ and take the upper limit when $g/t$ tends to $1/4$. [Lean verifies the counting argument](../formal/QuarterCount.lean) with the three finite bounds as explicit hypotheses, including the rational estimate for every precision. [The export](../results/decimal_recurrence_lean.json) keeps those hypotheses visible.

## 5. Reproduction

[Time intervals and projection lengths](../results/decimal_recurrence_windows.json) · [counts and digests](../results/decimal_recurrence.json) · [Python checks](../scripts/decimal_recurrence.py)

The 191 tests use 236 passes. The [signed-offset implementation](../scripts/decimal_exclusion.cpp) stores words. The [ordinary-carry implementation](../scripts/audit_decimal_periods.cpp) reconstructs prefix ranks from parent links. The replays compare layer counts and all projection sizes and endpoints, then require both tests to become empty at the stated pair. The 105-term result has its own reproduction instructions.

```sh
xmake -b decimal_exclusion
xmake -b audit_decimal_periods
python3 -I -B scripts/decimal_recurrence.py
python3 -I -B scripts/decimal_recurrence.py --search --threads 2
python3 -I -B scripts/decimal_recurrence.py --lean
```
