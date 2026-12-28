# The shortest decimal middles through four neutral rounds

**English** · [简体中文](decimal-neutral.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Watch 58 digits at each end of a decimal integer. To see them return at steps 11, 22, 33 and 44, the integer needs at least 25 more digits in the middle. At exactly **141 digits** there are **94,335,495,936** such integers. The same count holds after increasing the watched depth by any amount and retaining 25 digits in the middle.

## 1. What is being minimized?

Reverse the decimal digits of a positive integer and add, continuing through palindromes. For a spacing $p$ and fixed depth $d$, compare the initial term with each term at steps $p,2p,\ldots,Rp$. The initial width is $2d+r$. Ask how small $r$ can be. The weaker test compares only the $d$ sums of opposite digits, in order. **The two tests have the same minimum here.** The counts below require literal digit equality, for each fixed $d$.

| Spacing and scope | Rounds | Least $r$ | Sum profiles | Integers |
|---|---:|---:|---:|---:|
| 11, all $d\ge58$ | 4 | 25 | 183 | 94,335,495,936 |
| 12, neutral, $d\ge71$ | 3 | 13 | 13 | 206,744 |
| 12, neutral, $d\ge71$ | 4 | 19 | 595 | 2,309,810,739 |

The [earlier minima](decimal-lifetime.md) at spacing eleven are 2, 6 and 15. At spacing twelve the first two neutral minima are 2 and 7. The [exterior classification](decimal-tracking.md) also permits a second type at spacing twelve. Its nine-pair cycle allows shorter middles. These are finite statements about matching ends.

The [fifth neutral round](decimal-fifth.md) at spacing twelve raises the minimum from 19 to 25 digits.

## 2. Reconstruct an integer

In the [table](../results/decimal_neutral.json) each entry in `cases` gives the phase, the string of pair sums, the single middle digit and the number of integers. Read `0` to `9` as usual and `A` to `I` as 10 to 18. Look up $(H,u,v,L)$ at that phase under `frames`. With $h$ the length of $H$, form the word below. Powers repeat one digit.

```math
H\,u^{d-h}\,X\,v^{d-h}\,L .
```

For example, the three-round row at phase 8 with `D04GHA` and center 5 gives sums $(13,0,4,16,17,10)$. Choose the larger allowed left digit each time. This gives `9049995187004`. A sum $q$ has $\min(q+1,19-q)$ splits. Here $6\cdot1\cdot5\cdot3\cdot2\cdot9=1620$. All splits give the same first image. Different rows cannot describe the same integer because its ends determine the phase and its middle determines the sums and center.

## 3. Why shorter middles fail

For these durations the [neutral cut](decimal-lifetime.md) is forced in the stated cases. Write $e$ for the growth bit and $c$ for the boundary bit. If $X$ has width $m$, the next middle has width $m+e$. Using fixed-width reversal $X^*$, its value must be

```math
X+X^*+(10^e c-1)10^m+c .
```

A negative value or one reaching $10^{m+e}$ fails. Adding one more neutral pair around a working middle preserves this condition throughout. Equivalently, use the repeated part of each exterior one pair further in. Thus if the minimum is claimed to be $r$, excluding $r-2$ and $r-1$ excludes all shorter lengths, one parity at a time. Every shortest middle has first pair sum different from nine.

At each position work with its possible sums through time. A transition fixes the input to the next position, including the two carries. The [forward search](../scripts/decimal_neutral.cpp) uses [a column at a time](../scripts/decimal_sums.hpp), pruning against possible suffixes. An [independent search](../scripts/audit_decimal_neutral.cpp) starts with possible output sums and reconstructs their inputs backwards. Both keep an empty center distinct from a single zero. The final middle is tested by exact addition. The searches must agree on every phase, sum and center at all nine tested lengths.

## 4. Reproduction and proof scope

```sh
xmake -b decimal_neutral
xmake -b audit_decimal_neutral
python3 -I -B scripts/decimal_neutral.py --keep build/neutral
python3 -I -B scripts/decimal_neutral.py --read build/neutral --lean
python3 -B -m unittest tests.test_decimal_neutral
```

[Python](../scripts/decimal_neutral.py) independently constructs the full numbers and checks every step. [Lean](../formal/DecimalNeutral.lean) uses a [shared proof for sets of sums](../formal/DecimalBatch.lean) to verify returns and absence of palindromes throughout the indicated interval for all 791 profiles and all extensions of the neutral ends. [Two checkers](../results/decimal_neutral_lean.json) replay 3,396 declarations. The exclusions and counts use the finite searches outside Lean.
