# What ten width changes say about the first palindrome test

**English** · [简体中文](decimal-outlook.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** The inputs 29 and 219 give the same ten width changes, `1000101010`. Their first outputs are 121 and 1131. The first is a palindrome. The second is not. **Every decimal addition that gains a digit and produces a palindrome must begin this same ten-bit record.** The next bit can be either 1 or 0, as 29 and 209 show.

## 1. The complete test

Start at an arbitrary positive integer. Add its decimal reversal ten times, continuing through palindromes. A 1 records an increase in width, a 0 unchanged width. Read the steps from left to right. A visit in this test means **the output of the first addition is palindromic**, regardless of the input or the later nine outputs.

| Number of steps | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Possible records | 2 | 4 | 8 | 14 | 23 | 38 | 60 | 95 | 142 | 208 |
| Allow a visit | 2 | 3 | 5 | 8 | 12 | 18 | 24 | 36 | 46 | 68 |

Take prefixes of the ten-bit table to obtain the earlier columns. Of the **208** possible words, **140 exclude a visit** and **68 allow both outcomes**. Every possible case already has a witness of at most seven digits. In the [table](../results/decimal_outlook.json), the second and third columns are the least starts for a miss and a visit. Zero means no example exists. The last two counts are restricted to starts below ten million. The exclusions hold at every width.

For example, apply the table to the [53-step pattern](decimal-exclusion.md), starting the ten-bit window in turn at each position of the cyclic word. All 53 windows are possible individually. **31** rule out a visit at their first step. The remaining 22 still allow one in isolation. The longer exclusion proof uses both past and future to settle those positions. No finite observation of growth alone can [force a visit](decimal-echo.md).

## 2. Ruling out the other words

Write $T$ for one step and $a,b,c$ for the first three opposite digit sums. Continue reading past the centre, padding with zeros only after the full width. The [two-pair recurrence](decimal-gauge.md) allows an arbitrary inward carry on the high side at each step. For ten steps it admits **210** words. Exactly two are spurious.

| Word | $a$ from its nine-bit prefix | Possible $b$ in the two-pair test |
|---|---:|---|
| `1010010000` | 14 | 18 |
| `1010010111` | 15 | 7, 8, 16, 17 |

For these five pairs, try all 19 values of $c$. [Track three pairs](../formal/LookTriple.lean) for five additions, then two pairs for the remaining five. Neither word survives. At each stage every true carry is among the allowed choices. This gives the upper bound for arbitrary positive integers, including one-digit starts.

If $Tx$ is a palindrome and width stays fixed, the first two sums of $Tx$ are even, with the outer one nonzero. The two-pair test for the next nine steps now leaves 67 words. If width grows, the [column lemma](../formal/MarkerHit.lean) forces each input sum to be either 0 or 11. Every output digit is at most 2. Since the output begins and ends in 1, the next addition has no carries and leaves width unchanged. At $T^2x$ the first sum is 4 and the second lies in $\{0,4,8\}$. All three cases give the same next eight bits, `00101010`.

## 3. Converse and verification

[Lean](../formal/DecimalOutlook.lean) checks the necessary conditions and evaluates the actual integers for every accepted case. The [two-kernel replay](../results/decimal_outlook_lean.json) covers the ten-bit classification, the forced prefix and its sharpness. [C++](../scripts/decimal_outlook.cpp) scans each positive input below ten million. [Python](../scripts/decimal_outlook.py) checks the minima and counts independently by grouping equal opposite sums with multiplicities. The shorter columns and the 53 positions are computed from the table.

```sh
xmake -b decimal_outlook
python3 scripts/decimal_outlook.py
python3 scripts/decimal_outlook.py --lean
```
