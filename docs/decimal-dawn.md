# The sharp 29-step threshold for a growing decimal palindrome

**English** · [简体中文](decimal-dawn.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Start at any positive decimal integer $x_0$. Obtain $x_{t+1}$ by adding the decimal reversal of $x_t$, even after a palindrome. Suppose $x_j$ is a palindrome **and** has one more digit than $x_{j-1}$. Whenever $j\ge29$, three conclusions hold.

1. The palindrome starts with `121000` and ends with `000121`.
2. The outputs at $j,j+1,j+2$ are palindromes. **None** of the 22 outputs from $j+3$ through $j+24$ is a palindrome.
3. The 35 growth bits from addition $j$ through addition $j+34$ are forced. A 1 means the width grows.

```text
10001010101010101001001010101010010
```

[Lean checks all three statements](../formal/DecimalDawn.lean) together with the [prefix theorem](../formal/DawnProfile.lean). The hypothesis allows earlier visits. **The threshold 29 is sharp for the prefix.** We make no optimality claim for the 22 or 35. For an addition at any age, [ten growth bits](decimal-outlook.md) already follow from a growing palindrome.

## 1. Both sides of the threshold

At step 28 the following start produces a growing palindrome beginning with `111101`. The outputs at 25, 28, 29, 30 and 31 are palindromes, so even a fourth consecutive visit is possible. Each pair of lines gives the input followed by the indicated output.

```text
17090032000000000000020600002212919282335405694399069190
111101111000000000000001111111111111111111100000000000000111101111
```

At step 29, the next start gives its **first** palindrome, with growth. This verifies that the hypothesis at the threshold really occurs.

```text
120004000001270000000100001960749427770499997054962891
121000000000001210001222100000000000001222100012100000000000121
```

[Lean evaluates both examples](../formal/DawnExamples.lean). An additional [finite census](../results/decimal_dawn_centres.json) gives the displayed starts as the **least** satisfying the respective tests below. The census counts all qualifying starts at the first possible width. It imposes no condition on earlier visits.

| Test | Least input width | Count there |
|---|---:|---:|
| Growing palindrome at 28 beginning with `11` | 56 | 15,724,246,696,875,335,583,744 |
| Growing palindrome at 29 | 54 | 2,243,792,130,037,137,099,681,600 |

## 2. Reading eight pairs backwards

Let $q_i$ be the sum of the digits at depth $i$ from the two ends of the input to addition $j$. Use both streams over the full width and [extend by zeros](decimal-padding.md). A [growing palindrome](../formal/MarkerHit.lean) needs every sum to be 0 or 11, with $q_0=11$. Write 1 for 11 and 0 for 0. There are 128 possible eight-symbol strings before testing any history.

Keep the first eight sums of a possible predecessor without fixing the ninth carry. At one pair, let $d$ be 1 or 10 according to the width change. Write $a,c$ for the high offset and low carry before the pair, and $b,e$ for their values one pair further in. For output digits $H,L$ we need

```math
q+10a=dH+b,\qquad q+c=L+10e,\qquad r=H+L.
```

Here $r$ is the prescribed output sum. The offsets range from $-1$ to $d-1$ and the carries are bits. Start with $a=c=0$ and require positive outer input sum and output leading digit. [The inverse table](../formal/DawnGate.lean) gives at most two choices at a pair. Every genuine predecessor occurs in this calculation, including at widths below eight. A path in the table can still fail at the actual centre.

**At most four strings survive 28 prior additions.** All have prefix `110000`. For each of the other 124, [the certificate](../formal/DawnCheck.lean) assigns a positive bound to it or to a shorter prefix. Every possible predecessor has a prefix with a strictly smaller bound. Rank 1 therefore rules out even one predecessor. By [induction on the actual time](../formal/DawnRank.lean), a prefix of rank $r$ cannot occur after $r$ or more additions. The largest required rank is 28. The table uses 963 entries. The hash only selects an entry. The proof checks its full key and every reference.

The forced sums are $11,11,0,0,0,0$. Reading the units first gives digits $1,2,1,0,0,0$. Palindromicity gives the same digits at the high end. The [width estimate](../formal/SpatialClock.lean) ensures there are at least six positions. The independent height calculation also excludes every other prefix starting in `11` after eight prior additions, so the first line of the census covers every prefix violation at step 28.

## 3. From a necessary prefix to a gap

Every digit of the new palindrome is at most 2. Doubling twice gives two more palindromes without carries. By then the first seven sums are exactly one of

```math
(8,16,8,0,0,0,0),\qquad (8,16,8,0,0,0,8).
```

The seventh digit of the original palindrome is either 0 or 1 because the sixth input pair has sum zero. [The forward proof](../formal/DawnFork.lean) branches on the next inward carry. Each branch checks the growth bit, checks unequal output digits where required, and may discard inner sums before continuing. Sharing identical subproofs takes 181 nodes. The [conclusion](../formal/DawnTriple.lean) only needs the six specified input sums and a growing palindrome, so it also applies to earlier hits that satisfy those sums.

## 4. How the least starts were found

The [C++ census](../scripts/decimal_dawn_centres.cpp) cuts off the same number of pairs at every time. It keeps the entire vector of sums at each time and the two offsets on transitions. For the remaining middle it works backwards with a finite acyclic graph of words. A word reads opposite sums inwards, then ends with either an empty centre or one specified digit. A state stores the union of all permitted continuations. Merging branches **before counting** avoids counting the same input twice.

For a middle of width $m$ the next middle has value $y$ given by the following equation. Reversal uses exactly $m$ digits, including any leading zeros.

```math
y=x+\mathrm{rev}_m(x)+c+a10^m,\qquad 0\le y<d10^m.
```

One pair uses the equations from Section 2. At $m=0$ or $m=1$ the formula closes the centre directly. These are the [exact peeling rules](decimal-language.md). At the final time before the marked addition allow sums 0 or 11 and only zero as an unpaired digit. For sufficiency, divide the sum word by 11 to obtain a symmetric binary digit word. The addition result is its value times 11 in decimal, a palindrome with one extra digit.

If $n$ additions precede the marked step, the [upper growth bound](../formal/MaximumTime.lean) allows at most $\lfloor(n+3)/2\rfloor$ extra positions. At each node keep the shortest strings, count all digit choices at that length and remember the least one. For a pair of sum $q$, the high digit ranges from $\max(e,q-9)$ to $\min(9,q)$, with $e=1$ at the outermost pair and zero elsewhere.

For the two searches the main cuts use 13 and 9 pairs. A second run uses 14 and 8. Both start the main range at twice the cut depth. For shorter inputs use two pairs, then direct arithmetic below four digits. Both runs give identical minima and counts. The [independent check](../scripts/decimal_dawn.py) compares short cases with integer arithmetic. The exhaustive minimality and counts are computational. The [two-kernel replay](../results/decimal_dawn_lean.json) covers the actual examples, sharp threshold, forced word and visit gap.

```sh
xmake -b decimal_dawn
python3 scripts/decimal_dawn.py
python3 scripts/decimal_dawn.py --lean
xmake -b decimal_dawn_centres
python3 scripts/decimal_dawn.py --centres
```

The [files with the verified starts](../results/decimal_dawn.json) do not settle whether growing palindromes occur arbitrarily late, or whether any particular orbit avoids every palindrome.
