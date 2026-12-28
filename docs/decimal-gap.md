# A false palindrome at step seven can be arbitrarily early

**English** · [简体中文](decimal-gap.zh-CN.md) · [Topic index](topics.md)

Take the opposite digit sums of `160500100006009090090907910249019790`. A prediction based on the ends allows a palindrome on step 7. The actual seventh term is `19999999999887820345391878899999999991`. Even changing the entire middle cannot give a palindrome through step 18 if the outer 18 sums are fixed.

**The error has no fixed upper bound.** For every required delay we give a prefix that excludes all actual hits for that long. At every greater finite depth there is an extension on which the same model, including [both carry restrictions](decimal-delay.md), still predicts step 7. The prefix changes with the delay. The result leaves the infinite orbit of every particular decimal candidate open.

## 1. The construction

Use `A` through `I` for sums 10 through 18. Fix the outer sums, from the outside in, to `1` followed by $m\ge1$ copies of `F7E10A4201` and then `F70I0I0`. For 100 copies this fixes 1,008 opposite sums and guarantees **1,338 additions** without a palindrome. In general the depth $k$ and guaranteed time $T$ are

```math
k=10m+8,\qquad T=\left\lfloor\frac{40m+14}{3}\right\rfloor .
```

There are $32\cdot86400^m\cdot10^d$ inputs of length $2k+d$ for each $d\ge0$. Multiply the numbers of ordered splits of the sums and fill the middle freely. The first pair must be 1 on the left and 0 on the right, so time zero is safe as well. The [Lean theorem](../formal/DecimalUnbounded.lean) includes an actual input at every such width, even after extending the sums further.

## 2. What the model sees

At a cut after a fixed number of pairs, let $b$ be the high carry coming from the interior, $c$ the low carry going into it and $g$ the growth bit. On a growth let $h$ be the high digit shifted into the middle. Record a step by the integer

```math
u=2b+c+g(4+4h).
```

Code 6 forces the next high carry to be 0 and code 41 forces it to be 1. The two histories below avoid both codes. First use the unextended word. For any desired lookahead, append that many symbols of `I0I0…`. The table refers to the parity of the number appended.

| Extra pairs | Seven high carries | Seven codes |
|---|---|---|
| Even, including 0 | `1110110` | `2 2 2 21 2 7 0` |
| Odd | `0001110` | `1 1 1 26 2 7 0` |

Adding one sum 18 takes the first row to the second. Adding a zero takes it back. At each extension the previous unequal pairs at steps 1 to 6 remain unequal and the new pair at step 7 agrees. [Lean checks this induction](../formal/DecimalForecast.lean) using the actual two transition tests.

The failure persists if every five consecutive steps must admit a genuine middle separately. Use the following seven-digit middles, including leading zeros. The second window starts from the predicted outside digits after one addition. It even ends in a palindrome. The two witnesses for each row may differ on the overlap.

| Extra pairs | Input to additions 1–5 | Input to additions 2–7 |
|---|---|---|
| Even | `9091909` | `9094307` |
| Odd | `0910090` | `2957090` |

For each step, add the middle, its fixed-width reversal and the carry $c$. Check the outgoing carry $b$, keep the residue at the old width and prepend $h$ if the length grew. Checking the first five and last six steps covers every window of length at most five.

## 3. Why an actual match is impossible

[Column addition](../formal/DecimalFrame.lean) gives this table for every choice of incoming carries. Each row shows the leading sum followed by **one** repeated block. The seven sums after the blocks may vary. The carries at the two ends of a block agree, and on growth the shifted high digit also agrees. This is why the same calculation works for any number of copies.

| Step | Leading sum | Repeated block |
|---:|---|---|
| 0 | `1` | `F7E10A4201` |
| 1 | `3` | `AG83109403` |
| 2 | `7` | `1DH620I807` |
| 3 | `E` | `37FD41GH0E` |
| 4 | `5` | `8ADA858F85` |
| 5 | `A` | `H181HAHAHA` |
| 6 | `1` | `9999999999` |
| 7 | `2` | `IIIIIIIIII` |

One of the first two pairs differs at each of steps 1 through 6. Out of all 128 trial carry strings, six give matching ends at step 7 before enforcing the locks. [Move the cut in by one pair](../formal/DecimalCut.lean). Try all 19 sums for that pair and both choices of the next high carry at each time. Even if we drop the final equality test for the new pair, the six histories generate just **24 histories and 24 edges**. They all demand $b=1$ at the fifth addition.

A genuine integer would keep producing such histories at every deeper cut. Beyond its digits the incoming high carry is zero. This contradiction eliminates every step-7 match, including the two histories in Section 2.

## 4. How the delay grows

At time 7 the sum 18 forces two nines at every position of a band of length $L=10m$. The leading sum is 2. The [band estimate](../formal/MarkerBudget.lean) excludes addition $8+j$ if $8+2j+2g_j<4L$, where $g_j$ counts the length increases in the next $j$ steps after time 7. The [outer-digit estimate](../formal/MaximumTime.lean) gives $2g_j\le j+1$ because the leading sum has score 1. It suffices that $3j+10\le4L$. This gives exactly the stated guarantee. We do not claim that the bound is sharp.

[The delay proof](../formal/DecimalGap.lean) and the quantifiers, including arbitrary extra depth, were [replayed by two checkers](../results/decimal_gap_lean.json) over 3,727 declarations. The [independent Python check](../scripts/decimal_gap.py) also reconstructs [the larger block graph](decimal-gap-blocks.md) and checks [integer examples](../results/decimal_gap.json).

```sh
xmake -b decimal_gap
python3 -I -B scripts/decimal_gap.py
python3 -I -B scripts/decimal_gap.py --lean
```
