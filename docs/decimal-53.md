# A 53-step decimal return with 21,276 digits at each end

**English** · [简体中文](decimal-53.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Start with [this 42,615-digit integer](../results/decimal_21276.txt). After 53 reverse-and-add steps it has 42,636 digits. Exactly **21,276 digits at each end** are unchanged. After 1,000 rounds of 53 steps, both ends still agree with the start for at least **11,874 digits** each. The return eventually fails.

A [larger input](decimal-53-record.md) extends the criterion below to every depth from 21,145 through 55,143 and keeps 10,000 digits at both ends for 4,785 rounds.

## 1. What changes at step 53?

Let $T$ be decimal reverse-and-add, continued through palindromes. Opposite sums are the leading digit plus the units digit, the next digit plus the tens digit, and so on. For $1\le p\le53$ there is a positive integer with the first 21,145 opposite sums unchanged at step $p$ **exactly when** one of the following holds. The same criterion works for unchanged digits at both ends.

```math
8\mid p,\qquad 11\mid p,\qquad 12\mid p,\qquad p=53.
```

For $p\le52$ this is the [sharp exterior theorem](decimal-exterior.md). The new example settles the remaining spacing at this depth. More generally the criterion holds at every depth from 21,145 through 21,276. At depth 21,144 there is also a [34-step example](decimal-depth.md). The 8-, 11- and 12-step constructions work to arbitrary depth with varying inputs. The 53-step example by itself gives only a lower bound.

Write the start as $P X Q$, with both ends of length 21,276. The 63 middle digits, including their leading zero, are

```text
049219990999913227499459032299931140000500230000003310041200500
```

The middle grows to 84 digits. Its first and last digits change from 0 and 0 to 6 and 3. The next sum changes from 0 to 9, so the stated depth is exact for this input. Read 1 for a gain of one digit. The growth bits of the first round are

`01010010011100001110001100001010100101010010100010001`

## 2. How many rounds survive?

Compare each round with time zero. The second column is the greatest depth common to **all rounds through that round** for this particular integer. The third column guarantees the same property when the 63-digit middle is replaced by **any** finite string, including an empty string. A dash means the guarantee stops earlier.

| Rounds | Given start | Arbitrary middle |
|---:|---:|---:|
| 1 | 21,276 | 21,263 |
| 2 | 21,264 | 21,250 |
| 100 | 20,326 | 20,284 |
| 500 | 16,531 | 16,298 |
| 1,000 | 11,874 | 11,348 |
| 1,136 | 10,555 | 10,006 |
| 1,195 | 10,007 | 9,402 |
| 1,196 | 9,999 | 9,393 |
| 2,000 | 2,500 | 1,436 |
| 2,145 | 1,124 | 18 |
| 2,262 | 7 | — |
| 2,263 | 0 | — |

At round 1,196 the first 10,002 digits match but only the last 9,999. At round 2,263 the first digit still agrees but both the units digit and the first opposite sum differ. Through step 119,939 there is no palindrome. In particular a long series of returns and repeated growth bits can occur without a permanent return. The decimal Lychrel question remains open.

## 3. A family at every width from 42,552 onwards

Let the replacement middle have length $r\ge0$. Fix just the first and last 10,000 digits of the example. From pair 10,001 through 21,276, preserve each sum but split it freely. At every width $42552+r$ this gives more than

```math
1.38\cdot 10^{8733+r}
```

distinct inputs for which the **same** 10,000 digits return at both ends every 53 steps for at least **1,136 rounds**. No palindrome occurs through **113,736 additions**. For each sum $q$ the two digits have $\min(q+1,19-q)$ ordered splits, and each middle has $10^r$ choices at that length. The [report](../results/decimal_53_rounds.json) lists the multiplicity of each factor. Pair sums completely determine the first image at fixed width. The initial outer sum is odd, so the start is safe as well.

The [arbitrary-middle argument](decimal-guard.md) applies with 21,276 known sums initially. At a boundary, track a set of possible strings of up to 12 further sums. Take both incoming carries beyond each string. If the set would exceed 16,384 entries, remove the last symbol from **all** strings and repeat until it fits. The lost information weakens the guarantee. It cannot exclude a possible input.

The protected part contains the first unequal pair at every step through 113,736 and has seven pairs left then. At positive times both digits of each protected pair are determined separately. At every multiple of 53 the reference digits in that part agree with the start. The two computations of the uncertain endings processed 418,897,046 candidate strings each, counting repetitions at different times. The bounds in the third column need not be optimal.

## 4. Independent checks

[Lean](../formal/DecimalFiftyThree.lean) proves the exact 53-step identity and equality of the two end strings. [Both kernels](../results/decimal_53_lean.json) checked the exported theorems. [Python](../scripts/decimal_53.py) independently verifies the integer arithmetic, the first unequal sum and nonpalindromicity for this first round.

For the longer finite calculations, [CPU](../scripts/decimal_orbit.cpp) and [CUDA](../scripts/cuda_orbit.cu) agree on the full transcript, including all 2,263 return comparisons. Both check the 113,736 cut records against actual integers. The [frontier calculation](../scripts/decimal_guard.cpp) uses parallel five-bit lanes. A [separate verifier](../scripts/audit_decimal_guard.cpp) works with decimal integer blocks. These finite checks lie outside the Lean statement.

```sh
python3 -I -B scripts/decimal_53.py
python3 -I -B scripts/decimal_53.py --lean
xmake -j 3 decimal_orbit decimal_guard audit_decimal_guard
python3 -I -B scripts/decimal_53_rounds.py
python3 -B -m unittest tests.test_decimal_53
```

[Optional CUDA replay](../scripts/decimal_53_rounds.py)

```sh
xmake -b cuda_orbit
python3 -I -B scripts/decimal_53_rounds.py --cuda
```
