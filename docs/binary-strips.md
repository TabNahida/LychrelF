# The exact binary exception for coprime periods

**English** · [简体中文](binary-strips.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Fix two coprime least periods $u,v\ge2$. In any base $b\ge2$, a single reverse addition can display arbitrarily many opposed positions of those periods **if and only if**

```math
b=2,\qquad \lbrace u,v\rbrace=\lbrace 2,6k+3\rbrace,\qquad k\ge0.
```

Thus periods 2 and 3, 2 and 9, or 2 and 15 work in binary. Periods 2 and 5 or 4 and 9 cannot persist in any base. For [bases at least three](strip-periods.md) we already know the answer even when the periods share a factor. This page treats only **coprime** pairs.

## 1. A single formula

Use `01` on the low side. On the high side take `100` followed by $k$ copies of `101010`. Repeat each side from the outside toward the center. The high block has a unique cyclic `00` and hence least period $6k+3$. Reverse both blocks and interchange them to get the other order.

Here are 21 pairs at periods 2 and 9. The lines give the input, its digit reversal and their sum. Read the output starting two places in from either end. The two central digits are outside the match.

```text
100110101010100111100110010000110001010101010000
000010101010100011000010011001111001010101011001
101001010101001010101000101010101010101010101001
```

To check the construction, encode the low incoming and high outgoing carries as $s=2c+d$. Keep two states, one facing low bit 0 and one facing low bit 1. After reading each high bit, swap the updated states to restore that order. Starting at $(0,2)$, both high blocks return to the same pair.

```text
100      02 → 11 → 12 → 02
101010   02 → 11 → 12 → 13 → 22 → 12 → 02
```

An odd number of swaps interchanges the two phases, so running twice restores the actual carries. We can stop at any $m$ and complete the input with [two outer pairs and a central pair](../formal/RibbonEmbed.lean). This gives exactly $2m+6$ binary digits, without overflow. The input may change with $m$.

## 2. Why no other coprime pair works

Put the odd period on the high side, reversing both strips and swapping sides if necessary. The [modulo-three argument](binary-phases.md) forces the high period to be a multiple of three and the low period to be even. If the low side fails to alternate, it has a `100` or a `011`. Complementing both sides reduces this to `100`.

Four graphs on nine vertices then force the high word to have period three. Against the three phases of that word, a graph on 64 states forces the low word to have period six. Its least period divides six, is coprime to three and exceeds one. This gives two, contradicting failure to alternate.

The [integer theorem](../formal/BitDisplay.lean) uses the slots of the input, skipping any extra output carry. The argument concerns a single addition. A Lychrel proof also has to control every subsequent addition and rule out palindromes.

## 3. Reproduction

[Python](../scripts/binary_strips.py) rebuilds the graphs, checks both orientations through period 3,003 and verifies the [C++ census](../results/binary_strips.json) with ordinary binary integers. A maximum of `-1` denotes unbounded length. See the [Lean construction](../formal/BitPulse.lean), [necessity](../formal/BitOdd.lean) and [proof replay](../results/binary_strips_lean.json).

Across 96 jobs the C++ search checked 1,787,822,356 records that reached the longer period. Seven jobs admit arbitrarily long matches. The search tests the specified finite ranges. The proof is uniform in the two periods.

```sh
xmake -b strip_limits
python3 scripts/binary_strips.py --search --lean
```
