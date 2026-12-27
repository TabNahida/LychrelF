# All patterns at the binary alternating limit

**English** · [简体中文](binary-patterns.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Fix low period 2 and odd high period $v\ge5$ coprime to 3. Read both sides from the outside inward. Exactly the following number of ordered word pairs attain the [maximum of $4v$ pairs](binary-ceiling.md) in the sum of a positive integer and its reversal.

```math
N(v)=2^{\lfloor (v+1)/6\rfloor}.
```

Different choices of input, depth or carries do not multiply the count. Counting starts at the specified first column. For $v=5,7$ there are two choices each, for $v=11,13$ four, and for $v=599,601$ exactly $2^{100}$ each.

## Build every pair

Start the low side with `01` and repeat. In the high word $B_1,\ldots,B_k$ are independent choices between `010101` and `101010`. Repeat the resulting word four times. Simultaneously complement both words for the other low orientation. Swapping the sides requires reversing their reading order as well.

| $v$ | High word | First carry state | Last carry state |
| --- | --- | --- | --- |
| $6k+5$ | `010` $B_1\cdots B_k$ `10` | 3 | 2 |
| $6k+7$ | `1010` $B_1\cdots B_k$ `101` | 2 | 3 |

For instance, $v=11$ gives `01001010110` and `01010101010` opposite `01`, as well as their complements opposite `10`. The following code selects any index directly, even for very long periods.

```python
from scripts.binary_patterns import count, integer, select
v = 599
x, y, p = select(v, count(v) // 3)
word, output = integer(x, y, p, 4*v)
assert output[3:3+v] == y
assert output[::-1][3:5] == x
```

## Why this list is complete

Use the [state](binary-marks.md) $S_i=2c_i+d_i$. A closing walk would allow arbitrary length, impossible in these residue classes. At column $i$, collect four states at offsets $0,v,2v,3v$. Swap the first two and last two whenever $i$ is odd. The low bits are now always `0101` and all four high bits agree.

For a quadruple $(a,b,c,d)$ the alternating difference gives $a-c\equiv d-b\pmod3$ and $a-c\not\equiv 0\pmod3$. The [transition table](../formal/BitQuads.lean) leaves 22 vertices incident to 24 edges. Each of the two components consists of two length-six loops with one shared vertex. Each loop reads one of the two six-bit choices.

After $v$ columns the quadruple must be $(c,b,e,d)$, with $e=S_{4v}$. Labeling vertices by distance modulo six from the shared vertex forces `3312` to `1322` in the first row and `2213` to `1233` in the second. The forced initial and final paths give [the fragments in the table](../formal/BitBlocks.lean). [Splicing](../formal/BitSplice.lean) shows each path is a single legal carry sequence. A smaller high period would be a proper divisor of $v$, contradicting the [finite length bound](../formal/BitPrimitive.lean).

## Preserving both orientations

In fact **any** valid binary walk of $m$ pairs can be placed in its original orientation, without overflow, in $2m+8$ bits. Prepend mirror sums $1,0,2c_0$ and append the central pair with sum $2d_m$. The sum then starts with bits $1,c_0,d_0$, ends with `001` and has middle bits $d_m,c_m$. This [third guard](../formal/BitPlacement.lean) keeps the requested words even when the low incoming carry is one.

[Lean](../formal/BitCounting.lean) counts the actual patterns by a list without duplicates. [Two checkers](../results/binary_patterns_lean.json) replay the proof. [Python](../scripts/binary_patterns.py) reconstructs the graph, checks all 12 applicable native counts through period 39 and [tests 536 integers](../results/binary_patterns.json) in both orders.

```sh
python3 scripts/binary_patterns.py
python3 scripts/binary_patterns.py --lean
```
