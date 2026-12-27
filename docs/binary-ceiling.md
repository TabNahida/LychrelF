# Two joint periods in a binary sum

**English** · [简体中文](binary-ceiling.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** In one binary reverse-and-add, read the two output strips on opposite input columns, from the outside in. Count pairs, ignoring any new leading bit. Let $u,v\ge2$ be the coprime **least** periods of the two infinite words supplying the strips. The words and the input may be chosen for each length.

| Length in pairs | Necessary and sufficient condition |
| --- | --- |
| $2uv$ | One period equals 2. |
| Any specified $m>2uv$ | One equals 2, the other is $6k+3$. |

Thus for $u=2$ and odd $v\ge3$ the maximum is **exactly** $4v$ when $v$ is not divisible by 3, and [unbounded](binary-strips.md) otherwise. With neither period equal to two this gives an upper bound of $2uv-1$. For example, periods 3 and 5 only reach 18 pairs in the [finite census](../results/binary_strips.json). The bound alone would give 29.

## An integer reaching the limit

For periods 2 and 5, the following 46-bit input and its sum have the same width. Spaces in the sum separate the two outer guards, two 20-bit strips and the central pair. The right strip is read from the right.

```text
1010101011110101011100110001101010011000000000
10 10101101011010110101 10 01010101010101010101 01
```

For any admissible finite case, start the low word with `01` and take a high block of length $v$ that alternates from bit $a$. Choose $a=0$ for $v\equiv5\pmod6$ and $a=1$ for $v\equiv1\pmod6$. Its unique equal neighboring pair across the seam proves its least period is $v$. In the notation of the [proof](binary-marks.md), these are the incoming states, repeated modulo six within each of the four blocks of length $v$.

| $a$ | 1 | 2 | 3 | 4 | $S_{4v}$ |
| --- | --- | --- | --- | --- | --- |
| 0 | `333333` | `322011` | `121212` | `201132` | 2 |
| 1 | `220113` | `212121` | `132201` | `333333` | 3 |

Complement both words and send $S$ to $3-S$ if the low incoming carry is one. This permits [embedding](strip-periods.md) in a $2m+6$ bit integer without overflow. Reverse the walk and swap sides to obtain the other order. These statements concern a single addition and impose no condition on subsequent palindrome times.

## Verification

[BitCeiling](../formal/BitCeiling.lean) and [BitStair](../formal/BitStair.lean) prove both tests for actual integers. [Python](../scripts/binary_ceiling.py) rebuilds the local rules from the column equations, checks [206 inputs](../results/binary_ceiling.json) in both orders and compares all 96 saved C++ cases. The second command also runs [two proof checkers](../results/binary_ceiling_lean.json).

```sh
python3 scripts/binary_ceiling.py
python3 scripts/binary_ceiling.py --lean
```
