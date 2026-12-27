# Counting pairs with one alternating output

**English** · [简体中文](strip-alternating.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Read a low strip of least period 2 and a high strip of odd least period $v\ge3$ after one reverse addition. In bases $b\ge4$ the number $N_b(v)$ of patterns attaining the [maximum length](strip-two.md) can grow exponentially in $v$. When [both periods are at least three](strip-shapes.md) and coprime, the number stays bounded for fixed $b$.

The first matched position fixes the phase on both sides. Record two low digits and the first $v$ high digits, including any zeros. Each pair is realizable in an ordinary positive integer. Different inputs or different carry assignments for the same words count once. Swapping periods gives the same count by reading both strips backwards and interchanging them.

In [base three](ternary-strips.md), only two or six patterns occur. The high word is fixed by its first digit and the low pair.

## 1. Exact counts

Write $g=2$ in base four and $g=1$ otherwise. For $v\ge5$ put $t=(v-5)/2$.

| Case | Matched positions on each side | $N_b(v)$ | Base ten |
| --- | ---: | ---: | ---: |
| $v=3,\ b=4$ | 7 | 2 | — |
| $v=3,\ b\ge5$ | 5 | $10b-12$ | 88 |
| $v=5$ | 9 | 2 | 2 |
| $v=7$ | 11 | $16(b-3)+4g$ | 116 |
| $v\ge9$ | $v+4$ | $64(b-3)4^{t-2}+14g3^{t-2}$ | 462 at $v=9$ |

For decimal $v=9$, pattern zero has low word `01` and high word `001190020`. Here is an input and its sum. Read the high side from the third digit on the left, the low side from the third digit on the right. Each side gives thirteen positions.

```text
10900990019001091000010000200100
11001190020001110010101010101001
```

## 2. Why 88 patterns give 102 paths

For $v=3,\ b\ge5$, take the low word $(x,z)$ with $x<z$ and then complement all digits in $b-1$ to get the other half. Here is the complete list for ascending words. Put $n=b-1$.

| Low | High words |
| --- | --- |
| $(0,1)$ | $010,\ 00n,\ 10n,\ 11n$ |
| $(0,2)$ | $11n$ |
| $(x,z),\ z=x+1,\ 1\le x\le b-2$ | $(x,z,x),\ (z,x,x-1),\ (x,z,x-1),\ (z,z,x-1)$ |
| Same, also $x\le b-3$ | $(z,x,x)$ |

Only $(z,z,x-1)$ with $1\le x\le b-3$ admits two starts, states 0 and 1 in the [carry calculation](strip-states.md). There are $2(b-3)$ extra paths including complements, giving $12b-18$ paths altogether. For instance, decimal `12` opposite `220` works with either start. In base four the full seven positions force `13` opposite `022` or its complement.

## 3. Construct an example by index

The [indexing code](../scripts/strip_alternating.py) counts suffixes at four carry states. Choose a path by subtracting whole branches, with even indices for ascending low pairs and the next odd index for their complements. The code groups translated interior rows, so a large base requires no sweep over its digits.

```python
from scripts.strip_alternating import number, select
from scripts.strip_periods import integer

n = number(10, 201)
x, y, h = select(10, 201, n // 3)
source, output = integer(10, x, y, h, 205, cycle=False)
```

The [Lean theorem](../formal/AltWide.lean) establishes the count by a duplicate-free enumeration at every allowed base and period. [Boundary uniqueness](../formal/AltStarts.lean), [kernel replay](../results/strip_alternating_lean.json), and [independent checks](../results/strip_alternating.json) cover different steps. In 34 native census cases the 499,432 paths give 499,408 pairs. The Python check also performs 976 integer additions through period 201.

```sh
xmake -b strip_limits
python3 scripts/strip_alternating.py --search --lean
```
