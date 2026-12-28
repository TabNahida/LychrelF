# Four digit sums identify seven decimal growth patterns

**English** · [简体中文](decimal-identify.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Two integers begin with `707` and end in `806`. Each recovers at least 2,655 digits at each end after 53 additions. One gains 21 digits along the way, the other 23. The fourth opposite pair has sum 6 in one and 12 in the other. This extra observation always suffices under the following hypothesis.

## 1. What can be recovered?

Continue ordinary decimal reverse-and-add $T$ through palindromes. For a positive integer $x$, read the digits from each end, starting at index zero. Write $q_j$ for the sum of the two digits at index $j$. A shared digit counts twice. Assume $x$ has at least 2,655 digits and that $1\le p\le53$ satisfies

```math
q_j(x)=q_j(T^p(x))\qquad (0\le j<2655).
```

Write 1 for a gain of one digit and 0 for no gain. The $p$ bits must follow one of the seven rows below, read cyclically from some position. The second column gives the allowed spacings within the stated range. For example, the 21-bit word in the last row is read twice. A phase is a row together with its position, numbered from left to right.

| Phase labels | Spacing | Repeated word |
|---|---|---|
| 0–1 | Multiples of 8 | `01` |
| 2–5 | Multiples of 12 | `0001` |
| 6–16 | Multiples of 11 | `00001110001` |
| 17–69 | 53 (A) | `00001010100101010010100010001010100100111000011100011` |
| 70–122 | 53 (B) | `00010101001010101010101010101001001010101001010100101` |
| 123–156 | 34 | `0001010101001001010101001010100101` |
| 157–177 | 42 | `001001010101001010101` |

At any time $0\le t\le p$, including either endpoint, the four sums $(q_0,q_1,q_2,q_3)$ determine the phase. Look up the four sums in `entries` in the [report](../results/decimal_identify.json). The first field gives the label. The 713 entries cover every possibility, though some may be unattainable. A lookup alone cannot establish that a return occurs or how many repetitions it takes.

Two such intervals sharing even one time must agree on the phase there. A chain cannot switch rows. In particular, if an interval of 53 steps meets another qualifying interval, the latter also lasts 53 steps and has the same total gain. This constraint on finite intervals leaves the infinite decimal problem open.

## 2. If fewer pairs are visible

Suppose each observation reads the first few sums. Count consecutive observations entirely within the interval, including endpoints. The following numbers are the **least uniform counts** sufficient to identify the phase at the first observation. The middle column assumes only the stated upper bound on the spacing. The last assumes it is exactly 53.

| Sums at each time | Up to 53 steps | Exactly 53 steps |
|---:|---:|---:|
| 1 | 36 | 18 |
| 2 | 20 | 9 |
| 3 | 4 | 4 |
| 4 | 1 | 1 |

Use the first two [5,378-digit starts](../results/decimal_identify_seeds.txt), called A and B. They recover 2,677 and 2,679 actual digits at each end respectively. The first three observations agree on all three sums.

```math
(6,10,7),\quad (13,0,15),\quad (4,4,6).
```

One step after A and B gives the two numbers at the top of the page, at phases 25 and 110. Here are the longer ambiguities. The notation B + 35 means advancing B by 35 additions before starting the comparison. The other sources are the [34-step start](../results/decimal_21144.txt) and the [42-step start](../results/decimal_exterior_seeds.txt). Each shifted start still meets the full depth requirement at its own spacing.

| Sums | Starts | Phases | Identical observations |
|---:|---|---|---:|
| 1 | B + 35, 34 + 20 | 91, 125 | 35 |
| 2 | B + 35, 42 + 10 | 91, 170 | 19 |
| 1 | A + 49, B + 49 | 20, 105 | 17 |
| 2 | A, B | 24, 109 | 8 |

## 3. Why 2,655 is sharp

The [bounds through 52 steps](decimal-exterior.md) leave only the three short patterns and spacings 34 and 42 to consider before step 53. The same argument with separated copies covers overlapping ends. For the last three spacings below, remove all cyclic rotations of the listed growth words for that spacing. Count the remaining closed walks of the digit sums with the same column equations and one-row test as in the earlier search.

| Steps | Outer cycles before removal | Removed | Retained paths over all layers | Last nonempty layer |
|---:|---:|---:|---:|---:|
| 34 | 149,931 | 1 | 1,335,526 | 169 |
| 42 | 4,591,829 | 1 | 20,930,911 | 427 |
| 53 | 538,112,178 | 2 | 5,449,427,980 | 2,653 |

The [two CUDA directions](../scripts/cuda_exterior.cu) agree on [every layer count](../results/decimal_identify.txt). A match of $d$ sums has a closed next row after each of its first $d-1$ rows. Thus all these rows pass the weaker test of having an open walk next. Even allowing one more row, the depth outside the seven patterns is at most 2,654.

The third start in the file attains 2,654 after 53 steps. Its next digit pair changes from (9, 9) to (1, 0). Its growth word, shown below, gains 23 digits and is outside the list even after rotation.

```text
10000111000011100011000100010101010101010101010010011
```

## 4. Building the lookup table

For the three short patterns, extend the [three-sum graph](decimal-phase.md) by a fourth sum. A vertex consists of the phase and the sums. Allow either unknown carry into the high block. Simultaneously remove all vertices missing an incoming or outgoing edge and repeat. Every closed walk survives. From 3,287 vertices, 21 rounds leave 372.

For each remaining word, fix its printed orientation. There is exactly one cyclic sequence of first sums in that orientation. Every further closed row specifies another sum at every time. Retain paths through 8 rows for A and B, 9 for 34 steps and 25 for 42 steps, requiring one more open row each time. Project each surviving path onto the first four sums at every position. For 42 steps merge labels separated by 21 only after the full walk. This adds 141, 145, 34 and 21 entries respectively. [Python](../scripts/decimal_identify.py) walks forward in time and [C++](../scripts/decimal_identify.cpp) backward. They agree on all layer sizes and every projected tuple.

For a chosen number of sums, list all pairs of distinct phase labels admitting a common observation. To require one more observation, keep a pair only if its two successors still form a listed pair. With three sums, the successive list sizes are 10, 3, 1 and 0. This gives upper bounds even though projections may have discarded dependencies. The examples in Section 2 prove sharpness.

## 5. Reproduction

[Lean](../formal/DecimalIdentify.lean) proves the exact 53-step endpoint, the stated literal agreement and absence of palindromes at all 54 times for each of the three starts. [Two kernels](../results/decimal_identify_lean.json) replay the exports. The classification, the first differing sum, the time shifts and the observation counts use separate finite calculations.

```sh
python3 -I -B scripts/decimal_identify.py
python3 -I -B scripts/decimal_identify.py --lean
python3 -B -m unittest tests.test_decimal_identify
xmake -b decimal_identify
python3 -I -B scripts/decimal_identify.py --native
xmake -b cuda_exterior
python3 -I -B scripts/decimal_identify.py --search --cache build/decimal-identify
```
