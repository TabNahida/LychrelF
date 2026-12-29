# Which middle lengths allow two full 53-step returns?

**English** · [简体中文](decimal-widths.zh-CN.md) · [Topic index](topics.md)

**A single extra digit can destroy all double returns.** At depth 50,036 a middle of length 22 works, length 23 never works, and every length from 24 works. At depth 55,143 the missing length is 26. These are exact statements for the two reference profiles below.

## 1. Complete classification

Take the first and last $d$ digits of the reference itself, at phase zero in the [phase table](decimal-laps.md). Insert an arbitrary $m$-digit word, with $m\ge0$ and no restriction on leading zeros inside this word. Iterate decimal reverse-and-add $T$ from the resulting integer. A double return must match the original ends at both steps 53 and 106.

| Reference | At least one return | Two consecutive returns |
|---|---|---|
| [50,036](../results/decimal_50036.txt) | $m=6$ or $m\ge9$ | $m=22$ or $m\ge24$ |
| [55,143](../results/decimal_55143.txt) | $m\ge9$ | $m=24,25$ or $m\ge27$ |

Each entry is necessary and sufficient for the existence of a middle. The table is unchanged if we ask only for equal sums of opposite digits. Three consecutive full returns are impossible at any length. The result for [shorter prescribed ends](decimal-centers.md) concerns other profiles.

| Depth | Shortest middle for two returns | Starting length | Proof |
|---:|---|---:|---|
| 50,036 | `5290999928990062430200` | [100,094](../results/decimal_50036_twice.txt) | [Lean](../formal/DecimalFull50036.lean) |
| 55,143 | `941440999496060541000007` | [110,310](../results/decimal_55143_twice.txt) | [Lean](../formal/DecimalFull55143.lean) |

## 2. Finite counts at the first attainable widths

Two middles have the same profile if they have the same opposite sums and, at odd width, the same centre digit. All their images from step one on coincide. A pair sum $q$ has $10-|q-9|$ ordered splittings, so multiplying these factors gives the number of actual integers per profile. The table fixes all exterior digits.

| Depth | Rounds | Middle length | Profiles | Integers |
|---:|---:|---:|---:|---:|
| 50,036 | 1 | 6 | 2 | 246 |
| 50,036 | 2 | 22 | 36 | 2,307,362,040 |
| 50,036 | 2 | 23 | 0 | 0 |
| 50,036 | 2 | 24 | 24 | 1,296,651,744 |
| 55,143 | 2 | 24 | 96 | 7,756,894,500 |
| 55,143 | 2 | 25 | 18 | 610,452,000 |
| 55,143 | 2 | 26 | 0 | 0 |

The [C++ census](../scripts/decimal_laps.cpp) starts with the layered graph at depth $d$. It grows up to ten or eleven extra pairs inwards, keeping the possible initial sums. If a suffix of time layers is dropped, this only enlarges the candidate set. Enumerate every remaining central profile, including a free singleton when the length is odd.

For a fixed centre, add it to its reversal at its current width with the prescribed low carry. Its final carry $c$ selects the edge with high offset $a$ for which $0\le a+c<D$. At equal width $D=1$ this forces zero. On a gain $D=10$ prepend that digit. The transition is unique because distinct offsets for a given source differ by the radix. The full graph is used again for surviving middles. Every reported profile is then checked by independent full-width addition, including **both** digit strings at each checkpoint.

For instance, at length 23 the first ten pairs leave 657,074 possible initial vectors. The remaining three digits have 190 profiles. All 124,844,060 combinations fail. The [raw table](../results/decimal_laps.txt) records one-round counts through length 8 and two-round counts through lengths 24 and 26. Negative short-width results require the complete enumeration. The [Python reader](../scripts/decimal_laps.py) separately verifies the counts of listed witnesses and replays the phase exclusions.

## 3. Why there are no more gaps

For each row use the middle $L V R$ with **any** finite decimal string $V$, including the empty string. Both checkpoints match digit for digit. All 106 positive steps avoid palindromes.

| Depth | $L$ | $R$ |
|---:|---|---|
| 50,036 | `6509995993911892693873` | `2499353350910110480000` |
| 55,143 | `999099999134192336781` | `069945030000409600222` |

The verifier follows the first and last $d-100$ digits of the empty-centre example. In the adjoining strip it keeps possible vectors of sums. At its inner boundary it tries both incoming carries, verifying the same carry into the exterior in every case. The next strip uses the resulting sums. Whenever more than 256 vectors remain, forget innermost pairs until the count drops. This can introduce extra possibilities, so a conclusion valid for the entire set covers every actual centre. At both checkpoints the prescribed digits are checked before forgetting. A mismatch in the common exterior excludes palindromes.

This covers every $m\ge44$ or $m\ge42$, respectively, with at least $10^{m-44}$ or $10^{m-42}$ choices. For all shorter positive cases the [word list](../results/decimal_laps_words.txt) gives direct witnesses. The [summary](../results/decimal_laps.json) separates the enumeration from the uniform checks.

## 4. Reproduction

The [50,036](../results/decimal_50036_twice_lean.json) and [55,143](../results/decimal_55143_twice_lean.json) proof reports concern the two displayed integers and both of their returns. The universal exclusions and counts are computer-assisted arguments outside those Lean statements.

```bash
xmake -b decimal_laps
python3 -I -B scripts/decimal_laps.py --native --all-phases
python3 -I -B scripts/decimal_full_returns.py --lean
```
