# The last active step of a decimal carry record

**English** · [简体中文](decimal-forcing.zh-CN.md) · [Topic index](topics.md)

For the two periodic readings that [coincide on the circle](decimal-collision.md), the local digit equations give sharp finite thresholds. The low carry is observed at the neutral cut. The high bit is observed one position deeper, only on flat steps. Each block uses the [same growth word](decimal-coding.md).

## 1. An implication for integers

Use the following low words C and D, respectively. Within each line read the bits from left to right.

```text
10010110110011010110010101101001001010011101000010110
10010101001011011001100101011010101010101010100010011
```

For an integer with a neutral cut at depth $j$, let $q_t$ denote the sum of the two digits at depth $j$ at time $t$, the first pair just inside the cut. The two ends may overlap. [Missing positions read as zeros](decimal-padding.md) even if the test goes past the final digit. Measure the first $n$ additions, starting at time zero.

| Record | $k$ | Last possible active length | First length forcing nine |
|---|---:|---:|---:|
| C repeated | 13 | 199 | **200** |
| D repeated | 7 | 53 | **54** |
| High word repeated, $q_0=7$ | 13 | 198 | **199** |
| High word repeated, $q_0=8$ | 7 | 51 | **52** |

The high word is 3713813237 in 32 bits, most significant first. Truncate the last block as needed. Each row says that if the observations continue for the indicated length $n$ then $q_n=9$. Indeed, nine persists while the cut is neutral, and a path avoiding nine through time $n$ has been excluded. The result is conditional on the observations. Attainment of the shorter length is proved for the local equations with a free inner boundary. Those paths need not be realized by an integer.

One application needs no observation of the first sum. Suppose the first 120 high bits agree with the indicated repetition. Among the 18 possible active initial sums, all except seven and eight have failed after 113 additions using just one column. The two high tests then force nine with 13 columns. Conversely the 198-step example does match the first **119** such bits. For an infinite active strip the corresponding half-open interval on the circle is therefore missing. With $u=3713813237/(2^{32}-1)$ the interval is

```math
\left[\frac{\lfloor 2^{120}u\rfloor}{2^{120}},
      \frac{\lfloor 2^{120}u\rfloor+1}{2^{120}}\right).
```

There are no dyadic endpoint ambiguities for an infinite active strip. Complementation gives the reflected exclusion. If the low reading from a permanent neutral cut codes to any of the [four exceptional points](decimal-collision.md), the first sum cannot remain active forever. For each deeper column, start at a block boundary after its predecessor has settled. All four points reach one of the two fixed points within one block. The same argument forces every fixed inner sum eventually to equal nine.

## 2. How the finite bounds are certified

For a low test allow every initial sum except nine. For a high test the first sum and the bits determine the entire first column. At each subsequent column join all legal [digit cells](decimal-entropy.md) to the existing paths. Remove edges that cannot extend to both ends of the time interval. Keep the time endpoints independent.

For seven columns retain every layer. For thirteen columns, after each of the first twelve lifts keep these inclusive time intervals. The first six each retain the entire range. These are consecutive subintervals and discarding a part of the path can only enlarge the set of possible extensions. Thus the empty thirteenth lift proves the full exclusion.

```text
[0,n] × 6    [0,199]    [1,196]    [1,186]    [1,178]    [3,173]    [3,170]
```

[The C++ search](../scripts/decimal_forcing.cpp) uses [forward and backward masks](../scripts/decimal_layers.hpp). The [Python check](../scripts/decimal_forcing.py) begins from the other end, uses explicit base-19 keys, and verifies the [window list](../results/decimal_forcing.txt). Each lower example in the [data](../results/decimal_forcing.json) gives the initial vector and all high carries at the last column. Ordinary carry propagation reconstructs the strip uniquely. [Lean](../formal/CodeSharp.lean) checks these witnesses.

The [two-letter extension](decimal-switch.md) keeps one bit per block free. Fourteen columns still force nine by the 264th addition.
