# The first ten million additions from 196 and 701 forced steps

**English** · [简体中文](decimal-orbit.zh-CN.md) · [Topic index](topics.md)

Let $x_0=196$ and let $x_{i+1}$ be the sum of $x_i$ and its decimal reversal. Count matching pairs from the ends inwards until the first mismatch. Thus 196 has zero matches. A palindrome has no first mismatch.

**Finite result.** None of the terms through step **10,000,701** is a palindrome. The first ten million additions were computed in full. The following 701 steps hold even if the interior of the last term is replaced by an arbitrary digit string. This leaves the decimal Lychrel question open.

| Additions | Digits at the end | Most matching pairs so far | First time | Further steps from 512 sums |
|---:|---:|---:|---:|---:|
| 1,000,000 | 414,302 | 30 | 429,911 | 699 |
| 10,000,000 | 4,139,969 | 40 | 5,277,641 | 701 |

Only one term in the longer run attained 40. The [report](../results/decimal_orbit.json) includes the full histogram, each new maximum and the endpoint data. Times include step zero. A close match at the ends gives no monotonicity statement about later terms.

## A check that needs only 512 sums

The field `sums` lists 512 opposite digit sums, outside first. Each character is a single value in base 19, with `A` through `I` for 10 through 18. Every decimal word with these sums and at least 1,024 digits has the same guarantee for the next steps. The two digits of a pair can be redistributed as long as the sum stays fixed and the leading digit stays positive.

Suppose $q_0,\ldots,q_{m-1}$ are known. Compute the low digits by carrying from $q_0$ with initial carry zero. On the high side let $j$ be the last index with $q_j\ne9$. The carry out of this position is $[q_j>9]$, regardless of the unknown part. Use it to compute the high digits for positions $j-1$ down to zero. Prepend a 1 if there is a final carry $e=1$. This gives $j+e$ certain pairs. Stop if there is no such $j$ or if the known pairs show no mismatch.

Add each retained pair to form the next list of sums. After 701 transitions from the ten-millionth term six pairs remain. At every transition at most 12 equal pairs precede a forced mismatch. The following transition is inconclusive with this rule. The unit test replays the short argument from the stored sums without rebuilding the full orbit.

## A bound at all future times

Let $H(n,t)$ count palindromes at steps 1 through $t$. Apply the [universal bound](decimal-window.md) to the term after $N=10000701$ steps. For $t\ge N$ the first $N$ steps contribute nothing and the rest contribute at most $(t-N+103)/11$. Including earlier times gives

```math
11H(196,t)\le\max(0,t-10000598).
```

Using 13,833 pairs instead gives [19,558 further steps](decimal-guard.md) and improves the constant to $10019455$.

## Reproduction

The [CPU program](../scripts/decimal_orbit.cpp) uses [blocks of 32 digits](../scripts/decimal_add.hpp) with AVX2 where available, with a scalar fallback. The [CUDA program](../scripts/cuda_orbit.cu) originally looked backwards past sums of nine at each position. This remains available with `--scalar`. The default now uses [four-byte carry arithmetic](decimal-bytes.md). The launch order is sequential across additions. Each GPU launch processes many digits of one addition in parallel.

The two programs produced byte-identical transcripts at both horizons. Each transcript contains the growth bits, palindrome times, the histogram and time series of first mismatches, and the final integer. The hashes identify these data. The [Python checker](../scripts/decimal_orbit.py) also compares against ordinary integer addition in 44 smaller cases including the first 10,000 steps of 196.

```sh
xmake -b decimal_orbit
python3 -m unittest tests.test_decimal_orbit
python3 scripts/decimal_orbit.py --long
```

For both engines, use the following long run in place of the last command. The optional `--keep` directory should be new. It preserves the transcripts for further checks.

```sh
xmake -b cuda_orbit
python3 scripts/decimal_orbit.py --long --cuda --keep build/orbit-check
```
