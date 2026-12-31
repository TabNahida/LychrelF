# Long spatial periods recur on every orbit in bases at least three

**English** · [简体中文](decimal-spatial.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** On every positive reverse-and-add orbit in base $b\ge3$, infinitely many terms have a string of opposite digit sums whose least period is **strictly larger than half the width**. The digits themselves have the same lower bound at each such time. The theorem concerns repetition **within** a number. It does not require, or exclude, a time period for [width increments](decimal-gauge.md).

For a word of length $w$, a period $p>0$ means equality of entries $i$ and $i+p$ whenever both are in the word. It need not divide $w$. Use the full list $Q(x)$ of sums from opposite ends, including both copies of each pair and twice a central digit. For 1598 this gives `9,14,14,9`, of least period 3. The next term 10549 gives `10,4,10,4,10`, of least period 2.

## 1. Two rules that force long periods

Let $y=T(x)$ and $N$ be its width. Call a period short if it is at most half the width.

1. **[Transfer](../formal/SpatialMove.lean).** If $Q(x)$ has period $p$ and $Q(y)$ has period $e$, then $p+e<N$ forces $Q(y)$ to retain period $p$. In the example above $3+2=5$ and period 3 is lost. The strict inequality matters. The base restriction also matters. In binary, decimal 4924 goes to 6869. Periods 5 and 6 sum to less than the new width 13, yet period 5 is lost. [Lean checks both examples](../formal/SpatialExamples.lean).
2. **[Crossing a multiple](../formal/SpatialWall.lean).** If $p<w$ divides the current width and the next term gains one digit, the two sum strings cannot both have period $p$.

Start with a short period $p$. As long as each next term has some short period $e$, the old period is retained. Indeed $p+e\le N$, with equality possible only when $p=e$. The width therefore cannot pass the first multiple of $p$ at or above its starting value. Widths increase without bound. [Restarting at any time](../formal/SpatialRun.lean) proves the claim. A period of the digits would also be a period of the sums, by reflection.

## 2. What the carry can change

Index from zero. Let $q_i$ be an input sum, $c_i$ the low carry entering its column and $l_i$ the output digit counted from the units end. The first carry is zero.

```math
q_i+c_i=l_i+b c_{i+1},\qquad Q(y)_i=l_i+l_{N-1-i}.
```

Compare carries a distance $p$ apart. They see identical sums. Their first encounter with a sum different from $b-1$ makes the outgoing carries equal. Thus $l_{i+p}=l_i$ for positive interior positions with $i+p<w$, except possibly when $c_p=1$ and $q_0=b-1$. Without this exception the output sums agree a distance $p$ apart everywhere except possibly at the two ends. Period $e$ compares positions 0 and $p$ through $e$ and $p+e$. If the latter reaches the last digit, reflection gives the same equality.

In the [exceptional case](../formal/SpatialBreak.lean), $l_p=0$, so $Q(y)_p<b$. The first output sum is $2(b-1)$ on a flat step and $b$ on a gain. Both make equality at the endpoints impossible. To see why the other period cannot rescue the match, put $r=N-1-p-e$. If $r=0$, period $e$ and reflection already give a contradiction. Otherwise $l_{e+p}=l_e$. Indeed if this failed, the first $e$ input sums would all be $b-1$. On a flat step the first $e$ output sums would all be maximal, forcing the entire string to be maximal. On a gain the output high digit at $e$ would be zero, so its sum could not equal the first.

Subtract the two equalities of sums at distance $e$. [The low digit difference is at most one](../formal/SpatialCarry.lean).

```math
Q(y)_0-Q(y)_p=l_{r+p}-l_r\le1 .
```

This excludes the flat case for $b\ge3$. With a gain, equality would require $Q(y)_p=Q(y)_r=b-1$ and $l_r\le b-2$. Unequal low digits imply an initial run of $r$ sums equal to $b-1$. Its shifted high digit at $r$ is zero, a contradiction.

For the second rule, a complete first block must send out carry 1 on a gain. Otherwise each identical block starts and ends with zero carry. Write $a=q_0=q_{p-1}=q_p$. If $a=b-1$, the output sum at $p$ is below $b$ while the first is $b$. If $a\ge b$, the output sum at $p$ is twice the positive first sum. These exhaust the possibilities on a gain.

## 3. Quantitative decimal consequences

A short period $p$ forces a term with no short period within the next $4p+1$ additions. More generally, from width $w$ such a term occurs within $2w+1$ additions, including the current term. For an initial outer sum $a$, give credits 4, 3, 2, 1, 0 on the ranges 1, 2, 3–5, 6–10, 11–18. Call this number $C(a)$. [Checking the 36 one-step possibilities](../formal/SpatialClock.lean) and summing gives the following bound, with $g$ gains in $t$ additions and final sum $a'$.

```math
t+C(a')\le4g+C(a).
```

Now try to [copy a whole orbit](decimal-echo.md). Require all $w$ sums of the shorter term to match the first $w$ sums of the longer one at every observation, updating $w$ each time. Let $d>0$ be the initial difference in widths.

- Matching just two successive outer sums synchronizes growth. The width difference stays fixed. Reflection gives period $d$ on the longer sum string, even for overlapping copies. The [shorter width cannot pass its next multiple](../formal/SpatialCompare.lean) of $d$, counting its present width if already divisible.
- **[A mismatch](../formal/SpatialGap.lean) by step $4d$.** At most $d-1$ gains are possible. Equality in the time bound would require initial credit 4 and starting width $1$ modulo $d$. Then one of the two strings has width $2kd+1$ for some integer $k$, putting its central sum in phase zero. That sum is even, ruling out the required first sum 1. For 1 and 11 the first mismatch is at step 4.
- **[Exact spacing for disjoint starts](../formal/SpatialWhole.lean).** If $d\ge w$ initially, copying through time $t$ is possible exactly when $d$ is at least the reference width at time $t$. The zero middle attains that bound. For overlap, 9009 and 9009009 agree through three additions. Their widths then reach 6 and 9, and addition four breaks the match.

In particular, [testing through this finite bound](../formal/DecimalSpatial.lean) decides whether full sum agreement lasts forever. Equal-width inputs agreeing on the initial sums merge after one step.

## 4. Check on 196

All [10,001 terms from time 0 to 10,000](../results/decimal_spatial.json) have no short period. The largest overlap of a proper prefix and suffix is seven, first reached at time 3,470 with width 1,459 and period 1,452. This finite computation uses a [C++ prefix function](../scripts/decimal_spatial.cpp) and an [independent Python shift test](../scripts/decimal_spatial.py). The [general theorems](../results/decimal_spatial_lean.json) were replayed in two kernels. Long periods alone cannot rule out palindromes. For example, 10001 is a palindrome with sum string `2,0,0,0,2` of least period 4.

```sh
xmake -b decimal_spatial
python3 scripts/decimal_spatial.py
python3 scripts/decimal_spatial.py --lean
```
