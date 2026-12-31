# Every finite growth record has a palindrome-free realization

**English** · [简体中文](decimal-echo.zh-CN.md) · [Topic index](topics.md)

Take a positive decimal integer and fix any finite number of additions. We can make two longer starts **of the same width**. At every observed time the two new integers have the same width, and **both ends of each contain the entire reference number** at that time. The first reproduces exactly the reference palindrome visits. The second avoids all visits, including time zero.

For example, compare the first four additions from these two starts. Both follow `0001`, where 1 means a new digit. With 1 as the reference the first start is palindromic at times 0, 1, 2 and 3. The second is never palindromic in the window.

```text
1000000000000001
1000099999800001
```

This gives a limitation on using [growth records](decimal-gauge.md). No realizable finite list of width increments alone can **force** even one palindrome in that interval, when the starting width is free. Some records can [exclude](decimal-exclusion.md) a palindrome at a specified time. The two directions are different.

## 1. Construction at every sufficiently large width

Write $x$ for the reference, $w$ for its width and $t$ for the horizon. Use

```math
k=\lfloor(3t+10)/5\rfloor,\qquad
m\ge\lfloor(3t+10)/4\rfloor+1.
```

Concatenate the following digit blocks. A superscript on a digit counts copies.

```math
u=x\,0^{2k+m}\,x,\qquad
v=x\,0^k\,9^{m-1}\,8\,0^k\,x .
```

The starting width is $2(w+k)+m$. Any increase in $m$ is allowed. The padding comes from the [copy budget](copy-budget.md). The length of the middle is **sufficient**, with no optimality claim. For the reference 10000 and 52 additions, width 118 suffices. The first copy has eleven positive visits and the second has none. See the [exact inputs](../results/decimal_echo.json).

## 2. Why the two records differ

The zero middle gives a product $u=x(10^{w+2k+m}+1)$. Until the reference outgrows the spacing, reversal and addition act on the two copies separately. The gap is initially at least $t$ and loses at most one zero per addition. Thus each new integer is two copies of the current reference separated by zeros. Its symmetry is exactly that of the reference. [Lean proves this directly on the digits](../formal/EchoZeros.lean).

In the second input the first and last digits of the middle differ. Its two edge positions both have opposite sum 17. Every interior position has sum 18. Count the whole middle, including both sides of the center. This gives a [band](../formal/MarkerBand.lean) with initial deficit at most one on each edge.

Let $g_i$ be the number of gains by time $i$. The [band bound](../formal/MarkerBudget.lean) excludes a palindrome at addition $i+1$ when

```math
10+2i+2g_i<4m .
```

Indeed, the surviving interior contains a pair summing to 18. A palindromic output needs all input sums at most 9 without growth, or all in the set $\{0,11\}$ with growth. By the [general rate bound](../formal/MaximumTime.lean), $2g_i\le i+3$. Hence the left side is at most $3t+10$ for $i<t$. Finally the [copy estimate](../formal/EchoBand.lean) gives equal growth at every step and preserves the complete ends.

## 3. Finite and infinite statements

The [construction](../formal/DecimalEcho.lean) works separately for every finite horizon. The starting width grows with it. In fact [the fixed-width-difference obstruction](decimal-spatial.md) rules out copying **all** the reference sums forever from a longer start. A bounded-width construction using only selected observations would require a different argument. Neither the existence of a decimal Lychrel number nor the case of 196 follows.

The [integer verifier](../scripts/decimal_echo.py) reproduces the examples. The second command also checks the [exported statements](../results/decimal_echo_lean.json) with both kernels.

```sh
python3 scripts/decimal_echo.py
python3 scripts/decimal_echo.py --lean
```
