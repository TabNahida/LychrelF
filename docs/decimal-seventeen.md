# Seventeen readings recover a decimal digit sum

**English** · [简体中文](decimal-seventeen.zh-CN.md) · [Topic index](topics.md)

**Seventeen is sharp, even for two cuts in the same integer.** Each reading consists of one bit for width growth and one for a carry. The initial sum is recoverable if the cut stays neutral and the sum is still different from nine on the last input row. This works for every pattern of width growth.

## 1. What the observer sees

For a positive integer $x$, let $x_t=T^t(x)$ under decimal reverse-and-add, continued through palindromes. Write $w$ for the initial width and $q_j(t)$ for the sum of the two digits at depth $j$ of $x_t$, counting from zero at each end. Use the cut just before this pair. The ends may overlap, and [missing digits read as zero](decimal-padding.md), even at $j=w$.

Use the [signed gate](decimal-lock.md). When the width stays fixed put $d=1$, otherwise $d=10$. Neutrality means that the high offset is $dc-1$ for the recorded low carry $c$. Compare two such cuts, allowing different initial integers, widths and depths.

> If both cuts are neutral with identical $(d,c)$ at times $0,\ldots,16$, and both sums at time $16$ differ from nine, then the two sums at time $0$ are equal.

The [last-row proviso](../formal/ReadAfter.lean) suffices. A sum of nine persists under a neutral gate. With no such proviso, a column of nines can transmit another column's readings unchanged. Several digit pairs can have the recovered sum.

## 2. A sixteen-step ambiguity

Take this 214-digit integer and use depths 44 and 88. The growth row uses 1 for a gain. The last column of sums comes after the sixteenth addition.

```text
1312599999917499937999999995299091430999999959999699099537040690729915999999091999999999606969227138994999992700840000009080000000003930307728610050000000000004700908569000000040000300900462959300097600093987200000
```

```text
t         0  1  2  3  4  5  6  7  8  9 10 11 12 13 14 15 16
growth    0  0  0  0  1  0  1  1  1  0  0  0  1  0  1  0
carry     1  0  1  0  1  0  0  1  0  1  1  0  1  0  1  0
q44       5 12  5 12  5 15 11  1 11  1  4 10  0 10  1 11  2
q88       6 13  6 13  6 16 12  2 12  2  5 12  4 14  8 18 17
```

[Lean checks the integer directly](../formal/ReadWitness.lean). The initial sums are 5 and 6. Even the two final sums, 2 and 17, avoid nine.

## 3. Where the extra information enters

Write $q$ for the sum at the cut. When $q\ne9$, the [first-column equations](../formal/ReadLocal.lean) force $c=1$ for $q<9$ and $c=0$ for $q>9$. Let $\delta$ be the carry into the high digit from the next column on a step without growth. The next sum and the signed gate for that next column are

```math
\begin{array}{c|c|c}
d & q' & (a',c')\\ \hline
1 & (2q+1+\delta)\bmod 21 & (-\delta,\lfloor q/10\rfloor)\\
10 & (q+10)\bmod 20 & (q\bmod 10,\lfloor q/10\rfloor)
\end{array}
```

Order two different sums from small to large. Equal readings place them on the same side of nine, so both formulas preserve the strict order even if the two carries $\delta$ differ. For each copy keep the set of possible second-column sums. Start with all 19 and update by the [digit equations](decimal-panel.md). In parallel, keep the outermost sum of an integer with the proposed growth string, requiring a positive leading output digit. No agreement between the two inner columns or between the inner columns and the outermost one is assumed.

After 17 readings this relaxation leaves [26 distinct records](../results/decimal_seventeen.json), or 13 up to complementing all carry bits. Every remaining growth string contains `1010111` or `110001011`. Both substrings are impossible when the **two outermost columns** must be consistent, even with a freely chosen incoming high carry at every step. This eliminates every ambiguity.

The [Lean proof](../formal/ReadFinal.lean) uses [19-bit sets](../formal/ReadMasks.lean), proves the two [forbidden patterns](../formal/ReadBans.lean) and covers every pair of actual readings. An [independent reconstruction](../scripts/decimal_seventeen.py) uses sets of integers. The [replay report](../results/decimal_seventeen_lean.json) includes rejection of a deliberately altered proof.
