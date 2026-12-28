# Nine decimal returns at a fixed depth

**English** · [简体中文](decimal-fixed.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Compare the same 71 pairs of digits every twelve decimal additions for nine rounds. If we want the digits themselves back each time, the shortest starting integer has **161 digits**. If we compare only the sums of opposite digits, **160 digits** suffice. One pair explains the difference.

## 1. The 71st pair

Take this 160-digit number. Use ordinary reverse-and-add, continuing even through a palindrome. Look at the 71st digit from either end at times $0,12,24,\ldots,108$.

```text
1055418022818707412030224351348491540568482540568482540568482540568482699749499204201001545185855055185855055185855055185855056084853152522021205797819219715550
```

The pair is $(6,4)$ at the first two checks, then $(5,5)$ at all the remaining checks. Both sums are ten. The other 70 pairs return digit for digit. There is exactly **one** profile of opposite sums at this width and depth. Redistributing the digits in the input, subject to unchanged sums, cannot change the terms at steps 12 and 24. For literal returns at the next width there are **4,732,740,393** starting integers.

## 2. Shortest middles and shortest integers

Choose a fixed depth $d\ge71$ and write the initial width as $2d+m$. Compare the first and last $d$ digits with their initial values after every twelve additions. Each comparison is one round. In the weaker test compare the ordered $d$ sums instead. Each round adds three digits. The [variable-depth question](decimal-tracking.md) minimizes the **largest** gap, while $m$ here is the **initial** gap.

Both tests have the same minimum $m$ when depth can be chosen. The middle columns give the least gaps for literal returns at each depth $d=71+3k,72+3k,73+3k$ with $k\ge0$ for the nine-pair type. The final two columns minimize **total width** over all types and depths. The [neutral type](decimal-neutral.md) cannot improve any minimum.

| Rounds | Least $m$ | $71+3k$ | $72+3k$ | $73+3k$ | Width for sums | Width for digits |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 1 | 1 | 0 | 143 | 143 |
| 2 | 1 | 3 | 1 | 3 | 145 | 145 |
| 3 | 5 | 5 | 7 | 6 | 147 | 147 |
| 4 | 9 | 9 | 9 | 9 | 151 | 151 |
| 5 | 9 | 11 | 9 | 11 | 153 | 153 |
| 6 | 11 | 11 | 13 | 13 | 153 | 153 |
| 7 | 12 | 12 | 15 | 14 | 154 | 154 |
| 8 | 16 | 17 | 16 | 17 | 159 | 159 |
| 9 | 18 | 19 | 18 | $\ge20$ | 160 | 161 |

For sums only, the first eight rows have the same depth-specific gaps. In the ninth row 18 also works at $71+3k$. The inequality in the last depth class records the search limit. Every deeper match gives a match at 71 pairs with the same total width. At $d=72$ there are 267 profiles of minimum gap 18, accounting for **481,275,190** literal starts of length 162.

## 3. From arbitrary depths to a finite search

The [exterior graph](decimal-tracking.md) distinguishes the type and phase from the first 53 sums. In the nine-pair case only the final seven pairs can depart from the repeating exterior. Advancing the depth by three and rotating the time phase by minus four preserves the last seven positions and the arithmetic of the middle. Hence depths 71, 72 and 73 suffice.

There are 2,856 paths with phases. Grouping by depth, phase and final seven sums gives 1,174 groups. At the inner boundary keep the twelve offsets for the next middle. Require that one additional pair can evolve without a return condition, allowing an empty center and a single digit too. This [30-state test](decimal-exterior.md) leaves 1,134 rows. For two successive rounds allow both rows to vary within the group. There are 1,458 admissible ordered pairs of rows.

For an $s$-digit middle $X$, let $X^*$ mean fixed-width reversal. The cut determines offsets $A,B$ and a growth bit $e$. A step passes exactly when

```math
Y=X+X^*+A10^s+B,\qquad 0\le Y<10^{s+e} .
```

At the first difference between two rows, $B$ agrees and the values of $A$ differ by $10^e$. Thus at most one row can pass for a given middle. Opposite sums determine the entire first image. For literal equality the input ends are forced by the output at step twelve, so subsequent split changes have to be checked explicitly. Each middle pair of sum $q$ contributes $\min(q+1,19-q)$ choices.

For $m\ge2k+2$ first keep the outer $k$ sums of the middle, requiring one more freely evolving pair throughout the first two rounds. The [column solver](../scripts/decimal_filter.cpp) peels one pair at a time. [Python](../scripts/decimal_fixed.py) independently treats the high and low blocks as whole integers and carries an allowed set of next sums backwards. At $k=3,4,5$ the lists agree on 12,917, 77,172 and 569,861 prefixes, including the first row identifier.

## 4. Checks and files

```sh
xmake -b decimal_filter
xmake -b decimal_fixed
xmake -b cuda_fixed
python3 -I -B scripts/decimal_fixed.py --cuda --keep build/fixed
python3 -I -B scripts/decimal_fixed.py --read build/fixed --lean
python3 -B -m unittest tests.test_decimal_fixed
```

[CUDA](../scripts/cuda_fixed.cu) uses packed decimal digits for seven rounds. The host checks all reported survivors by single-digit addition and continues through round twelve. To use the [CPU solver](../scripts/decimal_fixed.cpp) alone omit the CUDA build and `--cuda`. The two solvers give identical tables through middle width 16. The largest searches are expensive on a CPU.

The [report](../results/decimal_fixed.json) includes each reporting threshold, the survival counts at every length and the smallest integer in each shortest-width class. The [11,692 saved profiles](../results/decimal_fixed.txt) list middle width, row, middle code and duration. The least significant base-19 digit of the code is the outermost middle sum. After reading all pairs, any remaining digit is the center at odd width. Python replays these profiles with ordinary integers and checks that no omitted duration can affect a minimum.

[Lean](../formal/DecimalFixed.lean) certifies the literal examples at every global minimum, including all splits and the three phase rotations that extend them by any multiple of three pairs. [Two checkers](../results/decimal_fixed_lean.json) replay 4,045 declarations. Search completeness, the counts and the exclusions for sums use the independent numerical checks. Nine returns cover 108 additions. Infinite return at this spacing remains open.
