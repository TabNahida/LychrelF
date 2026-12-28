# Sharp eleven-step bounds from 54 decimal pairs

**English** · [简体中文](decimal-watch.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Can the first and last 54 digits of a decimal integer keep returning every eleven additions? Each starting length allows only finitely many consecutive returns. Dropping from 55 pairs to 54 makes a surprisingly large difference. At 139 digits the maximum for 54 pairs is **14 rounds**. For 55 pairs at most six rounds are possible.

## 1. The best constant for each depth

Let $T$ be decimal reverse-and-add, continuing through palindromes. Start with a positive integer $x$ of $n$ digits. Fix a depth $54\le d\le n$ and write $r=n-2d$. At each of the times $11,22,\ldots,11R$ compare the first and last $d$ digits with those of $x$. One can also ask only that the sums of opposite digits agree, pair by pair. Overlap is allowed, with $r<0$.

Under either test the following bound holds for $R\ge1$. For every fixed $d$ the coefficient 4 cannot increase, and with that coefficient the constant $B_d$ cannot decrease.

```math
4R\le r+B_d,\qquad
B_d=\begin{cases}
25 & d=54,\\
3 & 55\le d\le57,\\
2 & d\ge58.
\end{cases}
```

For 54 pairs, equality is possible **only at 139 digits**. At that length the number of starting integers meeting the bound with exactly matching digits is **44,356,146,312,344**. All avoid palindromes through step 154, including the input. Here is the smallest.

```text
1377558031326457282312912171994029488049582010748018150600050808608627999199997930497508198570091860497948313901613292131728536242297557731
```

The inequality applies again from every later point on an orbit. It rules out eventual uninterrupted returns at this spacing for any fixed $d\ge54$. It says nothing about isolated later returns or permanent palindrome avoidance. The case $d=53$ is left open here.

## 2. All equality cases

Each line below gives the initial width $n$ and the number of integers when the actual digits return. A profile fixes the ordered opposite sums and the center digit if any. The third column from the right counts profiles for the weaker sum test.

| $d$ | $R$ | $n$ | $r$ | Sum profiles | Profiles admitting digit matches | Integers with digit matches |
|---:|---:|---:|---:|---:|---:|---:|
| 54 | 14 | 139 | 31 | 879 | 617 | 44,356,146,312,344 |
| 55 | 1 | 111 | 1 | 4 | 4 | 4 |
| 55 | 2 | 115 | 5 | 16 | 16 | 524 |
| 55 | 3 | 119 | 9 | 21 | 21 | 13,445 |
| 56 | 1 | 113 | 1 | 1 | 1 | 1 |
| 56 | 2 | 117 | 5 | 8 | 6 | 132 |
| 57 | 1 | 115 | 1 | 1 | 1 | 1 |
| $d\ge58$ | 1 | $2d+2$ | 2 | 1 | 1 | 3 |
| $d\ge58$ | 2 | $2d+6$ | 6 | 3 | 3 | 520 |

The [last two rows](decimal-lifetime.md) apply separately to each $d$. The same work gives $4R+3\le r$ for $R\ge3$ at those depths. To see why the coefficient 4 is sharp, apply its construction at depth $D=\max(d,58)$ and keep just the outer $d$ pairs. For every $R$ this gives digit matches with $r=4R+58+2(D-d)$.

## 3. The two ways to reach the 139-digit bound

A single addition sees only the sums, so every split of a profile gives the same first image. For $r\ge0$, two digits of sum $q$ have $\min(q+1,19-q)$ possible splits. Subtract the leading-zero choice at the outermost pair if present. Digit matches force every outer split to agree with the digits at step 11 and with those at all later checks.

At 54 pairs and equality, there are two possible schedules of width increases, each repeated 14 times. Each 1 records an increase by one. Here are the numbers of distinct integers after each successive addition, over **all** starting integers with matching sums in that row.

| Growth bits | Profiles | Distinct images beginning at step 1 |
|---|---:|---|
| `00001110001` | 262 | 262, 240, 224, 216, 192, 4, 1 |
| `00011100010` | 617 | 617, 588, 565, 484, 4, 1 |

In the first row, no split works for literal matches. But all 262 first images belong to the **literal** starts in the second row. Both rows end at the same integer after seven and six steps respectively. The [data](../results/decimal_watch.json) give the common integer, the counts by row, and all minima. The two rows together contain the following number of integers passing the sum test.

```text
2263549106284660906014414592794218334466867200000000000
```

## 4. Keeping every possible exterior

Read the [column equations](decimal-lifetime.md) inwards. The width change $e$ and the two offsets $a,b$ form a cut. For the remaining $w$ digits $X$ the result has width $w+e$ and the following value, where the star reverses exactly $w$ digits.

```math
X+X^*+a10^w+b.
```

At each watched pair require its sum to return after eleven steps. Start from all 14 possible growth words up to rotation. At depth 54 and beyond, only rotations of `00001110001` survive. Include all rotations and group the paths by the list of sums at the beginning of the round. That list fixes the growth bits, but the path can still change between rounds.

| Depth | Paths | Groups | Neutral groups | Rounds excluding the other groups |
|---:|---:|---:|---:|---|
| 54 | 121 | 75 | 11 | 5 for 62 groups, 19 for the last two |
| 55 | 187 | 127 | 11 | 4 |
| 56 | 121 | 88 | 11 | 3 |
| 57 | 44 | 41 | 11 | 2 |
| 58 | 33 | 33 | 11 | See the earlier bound |

First settle overlaps. When $n<2d$ the final $2d-n$ observed sums must be symmetric, with an even central sum if present. Check each such list on a single split, since the first image is independent of the split. At 54 pairs one 107-digit profile returns just once. There are no other overlapping profiles at depths 54 to 58. For $d>58$ apply the previous depth inductively. It requires at least two unobserved digits, so $n\ge2d$.

A neutral group consists of one path. Its offsets obey $a=10^e c-1$, $b=c$, with `00111010011` giving $c$ when rotated together with the growth bits. The [neutral middle bound](decimal-lifetime.md) gives $4R\le r+2$. From three rounds on it gives $4R+3\le r$. In particular, for 54 pairs from round 19 on, or 55 to 57 pairs from round four on, this stronger bound applies to **every** input.

## 5. Proving the exclusions

For a group and a required number of rounds, make one layer of vertices for each time from 0 through $11R$. Initially the vertex selects a path in the group. Keep it for one round and then permit **any** new selection. Each edge records one cut. For an additional inner pair give its sum $q$ at each time, with no return condition on it. If a cut allows $q$ to produce $s$ and leaves a new cut, connect the enlarged vertices with that new label.

Retain all vertices on a complete time path by forward and backward reachability. An empty layer excludes a return. Beyond the center use the [zero-padded column identity](decimal-palindrome.md). For space, one may continue on a shorter time interval, keeping **every** surviving vertex at each retained time. This forgets restrictions. It cannot remove any real solution. For the two difficult groups at 54 pairs, 15 extra pairs suffice to exclude 19 rounds. Each group allows four paths per round.

For depths 55 to 57 check the remaining rounds by reading the sums at time zero, with or without a single center digit, for every $0\le r\le4R-3$. At 54 pairs with disjoint ends and $R\le6$, the bound is strict automatically. For each $7\le R\le18$ and $0\le r\le4R-25$, the [C++ search](../scripts/decimal_watch.cpp) selects a time $t$ and a number $k$ of extra pairs. At time $t$ the middle has width $w=r+g_t$, where $g_t$ counts width increases so far. For each retained prefix try every one of the following completions.

```math
19^{\lfloor w/2\rfloor-k}10^{w\bmod 2}.
```

Now require every subsequent step through $11R$ to fit its prescribed width. This test uses the whole middle. The two searches traverse the graph in opposite directions, derive their relations from input sums or output digits, and add by whole columns or by halves. Both produce the same [record](../results/decimal_watch.txt). The `L` lines give depth, retained time interval and vertex count. Each `P` line gives $r,t,k$, prefix count, trial count and hit count. Its hits precede it as `H` lines, with the path index and sums from `a` for zero to `s` for eighteen.

Each direction makes **23,128,636** tests and leaves **699** candidates. A candidate at time $t$ might have no history. For each $h=1,\ldots,t$ try all paths for the last $h$ steps. Read the final sums from outside in, propagating all possible cuts backwards in time. When at most one initial digit remains, try its possible values exactly. Failure at any $h$ excludes this candidate. This removes **697** candidates using at most 13 steps. The two survivors have $R=14$, $r=31$ and $t=7,6$ respectively. Recover every initial profile and verify the full integers.

## 6. Reproduction and scope

[Python](../scripts/decimal_watch.py) rebuilds all groups, checks the exclusions in Section 4 and verifies the survivors and counts from the saved record. The optional [C++ predecessor search](../scripts/decimal_history.cpp) independently computes each first failing history length and every initial profile of the two viable cases. Use `--native` to regenerate the time windows as well.

```sh
python3 -I -B scripts/decimal_watch.py
python3 -B -m unittest tests.test_decimal_watch
xmake -b decimal_history
python3 -I -B scripts/decimal_watch.py --history
xmake -b decimal_watch
python3 -I -B scripts/decimal_watch.py --native --cache build/decimal-watch
python3 -I -B scripts/decimal_watch.py --lean
```

The [Lean checker](../formal/DecimalWatch.lean) proves the digit matches and the absence of palindromes through the last required step for [seven least examples](../formal/DecimalWatchExamples.lean). Both [proof checkers](../results/decimal_watch_lean.json) accepted these proofs. The upper bounds, minimality and exhaustive counts rely on the finite calculations above.
