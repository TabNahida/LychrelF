# Exact sizes of decimal classes with the same carry observations

**English** · [简体中文](decimal-grid.zh-CN.md) · [Topic index](topics.md)

For the [nine-step record](decimal-strip.md), fix the width $w\ge2$ and read the cuts at even depths through $2\lceil w/4\rceil$. How many different starts give that exact record, and how many different integers can appear after one addition?

For the term at **100 million additions from 196**, the answer to the second question is **$2^{7{,}240{,}528}$**. Every one of those first images maps to the very same term of the orbit on the next addition. Among the first images, the proportion reachable by two additions from any positive integer is less than $10^{-82487}$.

## 1. The free choices

Let $q_j$ be the sum of the digits at depth $j$ from either end of an input $x$. Use the notation of the [cut equations](decimal-strip.md), with $y=T(x)$ and $r=\lfloor w/2\rfloor$. If the first step preserves width, the input sums are fixed. All ways of splitting them into digits give the same record and the same first image.

If the first step grows, only the following changes are possible. Choose an even $j\ge2$ with $2j+3\le w$ and replace $q_j$ by $q_j+9\sigma$ for $\sigma=1$ or $\sigma=-1$. All changes are independent. The [local test](../scripts/decimal_switch.hpp) is

| Allowed pair of values | Condition on both neighbors $q_{j-1},q_{j+1}$ |
|---|---|
| $1\leftrightarrow10,\ldots,8\leftrightarrow17$ | Neither equals nine. |
| $0\leftrightarrow9$ | Both are greater than nine. |
| $9\leftrightarrow18$ | Both are less than nine. |

**Necessity.** By [two-column reconstruction](../formal/StripMerge.lean) the second sum of each block stays fixed and the first can differ only by nine. The outside sum cannot change because the leading digit of the first image is one and the four-digit change below would alter that one. At a central singleton the sum must be even. If the last two columns are reflected copies, fixing the second fixes the first as well. These exclusions give the stated range.

More precisely, the two fixed cuts and the unchanged output sums force the following changes on four output digits. At the outermost block the first of these changes would alter the leading one.

```math
(\Delta h_j,\Delta h_{j+1},\Delta l_j,\Delta l_{j+1})
       =(\sigma,-\sigma,-\sigma,\sigma).
```

To see this, the high block changes by $9\sigma$ after division by the growth factor ten. The low block, read from right to left, has change $\Delta l_j+10\Delta l_{j+1}=9\sigma$. The output sums force opposite digit changes. Solving these two linear equations gives the display.

For an increasing change the two ends of the adjusted input sum must both switch from no outgoing carry to a carry. A neighboring nine would transmit the change farther. When the sum starts at zero the incoming carries must both be one. When it starts at nine they must both be zero. For one through eight either incoming bit works. The decreasing case reverses these rules. This gives the table and also the equivalent four-digit range test.

**Sufficiency.** Each allowed digit change gives exactly the change $9\sigma(10^j+10^{w-1-j})$ in the first image as an integer. The four positions of different changes are disjoint, including the innermost allowed block. Reflected copies of the changed input sums do not enter the observed half. Each changed block restores its right cut and leaves every output sum unchanged. Later records therefore agree. The first images are distinct because their changed blocks are distinct.

## 2. Two exact counts and a sharp bound

Let $E$ be the set of eligible positions passing the test, empty on a step without growth, and write $h=\#E$. The number of first images is $2^h$. An inner sum $q$ has $\min(q+1,19-q)$ digit splits. At each changeable position the two split counts add to eleven. The leading digit must be positive and a central singleton contributes one. Thus the class size is

```math
M=\min(q_0,19-q_0)\,11^h
\prod_{\substack{1\le i<r\\i\notin E}}\min(q_i+1,19-q_i).
```

Every $h$ from zero to $\max(0,\lfloor(w-3)/4\rfloor)$ occurs. At fixed $h$ the exact maximum is

```math
M_{\max}=9\cdot11^h 9^a 10^{r-1-h-a},\qquad
a=\begin{cases}
0&h=0,\\
h&h>0,\ w\equiv3\pmod4,\\
h+1&\text{otherwise}.
\end{cases}
```

Indeed the $h$ positions require at least $h+1$ neighboring odd positions when $h>0$. Each noncentral neighbor is different from nine and loses at least one digit split. Only when $w\equiv3\pmod4$ can the central singleton be one of them. For equality set the outside sum to ten. Set the last $h$ eligible even sums to one and their odd neighbors to eight. Use nine at all remaining pairs and eight for a central singleton. No other eligible position has two neighbors different from nine.

## 3. Which starts have parents?

Assume $q_0\ge12$. Every start begins with at least three, so a parent must have the same width. Every first image begins with one and ends with at least two. An addition of constant width cannot have a first digit smaller than its last. Thus **every** parent of a first image has width $w$. At fixed width its sum profile is unique. Consequently all these parents belong to the class under study.

Use the [four-state parent count](decimal-ancestry.md) and branch at each changeable position. In a state $(H,C)$, for a candidate parent sum $v$ and inner carry $h'$ set

```math
v+h'=10H+b,\qquad v+C=10C'+c.
```

Accept the transition to $(h',C')$ if $b,c$ are digits and $b+c$ is an allowed sum of the start. Counting paths gives $A$, the number of starts with a parent, since the parent sums are unique for a given start. Weight each edge by the number of splits of $v$ to get $B$, the number one step earlier. For even width the final carries must meet. For odd width the low carry must have the parity of the central digit.

To count first images without multiplicities, propagate a **set** of possible carry states for each allowed sum. There are at most sixteen subsets. This gives $S$, the number of first images having a two-step source. Weighting instead by the number of splits of the chosen input sum gives $U$, the number of starts mapping to those supported images.

## 4. Two checkpoints of 196

The entries are **numbers of decimal digits** of the counts. The [exact-count fingerprints](../results/decimal_grid.json) include the first 32 digits and a digest of each full integer, as well as the complete histograms for the product formula.

| Count | 50 million | 100 million |
|---|---:|---:|
| Starts $M$ | 8,021,942 | 15,932,865 |
| First images $2^h$ | 1,076,977 | 2,179,617 |
| Images with two-step sources $S$ | 1,038,955 | 2,097,129 |
| Starts mapping to those images $U$ | 7,993,448 | 15,869,587 |
| Starts with parents $A$ | 1,130,999 | 2,266,868 |
| All parents of starts $B$ | 8,494,623 | 16,932,715 |

At 50 million steps $h=3{,}577{,}637$. At 100 million steps $h=7{,}240{,}528$. The number of roots is $M-A$, and $M-U$ of them lead to images whose every parent is a root. At the two checkpoints all starts have a fixed odd sum at depth three and one respectively. The corresponding first images have odd sums at depth three and zero. Thus neither row contains a palindrome. Together with the [checked prefix of 196](decimal-100m.md), each start is Lychrel **if and only if** 196 is, under either convention. This does not establish infinite avoidance.

## 5. Reproduction

The [C++ profile check](../scripts/decimal_strip.cpp) compares both switch criteria, changes all eligible sums at once, and checks all even cuts and the actual second image. [C++ with GMP](../scripts/decimal_grid.cpp) and [Python](../scripts/decimal_grid.py) count independently and compare complete integers. The switch classification and counts use the argument above and computational checks. The [Lean reconstruction proof](../formal/DecimalGrid.lean) covers the observation theorem.

Use the [196 transcripts](decimal-100m.md) or their final decimal integers alone for the last command. Without these files the short check covers the recorded metadata and 513 examples attaining the bounds.

```sh
xmake -b decimal_strip
xmake -b decimal_grid
python3 -I -B scripts/decimal_grid.py --native
python3 -B -m unittest tests.test_decimal_grid
python3 -I -B scripts/decimal_grid.py --long orbit50.txt orbit100.txt
```
