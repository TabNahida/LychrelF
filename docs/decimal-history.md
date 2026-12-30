# Three steps or eleven to the same decimal target?

**English** · [简体中文](decimal-history.zh-CN.md) · [Topic index](topics.md)

A [53-step return](decimal-fibre.md) gave 3,946 different integers with the same third image $J$. Only four have a positive predecessor, and none has a two-step predecessor. Yet **the longest path to $J$ has eleven steps**. If the term three steps before $J$ must have the prescribed ends, the longest path has four steps. The eleven-step path avoids all 3,946 starting points.

Let $T$ denote decimal reverse-and-add. A parent of $y$ is a positive $x$ with $T(x)=y$. Here a root is a positive nonpalindrome with no parent. The depth of $y$ is the largest $d$ for which $T^d(x)=y$ for some positive $x$. This is finite since $T(x)>x$.

## 1. All parents of the prescribed family

Take the two ends $P,Q$ of length $w=43622$ from [the 87,252-digit input](../results/decimal_43622.txt). Write $Y(u)=P\,u\,Q$ with $u$ padded to eight places. The target $J=T^3(Y(05079696))$ has 87,254 digits. Among the 3,946 middles giving that target, these are all those admitting parents. The sums and counts refer to the **parent's** middle.

| $u$ | Opposite pairs, outside first | One middle | Number |
|---|---|---:|---:|
| `12188121` | 10, 11, 10, 17 | `12189999` | 1,296 |
| `37111173` | 12, 16, 10, 10 | `37119999` | 1,701 |
| `37388373` | 12, 16, 12, 17 | `37389999` | 294 |
| `39633693` | 12, 18, 15, 12 | `39639999` | 196 |

Every $Y(u)$ begins with 5 and ends with 4. Its parent must have the same width, since an addition starting one digit shorter could only reach a longer word beginning with 1. At fixed width the image determines the entire vector of opposite sums. To see why, the last digit fixes the outer sum modulo 10. The leading contribution, including possible overflow, fixes it up to a carry of at most one. The two conditions determine the sum. Remove it from both ends and repeat. This argument works with leading zeros inside the number.

Take $B,E$ from the first and last $w$ digits after 35 additions of the [earlier input](../results/decimal_50036.txt). Write $S_8(v)$ for $v$ plus its reversal in exactly eight places. The [center transfer](../formal/CenterParents.lean) and the checked reference give

```math
\begin{aligned}
T(B\,00000000\,E)&=Y(0)-99999999\cdot10^w,\\
T(B\,v\,E)=Y(u)&\iff S_8(v)=99999999+u.
\end{aligned}
```

Why can we use $B,E$ even when the actual outer digits are unknown? In the reference comparison, the difference is a multiple of $10^w$ of magnitude below $2\cdot 10^8$ after division by that power. Peeling the outer pairs forces the same exterior **sums**. Thus every parent satisfies the middle equation, and each solution works with $B,E$. [Checking the eight-digit equation](../formal/ParentIndices.lean) leaves exactly the four rows.

There are **3,487** parents with these literal ends. For arbitrary ends let $q_j$ be the sums from $B,E$, numbered from zero. The first sum 4 has four ordered splits with nonzero leading digit. Every other sum $q$ has $10-|9-q|$ splits. The total over all parents of the prescribed family is the [33,764-digit integer](../results/decimal_forest.json)

```math
3487\cdot 4\prod_{j=1}^{w-1}(10-|9-q_j|).
```

**Every one of these parents is a root.** An odd sum rules out a palindrome. To rule out a further parent of the same width, the ten sums beginning at depth 26,931 already fail, even with both boundary carries free. They are

```text
18 18 11 10 12 6 6 4 0 0
```

For a further parent one digit shorter, test the six sums consisting of 3, 10 and the row's four middle sums. Allow both carries and all possible exposed high digits, then require the last pair to consume a single middle digit. All four tests fail. [The local tests](../formal/ParentBands.lean) depend only on sums, so cover every split. The [census theorem](../formal/DecimalForest.lean) also classifies the other 3,942 members of the family as roots.

## 2. Removing the restriction on the ends

Let $X$ be [this 87,250-digit integer](../results/decimal_history.txt). Put $X_t=T^t(X)$. Direct calculation gives $X_{11}=J$. Reading the changes of width **backwards**, with a 1 for a gain in forward time, gives

```text
11001001000
```

[The longest-path theorem](../formal/DecimalHistory.lean) proves that no positive integer reaches $J$ in twelve or more additions. Every $X_t$ with $0\le t\le11$ is a nonpalindrome of depth **exactly** $t$. Comparing the ends at each step rules out a palindrome. A greater depth would give a path longer than eleven by appending the remaining additions. In particular $X_8$ reaches $J$ in three steps but cannot be among the 3,946 inputs of Section 1.

**A local contradiction.** Read two lists of opposite sums from $X_{10}$. Take the first 15 pairs from the outside. Separately take the central 73 digits, recording 36 sums from the ends of that block and the central digit 4. The two lists are

```text
9 12 9 16 1 3 6 13 17 10 4 10 12 6 6

8 13 9 11 18 9 9 15 15 10 5 9 10 10 11 16 4 6
6 10 6 6 9 13 8 15 6 2 2 11 4 7 6 12 13 9
```

Each backward step chooses one bit for the width change. In both observations, try all digit pairs satisfying the [column equations](decimal-language.md). At the outside start with the ordinary carry boundary and leave the inward cut free. At the center start with **every** allowed boundary and enforce the final empty or single-digit test. These are necessary conditions, even when the unobserved digits vary freely. Both tests must accept the same sequence of bits on any [true path](../formal/HistoryOrbit.lean).

* The [outer proof](../formal/HistoryFront.lean) forces every hypothetical eleven-step history ending at $X_{10}$ to begin, in backward order, with `100100101`.
* The [central proof](../formal/HistoryCore.lean) already rules out these first nine bits. Each graph transition is checked by [inclusion](../formal/HistoryPath.lean). Every possible predecessor of an accepted word must be present in the next graph.

The hypothetical eleven-step history ends at $X_{10}$. The actual eleven-step path ends one addition later, at $J$.

**Why changing the penultimate integer cannot help.** The first two sums 9 and 12 force a gain, and $J$ ends in 9. A parent of the same width as $J$ would have an outer sum congruent to 9 modulo 10 and at most 18, hence equal to 9. This would give a leading 9 or a gain, whereas $J$ begins with 1. Every parent must therefore have the width of $X_{10}$. Equality of the image forces both observations to agree. Hence none of these parents has an eleven-step history. Taking the last twelve steps of any longer path now gives a contradiction. See [the depth proof](../formal/HistoryDepth.lean).

## 3. Two independent gaps of any common length

The concrete path yields a general construction. In the following strings keep all zeros. They give the first 22 digits $H$, the central 90 digits $M$ and the last 22 digits $L$ of $X$.

```text
H = 1106400087730360358033
M = 070000090680360803806406000010058080803800070990079919599995899326999999929999799192050090
L = 9999991992999908499790
```

For $r\ge0$ take arbitrary strings $U,V$ of exactly $r$ digits each. The input $H\,U\,M\,V\,L$ has width $134+2r$. The example above uses $r=43558$. For **every** filling, all terms from time 0 through 11 are nonpalindromes and their depths run from 0 through 11. Their final values may differ.

At each addition keep shorter ends that agree for both possible incoming high carries. The low end is computed from the fixed outside digits. To preserve the center, reverse the known central block at its exact width $m$, add the block and either incoming carry, remove the last digit and keep the next $m+g-2$ digits when the width gain is $g$. The [checked steps](../formal/HistoryFrame.lean) give identical retained digits for both carries. At time 10 the retained ends and center supply exactly the previous obstruction. The [family proof](../formal/HistoryFree.lean) checks unequal ends at every time.

## 4. How many roots share the first image?

For a fixed filling put $s_i=U_i+V_{r-1-i}$ with digits numbered from zero. The [exact number of positive inputs](../formal/HistoryMass.lean) with the same first image is

```math
F\prod_{0\le i<r}(10-|9-s_i|),\qquad
F=580147665253306422084627333120000000000.
```

The first image begins with 2, so no shorter input is possible. The fixed pairs give $F$ splits, including the nonzero leading digit test. The variable pairs contribute independently. All these inputs are nonpalindromic roots with the same maximal depth at every subsequent term through step 11. For the concrete $X$, this count has [26,781 digits](../results/decimal_history.json). Taking zeros in $U$ and nines in $V$ gives $F\,10^r$ roots for one first image.

There is also a count across different first images. Start with the $F$ inputs at $r=0$ and insert the same pair of strings into each. Their first images still agree for that fixed pair. The two gaps and the shortened word can all be recovered from the resulting input. This [injection](../formal/HistoryDensity.lean) gives at least $F\,10^{2r}$ distinct roots with the eleven-step property at every even width from 134 on. No claim is made about the future after step 11.

## 5. Verification

The [C++ search](../scripts/decimal_reverse_path.cpp) finds a path of length ten and replaces its first four steps by five. [Python](../scripts/decimal_history.py) checks the resulting full integers and reconstructs the two finite graphs. The [parent census](../scripts/decimal_forest.py) also runs separate C++ counters. The three kernel reports cover the [restricted family](../results/decimal_forest_lean.json), [unrestricted depth](../results/decimal_history_lean.json) and [counting theorems](../results/decimal_history_mass_lean.json). The C++ search supplies an example. The upper bound is independent of how it was found.

```bash
xmake -b decimal_orbit
xmake -b decimal_ancestry
xmake -b decimal_parents
xmake -b decimal_reverse_path
python3 -I -B scripts/decimal_forest.py --lean
python3 -I -B scripts/decimal_history.py --search --lean
python3 -B -m unittest tests.test_decimal_forest tests.test_decimal_history
```
