# Root counts for the nine-step merger and for any prescribed future

**English** · [简体中文](decimal-moment.zh-CN.md) · [Topic index](topics.md)

Let $T(x)=x+R_{10}(x)$ on positive decimal integers. A root has no positive predecessor under $T$. Consider all 1,000-digit numbers which avoid palindromes at times 0 through 8 and at time 9 reach

```math
10755470(10^{997}+1).
```

**At least $2.6\times10^{607}$ of these numbers are roots.** In the entire family the fraction with a predecessor is at most $10^{-126}$. Every member has exactly the palindrome times of two copies of 196 spaced 997 places apart, even after they interact. This comparison holds for all times. It leaves open whether a palindrome ever occurs.

## 1. Statements for every sufficiently large width

For an even length $L\ge58$ or an odd length $L\ge45$, use $d=L-3-(L\bmod 2)$. Choose one of the following collections of $L$-digit starts. All the results count **distinct integers**, including all possible routes to the target.

* Avoid palindromes at times 0 through 8 and reach $10755470(10^d+1)$ at time 9.
* Have exactly the same palindrome times as $196(10^d+1)$ for the entire infinite orbit.
* Agree with the palindrome tests of 196 from time 0 to time $t$, whenever $T^t(196)$ fits in $d$ digits.

Write $S$ for the number of starts and $E$ for the number of those starts with a predecessor. The [width theorem](../formal/MomentNine.lean) gives both inequalities

```math
S-E\ge\frac{c}{10}10^e,\qquad 10^k E\le S.
```

| Length | $c$ | $e$ | $k$ |
|---|---:|---|---|
| Even | 26 | $\lfloor61547L/100000\rfloor-8$ | $\max(1,\lfloor39547L/300000\rfloor-5)$ |
| Odd | 13 | $\lfloor60537L/100000\rfloor-8$ | $\max(1,\lfloor38537L/300000\rfloor-5)$ |

The first family is contained in the second one by [nine-step synchronization](decimal-nine.md). The third uses the extra width condition because it compares with a single 196. The counts for the first two need no assumption about the future of 196.

The same inequalities hold for **all starts avoiding palindromes through a specified time** if the spaced copies are known to avoid them that long. With the [62 million checkpoint](decimal-bridge.md) and the [200 million calculation](decimal-checkpoint.md), $L=25662450$ gives at least $2.6\times10^{15794460}$ roots and an exception fraction at most $10^{-3382904}$. This numerical application depends on the separate finite computations.

## 2. A cubic bound independent of 196

At any length $L\ge2$, choose the starts by a property of their **next integer**, then optionally discard initial palindromes. Set $n=\lfloor L/2\rfloor-1$. The [uniform bound](../formal/MomentDensity.lean) is

```math
4^n E^3\le 307040\cdot11^n S^2.
```

Each group is specified by an outer sum, $n$ more opposite sums and a centre of zero or one digit. All splits in one group have the same next integer. Use the [two inverse carry calculations](decimal-proportion.md) to count paths from a parent of equal or shorter width. For a fixed first sum there is at most one entry state of each kind. Ignoring the terminal test can only increase each count.

Let $H_i(Q)$ count paths from state $i$ on the list $Q$ of inner sums. Let $P(Q)$ count ordered inner splits, so each sum $q$ contributes $m(q)=\min(q+1,19-q)$. To bound a cubic moment, let **three paths independently choose successors using the same sum**. If $A_q$ is the transition matrix, the resulting operator is

```math
M=\sum_{q=0}^{18}\frac{A_q\otimes A_q\otimes A_q}{m(q)^2}.
```

Starting at $(i,i,i)$, applying $M^n$ to the all-ones vector counts the sum of $H_i(Q)^3/P(Q)^2$ over all $Q$ of length $n$. [Lean](../formal/MomentTensor.lean) clears the denominators by $2520^2$ per pair. This is an ordinary tensor product of finite nonnegative matrices. No conjecture or external comparison theorem is used.

* Equal width uses four carry states. The [64 ordered triples](../formal/MomentAligned.lean) have a positive integer vector $v$ with $Mv\le(11/4)v$ and $1\le v_i\le17$.
* In the shifted case the saved digit and two carries reduce to [a residue modulo 11 and one high carry](../formal/MomentShift.lean). The updated residue is the sum minus the old residue modulo 11. The three residues therefore stay equal. On [88 ordered triples](../formal/MomentLinked.lean) the same inequality holds with $1\le v_i\le84$.

For the two entry counts use $(x+y)^3\le4(x^3+y^3)$. This gives $4(17+84)=404$. Each nonempty selected group has size at least $P(Q)/2$ because at most one palindrome could be deleted. The squared denominator costs at most another factor of four. Summing over 19 outer sums and up to ten centres costs $19\cdot10$. This accounts for $307040=404\cdot4\cdot19\cdot10$.

The aggregation is the inequality $E^3/S^2\le\sum_i E_i^3/S_i^2$ over nonempty groups, with the zero case handled separately. The [integer proof](../formal/MomentCubes.lean) uses $3a^2b\le2a^3+b^3$ so that it never divides by a group size.

## 3. Applying the bound to 196

The [same graphs](../results/decimal_nine.txt.xz) as in the original merger proof admit stronger rational growth factors. Recheck the positive vector at **every** vertex. With $A$ the weighted adjacency matrix, the new comparisons are

| Length | Vertices | Comparison | First width |
|---|---:|---|---:|
| Even | 2,312 | $10000Av\ge170193v$ | 58 |
| Odd | 963 | $1000Av\ge16246v$ | 45 |

The [starting counts](../formal/MomentRows.lean) and [integer powers](../formal/MomentGrowth.lean) give $9S\ge c10^e$. The inequality $11^{25}\le4^{25}10^{11}$ and the choice of $k$ give $10^k E\le S$. Since $k\ge1$, at least nine tenths are roots. This yields the coefficient $c/10$ from the first section. The population in each statement is the full set satisfying the condition. Restricting attention to the paths in a sufficient subgraph could change the fraction.

## 4. How close is the base 2.75 to optimal?

For a fixed parity let $Z_n$ be the largest $E^3/S^2$ over nonempty permitted selections at length $2n+2+r$. The following limit concerns **this cubic statistic**, independent of the nine-step construction. Its proof uses the integer matrices and an elementary limit argument outside Lean.

```math
\lambda=\lim_{n\to\infty}Z_n^{1/n},\qquad
2.74804640367769287929\le\lambda\le2.74804640367769287930.
```

Permuting the three paths leaves the calculation unchanged. The matrices reduce to 20 and 44 rows. Write $A$ for the equal-width operator on unordered triples, and $s_n$ for the largest row sum of $A^n$. The [stored integer vectors](../results/decimal_moment.json) bound the ratios $(Av)_i/v_i$ between the displayed endpoints. The shifted operator has all its corresponding upper ratios below 2.73. Hence $s_n$ grows at least as fast as $2.748^n$, and the shifted contribution is bounded by a constant times $s_n$. The argument of section 2 therefore gives $Z_n\le C s_n$ for an absolute constant $C$.

To get the reverse bound up to a polynomial factor, take outer sum 17 and centre empty or 0. There are two outer splits. Neither starts with 1, and only $(9,8)$ admits an equal-width predecessor. It leads to carry state $(1,0)$. All starts are nonpalindromic. For this subcollection the sum of the group statistics is exactly one quarter of the corresponding diagonal entry of $A^n u$, where $u$ accepts a triple if each member accepts the centre. The vector $u$ is nonzero. Every entry of $A^4$ is positive. Applying four steps at both ends bounds that diagonal entry below by a positive constant times $s_{n-8}$, hence by a positive constant times $s_n$ for $n\ge8$.

For each group with $E_i>0$, the ratio $E_i/S_i$ lies between $1/(2\cdot10^n)$ and 1. Partition these ratios into $O(n+1)$ intervals with endpoint ratio two. Take the interval contributing the largest sum of group statistics. Its union is permitted because the target determines the opposite sums at fixed width. Its statistic is at least one eighth of that interval's sum, since it uses the weighted average of the ratios before cubing. Thus $Z_n\ge C' s_n/(n+1)$ for some $C'>0$ and all sufficiently large $n$.

Finally $s_{m+n}\le s_m s_n$. Dividing $n$ into blocks of a fixed size and a bounded remainder gives convergence of $s_n^{1/n}$ to its infimum. The same limit holds for $Z_n^{1/n}$. For the separate question of exactly which sizes force a vanishing nonroot fraction, see the [sharp size threshold](decimal-threshold.md).

## 5. Verification

[C++](../scripts/decimal_moment.cpp) builds the operators from sums of input digits. [Python](../scripts/decimal_moment.py) starts from output digits, checks every entry and verifies the bounds by integer arithmetic. A direct check uses all outer-17 groups with up to three inner pairs and each of the two specified centres.

[Lean and Nanoda](../results/decimal_moment_lean.json) each replayed 21,360 declarations and rejected the damaged `DecimalMoment.merge`. This includes the cubic inequality with base $11/4$, the graph comparisons and the nine-step applications. `DecimalMoment.at62` derives the counts from the initial tests, the width at 62 million and a guarantee for a specified continuation. `DecimalMoment.at200` also checks how the two later intervals join. The orbit, widths and carry guarantees enter as external hypotheses. The optimal-rate analysis in section 4 is separate.

```sh
xmake -b decimal_moment
python3 -I -B scripts/decimal_moment.py
python3 -I -B scripts/decimal_moment.py --lean
```
