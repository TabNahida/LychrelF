# A strict improvement in decimal palindrome frequency

**English** · [简体中文](decimal-frequency.zh-CN.md) · [Topic index](topics.md)

Start at any positive decimal integer $n$ and continue reverse-and-add even after a palindrome. Write $H$ for the number of palindromes at steps 1 through $t$, and $H_0$ for the total including the initial term. At every width and every $t\ge0$,

```math
254H(n,t)\le23t+2380,\qquad 254H_0(n,t)\le23t+2403.
```

Thus the upper density, even over intervals starting arbitrarily late, is at most $23/254<1/11$. Both constants are best possible at this slope. The first equality holds for $n=10000,t=18$, the second for $n=10001,t=17$. Both counts are 11. We do not know the optimal slope or whether 196 ever reaches a palindrome.

## 1. Where the old estimate loses information

Use the [price tree](decimal-window.md) with 546,893,730 leaves. Its input consists of sums of opposite digits, reading both streams past the centre and padding with zeros only beyond the **full width**. A leaf gives the price $P$ of an integer. A shorter prefix has the maximum price of its descendants. Prices range from 0 to 103.

For one true addition write $m=1$ when the output is a palindrome and 0 otherwise. Its slack is the nonnegative integer

```math
s=1+P_{\mathrm{in}}-P_{\mathrm{out}}-11m.
```

Indeed, on the input leaf try both inward boundary carries and test the output pairs as far as the leaf specifies. Let $M$ indicate that all these pairs agree and $z$ denote their sums. The checked inequality is $11M+P(z)\le1+P_{\mathrm{in}}$. We have $m\le M$ and $P_{\mathrm{out}}\le P(z)$. A **tight** step has $s=0$. It forces $M=m$ and equality of the two destination prices. In particular, if the prefix test passes, all further output pairs must match too.

To count the input itself, prepend one virtual observation with incoming price 103. A nonpalindrome costs positive slack. A palindrome has price at most 93. To see this, feed its digits as the sums of a fictitious input and choose zero inner carry. This produces the same palindrome with every compared pair equal, so the one-step inequality applies. Whenever this virtual observation is tight it is a hit, all its output sums are even and the new price is 93. These are the only facts used about a first tight step from 103.

The following two finite checks are the new input.

1. A consecutive run of tight steps contains at most **22** hits. For the virtual first observation this also follows from the second check.
2. Starting at price 103, a tight run has length at most 101, with at most 11 hits if its length is 29. It has at most **12** hits even if we count the next observation, which can have positive slack.

## 2. Turning a finite check into an infinite-time bound

On a segment of $t$ observations write $H$ for its hits, $S$ for its total slack, and $p,u$ for the initial and final prices. At most $S$ steps have positive slack. These separate at most $S+1$ tight runs. Hence

```math
11H+S+u=t+p,\qquad H\le22+23S,\qquad
254H+23u\le23(t+p)+22.
```

For $p\le102$ this already suffices. If $p=103$ and $S>0$, group the first tight run with the first positive-slack step. They give at most 12 hits. The remainder has at most $22+23(S-1)$ hits. Thus $H\le11+23S$. For $p=103$ and $S=0$, only the case $H=12$ needs attention. It forces $u=t-29$. The length-29 check excludes $u=0$, so $H\le11+23u$. Substitution proves the claimed ordinary bound. The inclusive count uses $t+1$ observations.

This extends the [complete test for linear bounds](decimal-window.md) to nonnegative integers satisfying $23b\le254a$. The same three endpoint inequalities characterize $bH\le at+c$, and the same four characterize $bH_0\le at+c$. The proof through step 18 is unchanged. Afterwards use $254(H-11)\le23(t-18)$ for $H>11$. The inclusive argument shifts the endpoint to 17.

## 3. Keeping the cost of a deleted path

Give a finite directed graph nonnegative vertex and edge weights. A path also earns a left bonus at its first vertex and a right bonus at its last. At a source, record the entire singleton score and pass the left bonus plus the vertex and edge weights to each successor by maximum. Delete the source. Apply the reverse operation at a sink. Either change accounts for every path that used the deleted vertex. A threshold can stop deletion early. All retained bonuses are then carried into the next graph.

Start with an edge from a branch to each child of equal price, worth zero. Each tight addition supplies a time edge from its leaf to the output prefix node with weight $M$. There are 709,227,147 tight choices, of which 17,915,853 score one. An actual tight run follows time edges joined by branch edges. Initial bonuses are zero. After deleting sources with left bonus below five and sinks with right bonus below five, 93,840,740 vertices remain. Propagate endpoint bonuses through surviving branch edges and account separately for paths using only such edges.

Now use one vertex per remaining time choice, with its own mark and the bonuses of its two ends. If the next leaf is shorter than the output prefix, the first extra sum different from nine fixes the next high carry. If the next leaf is longer, follow equal-price children while checking that the preceding addition can produce the extra sums. Keep both carry choices when neither is ruled out.

## 4. Checking one more column of every step

A cut carries a width increment $g$, a low carry $c$, a high carry $e$ and a displaced high digit $h$ if $g=1$. Set $h=0$ otherwise. There are $4+40=44$ choices. With input sum $q$ and next high carry $f$, solve

```math
q+f=10e+x,\qquad q+c=10c'+L,\qquad
D=(1-g)x+gh,\qquad r=D+L.
```

All carries are bits, $0\le q\le18$, and $x,L$ are decimal digits. The next cut has $e'=f$ and $h'=gx$. A marked step requires $D=L$. These equations also apply beyond the end of a short integer by [full-width padding](decimal-padding.md).

For each vertex make a copy for every allowed column choice. In columns already specified by its leaf there is only one choice. Retain a previous edge between copies only if the new output sum $r$ at its source equals the new input sum at its target. The bonuses are unchanged. Every actual path supplies its own choices, so the lifted graph still covers it. After each column repeat the source and sink deletion. The general check starts with three columns already present after deletion. Its last graph becomes empty at column 19. The largest recorded score is 22.

| Stage | Retained vertices | Retained edges | Highest score so far |
|---|---:|---:|---:|
| Time choices | 70,962,423 | 130,334,358 | 10 |
| 8 | 55,649,636 | 100,196,032 | 12 |
| 13 | 1,174,808 | 1,721,066 | 16 |
| 17 | 9,442 | 13,126 | 20 |
| 19 | 0 | 0 | 22 |

## 5. Starting at price 103

After the first tight step there are 421 even-sum leaves of price 93 with two carry choices apiece. This time use the original graph **before any deletions**, keeping a separate layer at each elapsed time $t$. A vertex at input price $P$ has already accounted for $(103+t-P)/11$ hits. Advance along tight steps. Once 12 hits have occurred, flag a possible next hit as a terminal vertex and stop that path. The terminal step itself is allowed positive slack.

The 907,747 vertices reach only layer 101. No layer has more than 12 completed hits and layer 29 has at most 11. Give entry bonus 30 at time 1 and exit bonus 30 at every flagged terminal. A path connecting them would score at least 60. The same column and deletion checks leave an empty graph at column 14 with maximum recorded score 41. This excludes a thirteenth hit following an entirely tight prefix. Therefore every actual tight prefix is covered by the truncated calculation. The [separate 103-term certificate](decimal-window.md) is unnecessary here.

## 6. The orbit of 196

For 196 and the [free-middle family](decimal-guard.md), put $T=100733730$. The last five fixed sums at this step are $6,6,4,8,5$ in order from the ends. The last nine transitions recorded in the [two-stage check](../results/decimal_guard_100m.json) determine a deeper price.

Work backwards one step at a time. Keep the recorded cut depth, last non-nine and following nines, carry into that non-nine, growth and first mismatch. Enumerate all inputs of the indicated depth that produce a remaining prefix using the equations in Section 4. The sizes after each inversion are `3, 1, 4, 1, 1, 1, 2, 1, 1`. The sole prefix at $T-9$ is $2,14,14,13,4,15,13$. It already reaches a leaf of price 38. Applying the price-sensitive inequality from Section 2 at this earlier step, using the absence of hits through $T$, yields

```math
254H(n,t)\le\max(0,23(t-T)+1103).
```

[Keeping more of the tail information](decimal-reach.md) excludes 13 more steps and gives a smaller bound thereafter.

## 7. What is verified

The [packed C++ traversal](../scripts/decimal_streak.cpp) works from sources first. The [independent auditor](../scripts/audit_decimal_streak.cpp) uses decimal digits and signed offsets, deletes sinks first and checks the resulting inequalities on the edges. The [driver](../scripts/decimal_frequency.py) compares both traversals, checks all 950 cut transitions and tests 68,894 actual padded columns. The [report](../results/decimal_frequency.json) includes every layer. Its first general row counts unused slots for fast indexing. The auditor starts with only the 160,236,008 actual choices. All retained counts agree.

[Lean checks the graph argument](../formal/StreakGraph.lean), [the cut equations](../formal/StreakGate.lean), [the counting implications and both equality examples](../formal/StreakBudget.lean). Two kernels replayed [3,133 declarations](../results/decimal_frequency_lean.json) and rejected a corrupted proof. The Lean inequality takes the results of the large finite computations as hypotheses. Those computations are checked in C++.

Build with xmake. The first Python command checks the small calculations and report. Allow about 25 GiB of RAM for the sequential native replays. They expand the [compressed price tree](../results/decimal/weight11.bin.xz). The Lean run uses the project's two proof checkers.

```sh
xmake -b reduce_decimal_density
xmake -b decimal_streak
xmake -b audit_decimal_streak
xmake -b decimal_orbit
xmake -b decimal_guard
xmake -b audit_decimal_guard
python3 -I -B scripts/decimal_frequency.py
python3 -m unittest tests.test_decimal_frequency
python3 -I -B scripts/decimal_frequency.py --native --threads 7
python3 -I -B scripts/decimal_frequency.py --lean
```
