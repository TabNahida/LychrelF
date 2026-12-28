# How deep can the best decimal match be?

**English** · [简体中文](decimal-peaks.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** When the same decimal ends return every twelve steps, how deep can the best match be? At three rounds there are **two different sharp answers**, depending on whether we compare digits or opposite sums. At four rounds the bounds coincide again.

## 1. A bound that accounts for the shallowest comparison

Use ordinary decimal reverse-and-add on a positive integer, continuing through palindromes. At times $12j$ and $12(j+1)$ compare the first and last $d_j$ digits, using disjoint pairs. Alternatively require only their sums, ordered from outside in, to agree. Take $R$ consecutive comparisons with $d_j\ge71$. Restrict to the **nine-pair type** of the [exterior classification](decimal-tracking.md). The [neutral type](decimal-neutral.md) has a separate bound.

Let $w$ be the starting width, $a$ the smallest chosen depth and $b$ the largest. The inequality is

```math
5b+a+K\le3w .
```

| Number of rounds | $K$ for sums | $K$ for digits | Initial width at equality | Depths at equality |
|---|---:|---:|---:|---|
| $R\ge1$ | 0 | 0 | 146 | 73 |
| $R\ge2$ | 3 | 3 | 145 | 72, 72 |
| $R\ge3$ | 4 | 6 | 152 / 149 | 73, 76, 72 / 74, 72, 71 |
| $R\ge4$ | 8 | 8 | 157 | 78, 76, 73, 73 |

**Every row is sharp** for the indicated lower bound on the number of rounds. The [five integers](../results/decimal_peaks.json) are under `examples`. For the 152-digit example the second comparison reaches 76 pairs of sums, but the digits themselves agree only through pair 75. The 149-digit example attains the digit bound. The endpoints differ by three digits in width at every round.

Write $M$ for the largest number of unchecked digits in the **earlier** word of any comparison. We have $w\le M+2a$ at the shallowest comparison and $w+3(R-1)\le M+2b$ at the last. Add the first inequality to five times the second and use the new bound.

```math
6M\ge15R-15+2K,\qquad R\ge4\quad\Longrightarrow\quad M\ge\lfloor5R/2\rfloor+1 .
```

These estimates leave infinite repetition at a fixed depth open. They make the [earlier ceiling](decimal-ceiling.md) more restrictive for large initial gaps. For instance, at $w=160$, $a=71$ and $R\ge4$, the peak cannot exceed 80 pairs.

## 2. The finite range near the minimum

Introduce the initial gap at depth $a$, the range of depths, and the amount by which the starting width exceeds twice the peak. The last quantity may be negative.

```math
r=w-2a,\qquad \Delta=b-a,\qquad z=w-2b,\qquad E=3w-5b-a=3r-5\Delta=\Delta+3z .
```

For a single comparison $2a\le w$ suffices. Suppose $\Delta\le5$. A violation at two rounds would have $r\le9$, one at three rounds $r\le10$, and one at four or more rounds $r\le10$. If $\Delta\ge6$ and $z\ge0$, the only further possibilities for a violation have $z=0$ and $\Delta=6,7$, giving $r=12,14$.

Shorten every comparison to $a$. Use the [fixed-depth enumeration](decimal-fixed.md) at this depth. Rotating depth and phase preserves the entire middle calculation. On each retained profile read the maximum number of extra matching pairs at every comparison. In the first comparison the initial pairs can copy the splits of the image as far as their sums match. All later terms are fixed by the initial sums alone.

For each profile and each eligible stopping round, let $u$ be the largest extra depth so far. It suffices to test $3r-5u$. Test two rounds through gap 9, three through 10, and every prefix of four or more rounds through gap 14. All 406,975 retained profiles end before the twelve-round guard. Two implementations must agree on the extra depths at every comparison, including those after round four.

## 3. A cost for moving the cut

It remains to treat $\Delta\ge6$ and $w<2b$. We show $E\ge8$ regardless of the number of comparisons. Assume $E\le7$. Choose a comparison at depth $b$ from step $U$ to $T=U+12$. Since the input is too short for that comparison, $U\ge12$. At every individual step $s$ write $g_s$ for the cumulative increase in width and $D_s$ for the [regular depth](decimal-ceiling.md), the number of leading opposite sums agreeing with the reference at the current phase.

The last seven pairs of the exterior can deviate. After requiring one possible next position, the maximum loss of regular depth is six. Consequently the comparison at $b$ has regular sums through $a$. This is true at **every round boundary** because the first $a$ sums are preserved. Of the 1,134 possible rows at depth $a$, exactly 91 have regular endpoint sums. Their worst losses during a round are 0, 1 and 2 for 36, 52 and 3 rows respectively. Thus throughout the interval

```math
n=a-2,\qquad D_s\ge n,\qquad D_0\ge n+2 .
```

Cut after $d\ge34$ regular pairs and store the next nine sums. A vertex also stores the phase $i$ modulo four and $(d-34+3\lfloor i/4\rfloor)\bmod9$, using the full phase modulo twelve in the second expression. At a time step the input sum $q$ and output high and low digits $y,x$ give new sum $y+x$. With the fixed-depth offsets the inner offsets satisfy

```math
x=(q+B)\bmod10,\quad B'=\lfloor(q+B)/10\rfloor,\quad A'=q+10A-10^e y,\quad -1\le A'<10^e .
```

Keep both possible carries beyond the ninth pair. Take all predecessors in time of the 36 fully regular vertices. There are **5,016,142 vertices and 6,788,310 arcs**. At time $T$ the possible nine-sum vectors at cuts $b-10,b-11,\ldots,b-15$ form nested sets of sizes 300, 188, 124, 79, 51 and 36, all in this graph. Further out, all nine sums are regular. Thus a fixed cut at most $b-10$ that stays regular until $T$ is covered whenever there is room for nine extra pairs.

Call a vertex bad if its first stored sum disagrees with the reference. A second kind of move shifts the cut one pair inward at the same instant. The removed sum must be regular. The appended sum may be arbitrary. Each new vertex has a unique outer projection. Assign labels $F,G$ in the integers extended by $-\infty$. The second label requires a shift as the first move. For time arcs $v\to u$ and shifts $v\Rightarrow u$ the checked inequalities are

```math
\begin{aligned}
F(v)&\ge0 &&(v\text{ bad}),\\
F(v)&\ge F(u)+3e &&(v\to u),\\
F(v)&\ge G(u)+3e &&(v\to u,\ v\text{ bad}),\\
G(v)&\ge\max(F(u),G(u))-1 &&(v\Rightarrow u).
\end{aligned}
```

The maximum of either label is 8, or 7 if the first two stored sums are regular. In particular, whenever $t\le T$ and $d=D_t\le D_s$ for all $t\le s\le T$,

```math
d\le b-10,\qquad w+g_t\ge2d+21\quad\Longrightarrow\quad 3g_t+n\le d+7 .
```

To see this, use $u_s=\min_{s\le j\le t}D_j$ up to time $t$. From $s$ take a time step at cut $u_s$, then shift to $u_{s+1}$. A strict increase implies $D_s=u_s$, so that the time step begins at a bad vertex. At $t$ the vertex is bad because there is room to test another pair. Working backwards gives

```math
3(g_t-g_s)-(d-u_s)\le F(v_s)\le8 .
```

This induction also justifies the space used. If the inequality holds at $s$, then $w+g_{s-1}\ge2u_s+18$ when $s>0$, since at most one digit was gained. The preceding arc and all intermediate shifts fit. Every cut used has a fixed-cut continuation to $T$ by the minimum condition. At step zero start at $n$ and shift to $u_0$ if necessary. The improved initial label 7 gives the claim.

## 4. Where the width passes twice the peak depth

At width $2b+j$ we claim that

```math
D_s\ge b-10-3\max(0,2-j) .
```

Otherwise take the **last** violation $t$. The right side never decreases, so the future-minimum condition of Section 3 holds. A violation gives $d\le b-11-3\max(0,2-j)$ and $w+g_t\ge2d+21$. Substituting $3g_t=\Delta+3j-E$ into the cost bound gives $E\ge8$, a contradiction.

Use this lower bound as a cut. Undoing a width gain moves it outwards by three pairs below width $2b+2$. Prepend the three reference sums to the later middle before solving the single-step equations backwards. At every step take all possible input sums, including the exact rule for an empty center or a single digit. Recheck every predecessor by forward addition.

If the comparison at $b$ starts at width $2b$ or $2b+1$, the [single-round classification](decimal-halves.md) leaves one or 38 possibilities respectively. None can be traced back one or eleven steps, respectively. This excludes both cases since $U\ge12$.

Otherwise take the first time $p$ with width $2b+2$. It follows a growth step, so its phase is zero modulo four. From here to $T$ the fixed cut $b-10$ is available. Its middle at $p$ has 22 digits. There are 720,924 graph vertices in this phase. The two further sums have 19 choices each, giving **260,253,564 trials**. Follow each by exact addition until the cut fails or its first ten sums agree twelve steps apart. A peak comparison would require such an agreement.

Exactly **2,523** profiles repeat, all by step 32 from the crossing. All other trials fail by step 123. Tracing the successful middles back one step at a time gives the following counts, beginning at the crossing.

```math
\begin{aligned}
&2523,45496,16172,11601,7086,12640,5666,\\
&4745,2890,38400,12800,7727,3250,0 .
\end{aligned}
```

Thus $p\le12$. If $w\le2b-2$, four gains are needed, taking at least thirteen steps. Only $w=2b-1$ remains. This forces $\Delta\le10$ and $9\le p\le12$. At time zero the cut is $b-19$, leaving 37 digits. Keep the cut fixed. At every round boundary its first nine sums must agree with the reference, since $a\ge b-10$. For the four possible values of $p$, exactly 192, 80, 42 and 18 profiles pass this initial condition. All fail by the sixth round without any comparison at depth $b$ beginning at step twelve or later. This completes the contradiction.

## 5. Reproduction and proof scope

```sh
xmake -b decimal_filter
xmake -b decimal_fixed
xmake -b decimal_peaks
xmake -b audit_decimal_peaks
python3 -I -B scripts/decimal_peaks.py --keep build/peaks
python3 -I -B scripts/decimal_peaks.py --read build/peaks --lean
python3 -B -m unittest tests.test_decimal_peaks
```

The [first solver](../scripts/decimal_peaks.cpp) builds predecessors from the regular vertices, uses a queue for the label inequalities and replays middles digit by digit. The [second solver](../scripts/audit_decimal_peaks.cpp) builds one column at a time from the 300 targets, relaxes labels by full passes and uses whole integers followed by strings. They agree on graph sizes, maxima, all duration counts and all repeated profiles. [Python](../scripts/decimal_peaks.py) reconstructs the targets, checks every retained trial, compares short inputs with an independent column addition and builds the reverse trees.

[Lean](../formal/DecimalPeaks.lean) proves the cost induction, simultaneous lower bound on regular depth, crossing argument and final inequalities under explicit hypotheses for the finite tests. The [five equality cases](../formal/DecimalPeakExamples.lean) are unconditional and include the exact maximum depths at each comparison. [Two checkers](../results/decimal_peaks_lean.json) replay 3,748 declarations. The graph construction and finite enumerations are outside Lean.
