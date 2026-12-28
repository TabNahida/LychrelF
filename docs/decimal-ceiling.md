# A ceiling on recurring decimal depth

**English** · [简体中文](decimal-ceiling.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Can the ends keep returning every twelve additions, with occasional matches of arbitrarily many digits? **No.** If every comparison reaches at least 71 pairs, the depths on any one such infinite orbit would have to stay bounded. This leaves the question of an infinite sequence at fixed depth open.

## 1. Two kinds of depth

Use ordinary decimal reverse-and-add, continuing through palindromes. At a comparison the earlier and later words, twelve steps apart, agree on their first and last $d$ digits, or just the $d$ opposite digit sums. Use nonoverlapping pairs. The [exterior classification](decimal-tracking.md) gives two types once $d\ge71$. Consecutive comparisons keep the same type and phase. The [neutral type](decimal-lifetime.md) can last only finitely many rounds at any fixed starting width.

For the other type take any number of consecutive comparisons, each to a depth of at least 71. Write $w$ for the starting width, $a$ and $b$ for the smallest and largest depths chosen. Then

```math
a+b\le w+8 .
```

This is a bound even for a single exceptional peak, wherever it occurs. The largest unchecked gap $M$ in $R$ comparisons satisfies $2M\ge 3R-19$. Indeed $w-2a\le M$ at the shallowest comparison and $w+3(R-1)-2b\le M$ at the last. The former [gap estimate](decimal-tracking.md) is stronger for small $R$.

For $R\ge4$, the [sharp bound](decimal-peaks.md) for this type is $5b+a+8\le3w$. In particular $6M\ge15R+1$.

To prove $a+b\le w+8$, measure something at **every step**. At phase $i$ use the [twelve rows](../scripts/decimal_halves.py) $(h_i,u_i,v_i,l_i)$. From the high end read $h_i$ followed by copies of $u_i$. From the low end read $l_i$ backwards, then copies of $v_i$ backwards. These give reference sums $q(d,i)$ at zero-based pair indices $d$. The first 34 pairs lead into a nine-pair cycle. Phase advances by one at each addition, modulo twelve. The width increases exactly at phases $3,7,11$.

Write $D_t$ for the longest initial string of sums matching this reference at time $t$, capped at half the width, rounded down. Call this the **regular depth**. Suppose that throughout steps $0,\ldots,T$ the phases and width increases follow this schedule, $D_t\ge n\ge37$ and $w\ge2n+9$. The sharp inequality is

```math
n+D_T+4\le w .
```

At phase 3 this 151-digit number has regular depth 71. After just one addition, all 76 pairs in its 152-digit image agree with the reference. Thus $71+76+4=151$. This tests the regular-depth estimate alone.

```text
5233469886015940932929797469523202292418202292418202292418202292418202294813000033027042933027042933027042933027042933023258647079293390385107880633325
```

To pass from regular to comparison depth, use the last seven pairs of the [exterior graph](../scripts/decimal_tracking.py). Depths 71, 72 and 73 cover the rest by shifting depth by three and phase by minus four. For each of 2,856 paths with a starting phase, require that one further inner pair could evolve for one round, allowing also an empty middle or a single digit. This is the [thirty-state test](../scripts/decimal_exterior.py). Of the 1,134 survivors the numbers losing 0 through 6 reference pairs at their worst instant are as follows.

```math
(36,182,237,189,203,226,61).
```

Thus $n=a-6$ is valid throughout, with room to spare since $w\ge2a$. Stop at a word in a deepest comparison, where $D_T\ge b-6$. The sharp inequality gives $a+b\le w+8$. No optimality is asserted for this last constant.

## 2. A local implication with seven pairs

Cut after $d\ge34$ regular pairs, leaving $s$ digits $X$. Write $X^{\ast}$ for reversal in that width. The exterior fixes the offsets $A,B$. With ordinary steps O, growing steps H and growing steps that also advance the cut by one pair L, put $(h,l)=(0,0),(1,0),(0,1)$ respectively. The new middle $Y$ of width $s+h-l$ satisfies

```math
10^lY=X+X^{\ast}+A10^s+B .
```

In the stationary case let $P,Q$ be the old high and low blocks and $P',Q'$ the new ones, all of length $d$. Then $A=P+Q^{\ast}-10^hP'$ and $10^d B=P^{\ast}+Q-Q'$. For L first use H, then subtract the extra output digits from $A,B$ respectively. Knowing the reference sums through the **later** cut in both words suffices. The low output digits are determined from the input sums by carrying from the right. The output sums then fix the high digits.

In the next column let $q$ be the input sum and $y,x$ the output digits, high and low. The new sum is $y+x$. The offsets for the remaining interior obey

```math
A'=q+10A-10^h y,\quad 10B'=q+B-10^l x,\quad -1\le A'<10^h,\quad 1-10^l\le B'\le1 .
```

These ranges follow by division at the low end and the two possible carries at the high end. Track seven such sums beyond the cut. Leave the final offsets open. Store the phase modulo four and the offset from depth 34 modulo nine, adding three to the offset on growth and one more on L. This uses $q(d,i+4)=q(d+3,i)$ and the identical rule for offsets.

Keep all vertices that can reach one of the 36 fully regular vertices, by any sequence of allowed steps. There are 820,076 vertices and 1,464,378 arcs. From this set take a step L, then zero to three steps O. Repeat. Count the remaining vertices and those whose very next pair is wrong.

| Advances | Vertices | Wrong first sum |
|---:|---:|---:|
| 0 | 820,076 | 431,475 |
| 1 | 54,277 | 13,712 |
| 2 | 38,385 | 4,236 |
| 3 | 33,166 | 0 |

Hence three consecutive increases that all advance the cut force one more regular sum at the end of this segment, provided the path can still reach seven regular sums. The last increase may be followed by ordinary steps.

## 3. From seven pairs to arbitrary depth

Let $g_t$ count increases through time $t$. Under the hypotheses of the sharp bound, for $0\le t\le T$ we have

```math
n+g_t\ge m+3,\quad w+g_t\ge2m+14,\quad D_T\ge m+7\quad\Longrightarrow\quad D_t\ge m+1 .
```

Induct strongly on $m$, simultaneously for all $t$. For $m<n$ the conclusion holds already. Otherwise start just before the last three increases up to $t$. At each earlier time $s$ in this segment use cut $d_s=m-(g_t-g_s)$, then keep the cut at $m$ through $T$. There are always at least 14 interior digits, since moving backwards across an increase removes one digit and releases a pair. Also $d_s\ge34$.

While $g_s<g_t$, the induction hypothesis at $d_s$ gives $D_s\ge d_s+1$, enough even for L. From $g_s=g_t$ onwards applying the hypothesis for $m$ reduced to $m-1$ gives $D_s\ge m$. All three inequalities needed at these smaller indices follow directly by substitution. At $T$ seven extra sums agree. The local calculation therefore gives $D_t\ge m+1$.

Now put $u=w-n$ and suppose $D_T\ge u-3$. The width bound gives $g_T\ge w-2n-6$. Choose $p$ just before the increase from $g_p=w-2n-9$. At this phase, 3 modulo 4, cut at $d=u-11$. The width is $2d+13$. From $p$ onwards apply the implication above with $m=d-1,d,d+1$ in turn. This forces

```math
D_s\ge d\quad(s\ge p),\qquad D_s\ge d+1\quad(s\ge p+1),\qquad D_s\ge d+2\quad(s\ge p+9)
```

up to and including $T$. At least three increases are available. At $T$ we need $D_T\ge d+8$. It remains to rule this out from a thirteen-digit middle.

Of the nine cut residues and 19 possible first sums, only 17 combinations can give the required first output sum, even allowing both carries. Exhaust the other five sums and ten center digits. Of $17\cdot19^5\cdot10=420{,}936{,}830$ profiles, 4,965,863 last through step nine. Continue until a required pair fails. None gains the other six pairs before failure. The longest survival is 55 additions, attained by 80 profiles. The program raises an error if the allocated horizon is exhausted. This proves the sharp bound.

## 4. How much can the depth fluctuate?

Consider a hypothetical infinite sequence of successful comparisons. Using $n=a-6$ for the minimum comparison depth $a$ gives a common bound on $D_t$ at **every** time. Let $m$ be the smallest regular depth seen infinitely often. Eventually the following restrictions hold.

| $m$ modulo 3 | Extra pairs read | Vertices | Arcs | First sum wrong | Eventual restriction |
|---:|---:|---:|---:|---:|---|
| 1 | 6 | 5,420 | 7,352 | 0 | Impossible |
| 2 | 7 | 43,819 | 59,188 | 4,788 | $m\le D_t\le m+3$ |
| 0 | 6 | 18,696 | 24,873 | 10,999 | $m\le D_t\le m+1$ |

Keep the cut fixed at $m$ once no shallower regular depth occurs and the middle has room for the extra pairs. Use O and H only. After adjoining each new sum to the graph, repeatedly delete vertices with no successor or no predecessor. A ray survives after discarding a finite initial segment, since a vertex occurring arbitrarily late has predecessors arbitrarily far back.

At each remaining vertex take the number of consecutive correct extra sums. Replace this number by the maximum of itself and its successors' values until stable. At a vertex whose first sum is wrong this gives a bound on **all** subsequent regular depths, since the maximum obtained is strictly smaller than the number of pairs tracked. Such vertices must occur arbitrarily late by the definition of $m$. The graph allows extra paths, so existence of an infinite decimal orbit does not follow.

## 5. Reproduction and proof scope

```sh
xmake -b decimal_ceiling
python3 -I -B scripts/decimal_ceiling.py --lean
python3 -B -m unittest tests.test_decimal_ceiling
```

[C++](../scripts/decimal_ceiling.cpp) starts at the 36 target vectors, generates predecessors directly and tests the thirteen-digit middle with two changes of cut. [Python](../scripts/decimal_ceiling.py) extends the graph one sum at a time. For the middle it keeps the original cut, works backwards from the first nine constraints using five pairs and one open sum, then runs all 5,124,910 retained profiles by integer arithmetic. Both computations give the same graph counts and every entry of the duration histogram. The [results](../results/decimal_ceiling.json) also record the departure and fluctuation calculations.

[Lean](../formal/DecimalCeiling.lean) proves the induction, crossing argument and bounds under explicit hypotheses for the local implication and terminal test. The [151-digit example](../formal/DecimalCeilingExample.lean) is unconditional. [Two checkers](../results/decimal_ceiling_lean.json) replay 2,906 declarations. The finite graph calculations, enumeration and fluctuating-depth argument remain outside Lean.
