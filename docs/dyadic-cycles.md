# Proof of the two-pair growth thresholds

**English** · [简体中文](dyadic-cycles.zh-CN.md) · [Topic index](topics.md)

Use the notation $L,P,d,A$ of the [growth theorem](dyadic-rates.md). Here $P=2^L$, $L\ge7$, $d=P-b$. We give both the waiting-time estimates and the explicit cycles that prevent improving the two thresholds using only two pairs.

## 1. A gap between increases

At a reset $x=(s,q)$, we have $q\lt b+s$. After $t$ additions without an increase, let the sums be $(S,Q)$. One more addition increases the length and gives $y=(c,u)$. Each quiet step doubles the first sum and appends a bit. By [column addition](../formal/DyadicGap.lean),

```math
s2^t\le S<(s+1)2^t,\qquad S<2b,\qquad
c=\begin{cases}b&S=b-1,\\S+1-b&S\ge b.\end{cases}
```

Suppose $(s+1)2^t=P$, $t\ge1$ and $S\ge P-2^{t-1}$. The first bit must be one. If $q\ge b$, the reset condition puts the new second sum below the first, forcing all remaining bits to zero. Then $S=P-2^{t-1}$ and $Q+1\le s2^t$. Otherwise $q=b-1$. As long as ones are appended, this second sum stays fixed. A zero raises it to $2b-2$, forcing every subsequent bit to one. Thus either $S=P-1$, or for some $i\ge0$

```math
S+1=P-2^i,\qquad 2^i+1\le2b-Q\le2^{i+1}.
```

The second estimate follows by doubling the deficit $2b-Q$ at each remaining step and possibly subtracting one. It distinguishes two resets that have the same $c$ but different $u$.

## 2. Integer weights

For $4\le d\le P/4$ and $d\ne P/8+3$, use $F=2f$. Read the following conditions in order and use the **first** matching row.

| $f$ | Condition |
|---:|---|
| 3 | $s\ge16$ |
| 2 | $s\ge8$, or $s\ge5$ and $d\le6$ |
| 1 | $s\ge4$, or $s=2$, or $s=3$ and $d\lt P/8$ |
| 1 | $s=1$, $q+1\lt b$ and either $d\ge15$ or $2q\ge b$ |
| 0 | Otherwise |

We need $t+1+f(x)\le L-1+f(y)$. If $S\ge P$, then $c\ge d+1$ gives $f(y)\ge2$. If $t=L$, then $s=1$. In this case $f(x)=1$ forces $c\ge16$, directly when $d\ge15$ and otherwise because the first two appended bits are 01 and $S\ge5P/4$.

The delicate case is $b\le S\lt P$. For $t=L-1$ we only need to check $s=1$. For $t=L-2$ the only remaining case is $s=3$ with $d\lt P/8$, and for $t=L-3$ it is $s=7$ with $d\le6$. In each of these cases Section 1 applies. At the midpoint only $d=P/4$, $s=1$ needs attention. Then $c=1$, $u=Q+1\le P/2$. In the missing-bit case $c=d-2^i$. If $c=1$, the deficit bounds give $u=Q+2-b$, $u+1\lt b$ and either $d\ge15$ or $2u\ge b$. If $c=3$ and $d\ge P/8$, then $2^i=d-3$ must be $P/8$, the excluded distance. In all remaining cases $f(y)\ge1$. Shorter gaps follow from the size bounds. [Lean checks the cases.](../formal/DyadicGain.lean)

For the [two half-step cases](../formal/DyadicHalf.lean) use $2(t+1)+F(x)\le2L-1+F(y)$. When $d=P/8+3$ set $F=0,1,3$ on $s=1$, $2\le s\le3$, $s\ge4$ respectively. When $d=2$, set $F=5,4,3$ on $s\ge8$, $6\le s\le7$, $3\le s\le5$. For smaller sums use 2 if $s=2$ or $q=b$, and 0 otherwise. The key special reset at $d=2$, $c=1$ has $2^i=1$, hence $Q=2b-2$ and $u=b$. In the ordinary $A=L$ case use $F=2$ for $s\ge2$ and 0 otherwise.

## 3. Closing the sharp cycles

Put $M=P/2$. Let $[h]_k$ denote exactly $k$ binary digits, with leading zeros. In the table, juxtaposition concatenates bits, $1^j$ means a run of ones and every bit is an **incoming carry** at the high copy of the second pair. The last bit of each word gives an increase. In the last two rows use the two words in succession.

| Condition | Start | First word | Second word |
|---|---|---|---|
| $b=M$ | $(1,0)$ | $[M-1]_{L-1}0$ | — |
| $M\lt b\lt 3P/4$ | $(1,q)$ | $[h]_{L-1}0$ | — |
| $d=1$ | $(2,1)$ | $[M-2]_{L-1}0$ | — |
| $d=3$ | $(1,b-1)$ | $1^{L-3}010$ | — |
| $d=2$ | $(2,1)$ | $[M-6]_{L-1}0$ | $1^{L-2}0$ |
| $d=P/8+3$ | $(1,b-1)$ | $10[P/32-4]_{L-3}0$ | $10\,1^{L-6}010$ |

In the second row, divide $2b(b-M)-1$ by $M-1$ to obtain quotient $q$ and remainder $h$. Then $1\le q\lt b$. The first $L-1$ additions take $(1,q)$ to $(b,q-1)$, and the final addition restores $(1,q)$. In the last row the first word ends at $(3,3(b-1)/4)$. The next two additions reach $(13,b-1)$, from which the remaining bits return to $(1,b-1)$.

The [rectangle lemma](../formal/DyadicEdges.lean) checks an entire quiet segment at once. For $t$ quiet steps with incoming word $H$ and outer carry word $D$, both in $[0,2^t)$, the following conditions suffice for a legal path from $(s,q)$ to $(S,Q)$ with $s\gt0$.

```math
S=2^ts+D,\quad Q+2bD=2^tq+H,\quad S+1<2b,\quad Q+2^t<2b.
```

Peel the last bit off each word and solve for the preceding sums. The last inequality remains true with one fewer bit, so induction applies. A separate lemma handles the constant second sum $b-1$. The [formal constructions](../formal/DyadicCycles.lean) and the [digit-block verifier](../scripts/dyadic_rates.py) use these two descriptions independently.
