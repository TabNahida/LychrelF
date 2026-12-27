# Four carry states for the alternating count

**English** · [简体中文](strip-states.zh-CN.md) · [Topic index](topics.md)

This proves the [count for period two](strip-alternating.md). Take $b\ge4$, with low word $(x,z)$ in ascending order. The carries at column $i$ form state $p_i=2c_i+d_i$, where $c_i$ enters the low column and $d_i$ exits the high column.

```math
0\le X_i+b c_{i+1}-c_i=Y_i+b d_i-d_{i+1}\le 2b-2.
```

## 1. Four shared letters

For $v\ge5$, the first four high digits occur twice in a match of length $v+4$. At distance $v$ the low phase flips. Let $C_i=c_i-c_{i+v}$ and $D_i=d_i-d_{i+v}$. Subtract the two column equations.

```math
C_i-D_{i+1}+b(D_i-C_{i+1})=(-1)^i(x-z),\qquad 0\le i<4.
```

Each difference lies in $\lbrace-1,0,1\rbrace$. The coefficient of $b$ must be $-1,0$ or $1$. Splitting on these three values in each equation leaves just two lists of $(C_i,D_i)$ for $0\le i\le4$ by [fourDiff](../formal/AltShared.lean).

```math
\begin{aligned}
z=x+1\quad &(-1,1),(1,0),(0,0),(0,1),(1,-1),\\
b=4,\ z=x+2\quad &(1,0),(1,-1),(-1,-1),(-1,1),(0,1).
\end{aligned}
```

Substitute the possible carry bits in the original equation. The table gives every solution. In a row with two interior digits, all four displayed prefixes work. The state pair is the start and end of the free part, at positions 4 and $v$.

| Low pair | High prefix | $(p_0,p_{v+4})$ | $(p_4,p_v)$ |
| --- | --- | --- | --- |
| $x=0,\ z=1$ | $xxzz$ | $(1,1)$ | $(2,2)$ |
| $0<x,\ z=x+1<b-1$ | $xxzz,\ zzxx,\ xzzx,\ zxxz$ | $(1,1)$ | $(2,2)$ |
| $x=b-2,\ z=b-1$ | $zzxx$ | $(1,1)$ | $(2,2)$ |
| $b=4,\ (0,2)$ | `3113` | $(2,2)$ | $(3,0)$ |
| $b=4,\ (1,3)$ | `0220` | $(3,0)$ | $(1,1)$ |

## 2. Count the remaining positions

Let $A_a$ be the zero-one matrix for transitions $p\to q$ at low digit $a$. Normally $\lfloor q/2\rfloor=p\bmod 2$. If $a=0$ and $p\ge2$, or $a=b-1$ and $p<2$, replace that rule by $q=p$. Every allowed edge fixes a high digit. With the starting state fixed, distinct outgoing edges have distinct high digits.

For $v=2t+5$ the remaining $2t+1$ low digits are $x,z,\ldots,x$. Fix $q=p_v$ and compute $F_t=(A_xA_z)^t A_x e_q$. In each row above take component $p_4$. The first two columns below give that component. For $t=2$ the entire vector is listed in order 0 through 3. Multiplication by $A_xA_z$ scales this vector by the final factor, so the calculation continues by induction.

| $t=0$ | $t=1$ | $F_2$ | Factor |
| ---: | ---: | --- | ---: |
| 1 | 1 | $(6,6,4,2)$ | 3 |
| 0 | 2 | $(8,8,8,8)$ | 4 |
| 0 | 1 | $(3,6,3,6)$ | 3 |
| 0 | 0 | $(3,3,2,1)$ | 3 |
| 0 | 2 | $(3,6,3,6)$ | 3 |

The second row has multiplicity $4(b-3)$. Add the two exceptional rows only in base four. Double for complements. No high word can have a smaller period, since a smaller odd divisor $w$ would imply $v+4\le w+4$ by the [upper bound](../formal/FareyWide.lean). See [matrix entries](../formal/AltMatrix.lean), [scaling](../formal/AltWeights.lean) and the [disjoint count](../formal/AltTotal.lean).

## 3. The short period

For $b=4,\ v=3$, the two copies of the prefix overlap and the transition $p_3\to p_4$ must read low digit $z$. This rules out $2\to2$ and $0\to3$, leaving the last row. For $b\ge5,\ v=3$ there are just two repeated letters. Write the difference equations in order of low digits $x$ then $z$ in both comparisons. Their common value $x-z$ is one of $-2,-1,1-b,2-b$. Replacing $b$ by 5 in these two expressions preserves equality and sign. The [finite check](../formal/AltFive.lean) leaves eleven possible sequences of six boundary states before digit bounds. Substituting the digits gives the [three-letter list](../formal/AltRows.lean).
