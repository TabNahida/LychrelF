# The exact number of non-root parents at a fixed decimal width

**English** · [简体中文](decimal-parents.zh-CN.md) · [Topic index](topics.md)

Fix a positive $n$-digit decimal target $N$. Write $T$ for reverse-and-add. How many **different positive integers** $y$ satisfy $T(y)=N$ and $T(x)=y$ for at least one positive integer $x$? Both earlier widths are free. For instance, 110 and 92 both lead to 121 and then to 242. This gives one non-root parent of 242.

**Maximum over all such targets.** Put $F_0=0$, $F_1=1$ and use the Fibonacci recurrence. The correction $e(r)$ is 1 when $r\ge4$ and $r\equiv1\pmod 3$, and 0 otherwise.

```math
\begin{aligned}
J(1)=J(2)&=1,\\
J(2r)&=F_{r-1}+2^{r-2} &&(r\ge2),\\
J(2r+1)&=\lceil F_{r+1}/2\rceil+2^{r-1}-e(r) &&(r\ge1).
\end{aligned}
```

The same maximum holds if only the width of $y$ is fixed at $n$ and the width of $N$ is free. Both maxima can be attained with $y$ and $N$ both having $n$ digits. See [the two integer theorems](../formal/DecimalTotal.lean) and [the intermediate-width version](../formal/DecimalIntegerParents.lean).

| Digits | Example target | From $x$ as long as $y$ | From shorter $x$ | Distinct $y$ |
|---:|---:|---:|---:|---:|
| 3 | 484 | 1 | 1 | 2 |
| 4 | 5995 | 1 | 1 | 2 |
| 9 | 599989995 | 2 | 8 | 10 |
| 20 | 59999999999999999995 | 34 | 256 | 290 |
| 21 | 599999999989999999995 | 44 | 512 | 556 |

The columns are disjoint for these examples. In general their intersection has to be subtracted. At width 9 the two separate bounds add up to 11, yet at most 10 can occur together.

## How a shorter input branches

First fix the width $m$ of $y$. The output determines all opposite digit sums $q_i$ of $y$ and its central digit if present. For equally long $x$ and $y$ the [four carry states](decimal-ancestry.md) give the Fibonacci bound $M(m)$. Consider an $x$ of length $m-1$. Its sum with its reverse starts with an extra 1. Keep the exposed high digit $a$ of $y$ and the outgoing high carry $H$ and incoming low carry $C$ in this addition. The initial state is $(1,1,0)$.

For $q=q_i$ the low digit $b=q-a$ is fixed. A pair in $x$ with sum $u$ reveals the next high digit $a'$ and the next state $(a',h,c)$ by

```math
u+h=10H+a',\qquad u+C=10c+b.
```

For given $h$ there is at most one choice. Changing $c$ would change $a'$ by 10. At odd width $m=2r+1$ the final pair and center are determined, so at most $2^{r-1}$ different words occur.

At even width $m=2r\ge4$ the last **two** pairs have at most one completion. Put $q_r$ for the innermost sum. The central digit $z$ in $x$ satisfies $2z+c=10h+q_r-a'$. Two choices of $h$ would require opposite parities of $c$. The two $a'$ would differ by 11 or 9. Only 0 and 9 could work, forcing $q_r=9$. But the branch with $a'=9$ has $(h,c)=(0,1)$ and would require $2z+1=0$. Thus the bound is $2^{r-2}$. See [the final columns](../formal/DecimalRise.lean).

## Why one is sometimes lost

At odd width, equality in the shorter bound requires both choices of $h$ at all levels before the last. Follow $h=1-H$ until the last, where the carries meet at $h=c$. Either condition forces $c=H$ by the digit bounds. Then $a'+c+C+a=q+h+H$. Summing modulo two shows that the center of $y$ has the parity of the sum of all $q_i$.

For $r\ge4$, attaining the equally long bound [requires all sums to be odd](../formal/DecimalNoEven.lean). In the four-state bound a single even sum leaves a total of $F_r$ and a difference of at most two between the central counts. Two or more even sums leave at most $F_{r-1}$ in total. Neither reaches $M(2r+1)$. So the required central parity for simultaneous equality is $r\bmod 2$.

For odd sums only, the two differences $(A-B,C-D)$ in the four-state bound start at $(1,0)$ and evolve by $(v,w)\mapsto(-w,v+w)$. The difference between the counts for even and odd centers is $v+w$. Its values for $r=0,1,\ldots,5$ are $1,1,0,-1,-1,0$ and repeat. Thus the forced parity selects the smaller count exactly at $r\equiv1\pmod 3$. This proves the [correction](../formal/DecimalJointUpper.lean) for $r\ge4$.

## Attainment and the two lengths of a parent

For $n=1,2,3$ take $N=4,22,484$. For $n\ge4$ put $r=\lfloor n/2\rfloor$. Write down 5, then $r-1$ nines, then a central digit $4+(r\bmod2)$ if $n$ is odd, then $r$ zeros. Apply $T$ once to obtain $N$. All intermediate words with sums $5,9,\ldots,9$ and this center give the same $n$-digit target.

For equally long inputs all allowed transitions in the four-state bound occur. The first pair of $y$ is $(3,2)$. Shorter inputs give words starting in 1 instead. To realize every free choice let $p=a+C-H$, initially zero. At a sum $q$ set $p'=q-p$, so the new values alternate between 5 and 4. Take

```math
c=H,\qquad u=p'+9H,\qquad a'=p'+h-H.
```

Both bits give legal digits. For odd $n$ take $h=H$ at the last pair to obtain the chosen center. For even $n$ take $h=5-p'$ at the penultimate pair and use central digit $2+5h$ in $x$. This gives the full shorter count without overlap. See [the construction](../formal/DecimalJointLower.lean).

Finally $y$ can have $n$ or $n-1$ digits. If both occur then $n\ge3$. The longer word must have outer sum 1 since the shorter one gives a result below $2\cdot10^{n-1}$. It starts in 1 and ends in 0, so only a shorter $x$ can produce it. The shorter word has outer sum 11 by the units digit and the extra carry. It starts at 2 or more, so only an equally long $x$ can produce it. The [length split](../formal/DecimalLengthSplit.lean) now gives

```math
M(n-1)+2^{\lfloor(n-3)/2\rfloor}\le J(n).
```

For just one width the fixed-width bound suffices since $J$ is nondecreasing. At width two, equally long inputs require an even sum and shorter ones an odd sum, so they cannot both contribute at that width.

## Reproduce the counts

For each possible width of $y$ the [C++ counter](../scripts/decimal_parents.cpp) prints four counts. These cover an equally long $x$, a shorter $x$, their intersection and their union. The shorter calculation follows the unique possible equally long carry state in parallel to measure the intersection. The [Python check](../scripts/decimal_parents.py) evaluates the two additions directly for all targets through 999,999 and checks [larger witnesses](../results/decimal_parents.json) up to 1,000 digits. The [kernel report](../results/decimal_parents_lean.json) covers the general maximum.

```sh
xmake -b decimal_parents
python3 scripts/decimal_parents.py --target 242
python3 scripts/decimal_parents.py --long --formal
python3 -m unittest tests.test_decimal_parents
```
