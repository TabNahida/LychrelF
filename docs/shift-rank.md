# Fibonacci counts and sharp ranks for the three shift families

**English** · [简体中文](shift-rank.zh-CN.md) · [Topic index](topics.md)

Use the [three families](shift-languages.md) with fixed delay $p$, $m=2^{p-1}$ and base $b=cm(2m+1)/2-1$. Let $a_D$ count their $D$-digit solutions, with $a_0=0$. The indicator tensor of this set has entries 0 and 1. Across **any field**, the rank at a middle cut in ordinary digit order is exactly $a_D$. Reading one high and one low digit together gives a bounded rank instead.

## A closed form for the seven-digit family

For $c=3$ and $p\ne3$, let $F_k$ be Fibonacci numbers starting with $0,1$, and let $L_k=2F_{k+1}-F_k$ be Lucas numbers. For $k\ge1$ use zero-based indices in the two correction lists.

```math
\begin{aligned}
2a_{2k}&=F_{k-1}+\alpha_{k\bmod 6},&
\alpha&=(1,0,-1,-1,0,1),\\
5a_{2k+1}&=L_k+\beta_{k\bmod 4},&
\beta&=(3,-1,-3,1).
\end{aligned}
```

Equivalently, the even and odd counts have the following generating functions. In base 53 the first difference is at $D=17$, with 11 solutions in place of 10.

```math
\begin{aligned}
\sum_{k\ge0}a_{2k}z^k&=\frac{z^4}{(1-z-z^2)(1-z+z^2)},\\
\sum_{k\ge0}a_{2k+1}z^k&=\frac{z^3(1+z)}{(1-z-z^2)(1+z^2)}.
\end{aligned}
```

For the other two families, write $G_c(z)=\sum_{D\ge0}a_D z^D$. The [data file](../results/shift_languages.json) also gives the longer rational function for base 53. Its denominator is stored as a coefficient list in $z^2$.

```math
\begin{aligned}
G_1(z)&=\frac{z^5+z^6-z^7+z^{11}+z^{13}+z^{14}-z^{18}-z^{19}}
{(1-z^2-z^6)(1+z^8-z^{12})},\\
G_{m+3}(z)&=\frac{z^{12}+z^{13}}{1-z^2-z^{12}}.
\end{aligned}
```

## Why a finite computation proves the formulas

Read the ordered pair of input digits on each edge of the cut graph. Collect all states reachable with the same letters into a subset. A subset can close immediately in even width if it contains a reflection-fixed state. In odd width, label the closure with the central digit from an edge to a reflected state. Refine the subsets into classes by their two closure options and the destination class of every labeled transition until the partition stops changing. Equivalent subsets now have identical continuations by induction on the remaining length.

Let $M_{ij}$ count letters from class $i$ to class $j$, $e$ select the initial class and $v_0,v_1$ mark even and odd closures. Each class has at most one possible central digit. Therefore $a_{2k+j}=e M^k v_j$ for $j=0,1$. Every proposed rational function is checked by multiplying through by its denominator. Once the numerator ends, the residual in either parity is a coordinate of a matrix orbit. For an $N$-state machine, $N$ consecutive zeros force all future zeros by Cayley–Hamilton. The same proof for the displayed closed forms adds two dimensions for Fibonacci numbers and at most six for the corrections.

## Reading from either end

In each row of the transition table all high digits are distinct and all low digits are distinct. Knowing $D$ and either outer half of length $\lfloor D/2\rfloor$ determines the other half, the final state and the central digit if present. In ordinary order the middle matrix thus has at most one 1 in each row and each column. Deleting zero rows and columns leaves a permutation matrix. No other cut can have larger rank because there are only $a_D$ nonzero entries.

With paired letters, cut only between whole pairs or before the central digit. The sharp upper bound and the **first widths attaining it** for each parity are as follows. Every larger width of the same parity attains it too.

| $c$ | Condition | Sharp rank | Pairs needed before cut | First even width | First odd width |
|---|---|---:|---:|---:|---:|
| $1$ | $p\ge3$ | 9 | 9 | 26 | 27 |
| $3$ | $p=2$ or $p\ge4$ | 16 | 9 | 26 | 23 |
| $3$ | $p=3$ | 42 | 16 | 54 | 49 |
| $m+3$ | $p\ge3$ | 12 | 17 | 44 | 45 |

The initial state never reappears. With a nonempty prefix and at least one pair left, rows ending at one state are equal. Rows ending at different states have disjoint supports because each internal letter occurs at exactly one source state. The rank equals the number of states reachable at that depth with a completion of the required length. Compute both sets by exact-length forward and backward iteration until both contain every noninitial state and stay fixed. If no pair is left, fewer states have legal closures. This proves sharpness and the thresholds in the table.

[Python](../scripts/shift_languages.py) exposes `table(c, p)` and `complete(c, p, digits, low=False, odd=False)`. Supply digits from the outside inward, omitting any central digit. Use `CUBIC` for the variable factor.
