# All third preimages of two copies of 7436

**English** · [简体中文](decimal-pell.zh-CN.md) · [Topic index](topics.md)

Starting at 196 gives `196 → 887 → 1675 → 7436`. Write $T(x)=x+R(x)$, where $R$ reverses the decimal digits with no padding. For $n\ge0$ let $C_n$ count **all positive integers** that reach the following target in three additions.

```math
Y_n=7436(10^{n+4}+1).
```

For example, $Y_2=7436007436$ has **776** third preimages. There are 56 with nine digits and 720 with ten. None of the starts, first images or second images is a palindrome. The [count in Lean](../formal/PellTotal.lean) includes both widths and rules out all others.

## 1. Exact count

Use the Pell numbers $P_0=0$, $P_1=1$, $P_{k+2}=2P_{k+1}+P_k$. Then $C_0=77$. For $k\ge1$ the two parities give

```math
\begin{aligned}
C_{2k-1}&=56+294\cdot10^k+5^k(84P_k+56P_{k-1}),\\
C_{2k}&=56+144\cdot5^k P_k.
\end{aligned}
```

| Zeros $n$ | Width $n+7$ | Width $n+8$ | Total |
|---:|---:|---:|---:|
| 0 | 77 | 0 | 77 |
| 1 | 3,416 | 0 | 3,416 |
| 2 | 56 | 720 | 776 |
| 3 | 35,056 | 0 | 35,056 |
| 4 | 56 | 7,200 | 7,256 |
| 5 | 360,556 | 0 | 360,556 |

The count is useful because of what happens after step three. Write $w(x)$ for decimal width. If $w(T^r(196))\le n+4$, **every** counted input $x$ has the same palindrome test as 196 at every time from zero through $r$. For $3\le i\le r$ the integers themselves satisfy

```math
T^i(x)=T^i(196)(10^{n+4}+1).
```

The copies can touch at the width bound. Beyond it the formula makes no prediction. If two starts reach the same $Y_n$, their own orbits coincide forever from step three. [Lean checks both the early exclusions and the bounded comparison with 196](../formal/PellOrbit.lean). See also the [odd widths and arbitrary middles](decimal-pell-lift.md).

## 2. The five rows

Read opposite digit sums $q$ from the outside in, before carrying. Remove the indicated pairs and call the middle word $V$. For a word of fixed length $m$ put $F=10^m$ and $M(V)=[V]+[V^R]$, with brackets denoting value. Reverse the entire word, **including its leading zeros**. The empty word has value zero. Write $B_{ab}(V)$ when there exists a word $U$ of the same length satisfying

```math
M(V)+a=bF+[U],\qquad M(U)+1=F.
```

A row applies exactly when both the sums and its middle condition hold. The width is $n+7$ in A through D and $n+8$ in E. The last column counts the ordered outer digits, with the first digit nonzero.

| Row | $q$ | $m$ | Condition on $V$ | $T(x)$ | Splits |
|:---:|:---|---:|:---|:---|---:|
| A | `7,13,12` | $n+1$ | $M(V)+1=F$ | `843 U 337` | 294 |
| B | `7,13,17` | $n+1$ | $B_{10}(V)$ | `847 U 837` | 84 |
| C | `7,18,2` | $n+1$ | $M(V)=F$ | `883 U 387` | 21 |
| D | `7,18,7` | $n+1$ | $M(V)=0$ or $B_{00}(V)$ | `887 U 887` | 56 |
| E | `1,13,7,16` | $n$ | $B_{10}(V)$ | `2386 U 6831` | 144 |

Here $U$ is the fixed-width middle of the first image. In A and C it is all zeros. C is possible only at $m=1$ when $V$ is `5`. In D the alternatives are disjoint because $m>0$. Each ordinary pair of sum $q$ has $\min(q+1,19-q)$ splits. The outermost pair loses one if $q\le9$. For example D has $7\cdot1\cdot8=56$ choices.

**Why the list is complete.** At depths one through four, try both incoming high carries independently on each of the three additions. Keep the prefixes whose two output ends match the target. Every real input survives because its actual carries are among the choices. The [four-pair list](../formal/PellFront.lean) has only seven possibilities.

```text
1,13,7,16   7,13,12,9   7,13,17,4   7,13,17,9
7,18,2,10   7,18,7,0    7,18,7,4
```

The total growth is zero in the first case and one in the others. [Grouping by the outer digits of the first image](../formal/PellCases.lean) gives the five rows. The [middle calculation](../formal/PellInverse.lean) then enforces the missing consistency of the carries. For A through D the second image has the form

```math
T^2(x)=(pF+M(U)+e)1000+s.
```

In order the triples $(p,s,e)$ are $(1576,685,0)$, $(1585,585,1)$, $(1666,775,0)$ and $(1675,675,1)$. Write $M(U)+e=dF+[Z]$ with $d\in\{0,1\}$. The [last addition](../formal/PellFinish.lean) equals $Y_n$ exactly when

```math
[Z]+10[Z^R]+d(F+1)=e(F+1).
```

If the first two terms sum to $F+1$, the last digit of $Z$ is 1. Its reversal already contributes at least $F$ after multiplication by 10, so $[Z]=1$. The other possible sum is zero. This gives $M(U)=0$, or $e=1$ and $M(U)+1=F$. For E the two outer blocks have equal width and the corresponding condition reduces to $M(U)+1=F$. [The resulting equivalence](../formal/PellSources.lean) holds for every positive integer.

## 3. Why Pell numbers appear

In $B_{ab}$ the two digits of $U$ at opposite ends must add to nine. Peeling a pair with sum $q$ leaves carries $\ell,h$ for the next inner pair. Use $a$ as the carry entering the low column and $b$ as the required carry leaving the high column.

```math
\ell=\left\lfloor\frac{q+a}{10}\right\rfloor,\qquad
b=\left\lfloor\frac{q+h}{10}\right\rfloor,\qquad
((q+a)\bmod 10)+((q+h)\bmod 10)=9.
```

| $ab$ | $q$ | $\ell h$ | Digit choices |
|:---:|---:|:---:|---:|
| 00 | 4 | 01 | 5 |
| 11 | 14 | 10 | 5 |
| 01 | 9 | 01 | 10 |
| 01 | 14 | 11 | 5 |
| 10 | 9 | 10 | 10 |
| 10 | 4 | 00 | 5 |

An empty middle accepts equal carries only. A single centre digit cannot double to nine. For $2k$ digits let $D_k$ and $O_k$ count words from a fixed equal or unequal pair of carries, respectively. Symmetry and [the weighted transitions](../formal/PellTally.lean) give

```math
D_0=1,\quad O_0=0,\qquad D_{k+1}=5O_k,\quad O_{k+1}=10O_k+5D_k.
```

Thus $O_k=5^kP_k$ and $D_k=5^kP_{k-1}$ for $k\ge1$. Row A independently contributes ten choices per pair when $m$ is even and none otherwise. Adding the five disjoint contributions proves the formula.

## 4. Reproduce the checks

[The C++ check](../scripts/decimal_pell.cpp) considers all four widths allowed by three additions. It uses every possible pair sum and every centre digit. It reverses ordinary integers on the last two additions. The default [report](../results/decimal_pell.json) covers 104,166,360 profiles for $0\le n\le4$. [Python](../scripts/decimal_pell.py) also derives the six transitions directly from ordered digits. [The Lean report](../results/decimal_pell_lean.json) records both kernel replays and rejection of a changed proof.

```sh
xmake -b decimal_pell
python3 -I -B scripts/decimal_pell.py
python3 -I -B scripts/decimal_pell.py --native 5
python3 -I -B scripts/decimal_pell.py --gap 1000
python3 -I -B scripts/decimal_pell.py --lean
```
