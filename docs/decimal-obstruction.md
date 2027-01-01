# Which decimal middles exclude every predecessor?

**English** · [简体中文](decimal-obstruction.zh-CN.md) · [Topic index](topics.md)

Write a decimal word $V$ between two arbitrary strings of equal length. Leading zeros inside $V$ count. Only keep completions that are ordinary positive integers. Call $V$ **blocking** if every completion is nonpalindromic and none equals $x+R_{10}(x)$ for a positive integer $x$. The two outer strings may be entirely different.

**Three digits suffice, and no shorter word works.** Exactly 512 of the 1,000 triples work, including `002`. Thus `10029` and `8700203` have no predecessor. Among nine-digit middles the fraction is **99.5156286%**. These statements concern the starting integer. Avoiding a palindrome on its forward orbit is a separate question.

## 1. Two alignments and a sharp converse

Write $[Z]$ for the value of a fixed-width word. For an $r$-digit word $V$ define the mask $M(V)$ to consist of the pairs $(h,c)$ of bits for which some $r$-digit word $Z$, allowing leading zeros, satisfies

```math
[Z]+[Z^{R}]+c=h\,10^r+[V].
```

Of the two carries $h,c$, the low bit $c$ enters from the right and the high bit $h$ leaves to the left. Let $V'$ drop the first digit of $V$, leaving the empty word unchanged. The exact [criterion](../formal/CenterRoot.lean) is

```math
V\ \text{blocks}\quad\Longleftrightarrow\quad
 M(V)=\varnothing\quad\text{and}\quad M(V')=\varnothing.
```

A sum has the input width or gains one leading 1. In the first case peel away the paired outer columns. In the second remove the 1 before peeling. The remaining centre is then $V'$ because the high side is one digit shorter. This proves [necessity for a parent to exist](../formal/CenterCut.lean). Any palindromic centre admits a diagonal state $h=c$ by starting at the innermost digit or empty word and adding equal pairs.

Conversely any admissible inner state $t$ can be reached from the outside state $(h,0)$ by adding two pairs of input digits with sums $10h+1$ and $10t_c+1$, in that order from outside. The intermediate state is $(t_c,h)$. One can choose a nonzero first input digit. If only $V'$ is supported, first place the discarded digit $a$ on its left and one extra digit on its right. Choose a sum in $[9t_c,9t_c+9]$ congruent to $a-t_h$ modulo ten. Now use the two pairs with $h=1$. The new leading 1 balances the extra digit on the right. This [construction](../formal/CenterLift.lean) needs at most **three extra digits on each side**.

The bound is [sharp](../formal/CenterRadius.lean). The word `9000` has empty mask, but `000` does not. Neither zero, one nor two added digits per side can realize it. Three do.

```text
919000002 + 200000919 = 111 9000 921
```

## 2. Counting over all widths

The mask for the empty word contains $00,11$. A single digit gives $00,10$ if even and $01,11$ if odd. To add outer digits $x,y$ to a supported state $t$, include the outside state $s$ if some input sum $0\le q\le18$ satisfies

```math
q+t_h=10s_h+x,\qquad q+s_c=10t_c+y.
```

The [update](../formal/CenterMass.lean) preserves the condition that there are at most two states and $01,10$ cannot coexist. Let $D$ count all occupied states, and $E,H,C$ count double occupancies on the diagonal, in a common high row, or in a common low column. When all 100 enclosing pairs are tried, their totals become $19D,10E,9C,18H$ respectively. Subtracting double occupancies gives the number $A_r$ of supported words. [Solving the recurrence](../formal/CenterFormula.lean) gives

```math
\begin{aligned}
A_{2k}&=2\cdot19^k-10^k,\\
A_{4k+1}&=20\cdot19^{2k}-10\cdot162^k,\\
A_{4k+3}&=20\cdot19^{2k+1}-90\cdot162^k.
\end{aligned}
```

Let $J_r$ count words with both masks nonempty. The number of blocking middles is [exactly](../formal/CenterUnion.lean)

```math
B_r=10^r-A_r-10A_{r-1}+J_r\qquad(r\ge1).
```

At lengths $2k+1$ and $2k+2$ at most $40\cdot19^k$ and $238\cdot19^k$ middles fail respectively. Thus the blocking fraction tends to one. Once a middle blocks, every wider word around it does too. So $B_r-100B_{r-2}$ counts those that first block at this width, for $r\ge3$.

| $r$ | $A_r$ | $J_r$ | $B_r$ | $B_r-100B_{r-2}$ |
|---:|---:|---:|---:|---:|
| 3 | 290 | 82 | 512 | 512 |
| 4 | 622 | 186 | 6,664 | 6,664 |
| 5 | 5,600 | 358 | 88,538 | 37,338 |
| 6 | 12,718 | 760 | 932,042 | 265,642 |
| 7 | 122,600 | 1,686 | 9,751,906 | 898,106 |
| 8 | 250,642 | 3,494 | 98,526,852 | 5,322,652 |
| 9 | 2,343,980 | 6,686 | 995,156,286 | 19,965,686 |

## 3. The smaller overlap term

The two tests share nearly all their digits, so treating them as independent could change the answer. In fact $J_r$ is asymptotic to **$12\cdot2^r$**. For $r=b+2k$ the [Lean theorem](../formal/DecimalObstruction.lean) proves an integer error estimate

```math
2^k\left|J_{b+2k}-12\cdot2^{b+2k}\right|\le C_b\,7^k,
\qquad C_1=330,\quad C_2=848.
```

Here is a way to reproduce the certificate. Store the first digit $a$, the full mask $m$ and its tail mask $t$. Adding an outer pair $x,y$ gives the new first digit $x$ and applies the mask update to $m$ with $x,y$ and to $t$ with $a,y$. Ignore any triple with an empty mask. Define $f$ by counting the pairs of states $i\in m,j\in t$ satisfying

```math
2\le a+i_h+i_c-j_h-j_c\le7.
```

Let $S$ sum a function over the 100 extensions, counting multiplicity and assigning zero to ignored triples. Begin with $g=|f-1|$ on the remaining triples and repeatedly replace it by $\max(g,\lceil 2Sg/7\rceil)$ until stable. The [table](../formal/CenterBank.lean) encodes $f+8g$. Lean checks its entries against three inequalities or identities, independently of the generating procedure.

```math
|f-1|\le g,\qquad Sf=4f,\qquad 2Sg\le 7g.
```

At widths one and two the totals of $f$ are 24 and 48. Those of $g$ are 330 and 848. Iterating gives the error estimate above, whose error bound relative to the leading term decays geometrically with ratio $7/8$ per pair. [The proof](../formal/CenterError.lean) uses integer inequalities throughout.

## 4. Reproduction

[Python](../scripts/decimal_obstruction.py) solves for the incoming sums from the output digits, regenerates the table and counts the words. In the full run [C++](../scripts/decimal_obstruction.cpp) directly adds each fixed-width input to its reversal for both low carries, through nine digits. It separately scans all positive parents below a billion. The last new attainable central triple, `979`, appears at $1198990+998911=2197901$. See the [counts](../results/decimal_obstruction.json) and [kernel replay](../results/decimal_obstruction_lean.json).

```sh
xmake -b decimal_obstruction
python3 -I -B scripts/decimal_obstruction.py
python3 -I -B scripts/decimal_obstruction.py --full
python3 -I -B scripts/decimal_obstruction.py --lean
```

The [interval theorem](decimal-envelope.md) instead finds roots that join an existing orbit. Neither the density here nor the overlap estimate makes an independence assumption about successive numbers on that orbit.
