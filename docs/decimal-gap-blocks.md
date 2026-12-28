# Counting decimal blocks that preserve the step-seven error

**English** · [简体中文](decimal-gap-blocks.zh-CN.md) · [Topic index](topics.md)

The [step-seven construction](decimal-gap.md) also works with mixed blocks. Keep `1` and `F70I0I0` at the two ends of the prescribed sum word. Between them, insert **any nonempty concatenation** of `F7E10A4201` and the [132 fourteen-pair blocks](../results/decimal_gap.json) under `fourteen`. For example, `F7CH7379ID3411` is one of the 132.

If the inserted word has $L$ symbols, the prediction is still step 7 and every actual input avoids palindromes through $\lfloor(4L+14)/3\rfloor$. All even lengths from 48 occur. Indeed 48, 50, 52, 54 and 56 are sums of tens and fourteens, and we can keep adding ten. The counting result below covers a larger class of blocks with the same boundary data. The [Lean proof](../formal/DecimalUnbounded.lean) covers the repeated ten-pair case. We check the generalization by a finite graph.

## 1. The boundary of a block

Delete the inserted block for a moment. Start with `1F70I0I0`. For all 128 high-carry choices the cut just after the first pair has the same seven codes, in the [notation for the step-seven proof](decimal-gap.md). The first six are `2 2 0 21 0 11`. The last code is zero. The first-pair sums at times 0 through 7 are `1 3 7 14 5 10 1 2`. Growth occurs on the fourth and sixth additions.

Take the six codes as a vertex $s$. A directed edge consumes one further pair at all six times. Start its sum at some $a\in\lbrace 0,\ldots,18\rbrace$. In one row write $x$ for the current sum and $b'$ for a trial high carry on the other side of the new column. Require the high carry to agree and form

```math
b=\left\lfloor\frac{x+b'}{10}\right\rfloor,\quad
c'=\left\lfloor\frac{x+c}{10}\right\rfloor,\quad
r=(x+b')\bmod 10,\quad l=(x+c)\bmod 10.
```

For an ordinary addition the next sum is $l+r$. On growth it is $l+h$, using the high digit saved at the previous cut. The new code is $2b'+c'+g(4+4r)$. After six rows retain only sum 9. The seventh row then gives two nines with both carries zero and keeps its code zero. The edge label is $a$.

A walk from $s$ back to $s$ can be inserted at the cut. The codes on both sides supply both carries and the shifted digit whenever needed. On each row the two directional additions are unique with their incoming carries fixed. Induction on the rows therefore restores the same outside data for every trial history. It also shows that two such walks with the same labels coincide. No multiplicity from different carry guesses enters the count.

The first column of every nonempty return has sum 15. The leading pair already differs on steps 1, 2, 4 and 6. The inserted first pair gives digits 1 and 2 on step 3, then 8 and 9 on step 5. The six potential step-7 histories are unchanged. They meet the same 24-state obstruction, while the inserted block gives a band of $L$ pairs of nines. The same two alternating extensions realize arbitrary further lookahead in the prediction.

## 2. Counting blocks and integer inputs

Of the 28,764 reachable vertices, 13,396 can return to the initial cut. This component has 32,954 edges and period two. Give each edge weight 1 to count words, or $1+\min(a,18-a)$ to count digit splits. For the corresponding weighted adjacency matrix $A$, the count is the diagonal entry $(A^L)_{ss}$. These are counts for this particular interface. Other boundaries can give further examples.

| Inserted length | Distinct sum words | Digit splits inside the block |
|---:|---:|---:|
| 10 | 1 | 86,400 |
| 14 | 132 | 108,211,056,608 |
| 20 | 3,345 | 58,684,142,139,288,064 |
| 24 | 993,923 | 11,416,975,260,897,142,924,672 |

Multiply the last column by $32\cdot10^d$ for inputs with $d$ additional digits in the middle. At $L=100$ the number of distinct sum words alone is `55975188634892004450799808891901704`.

## 3. Certified growth rates

Along even lengths, let $\lambda$ be the limiting $L$-th root of the word count and $\mu$ that of the split count. [C++](../scripts/decimal_gap.cpp) constructs positive integer vectors. [Python](../scripts/decimal_gap.py) independently joins the columns backwards in time and checks the inequalities with exact integers.

```math
2.4083411102\le\lambda\le2.4083411103,\qquad
12.4550327521\le\mu\le12.4550327522.
```

Here is the certificate argument. For each pair of bounds $l,u$ and the corresponding positive vector $v$, verify $l^2v\le A^2v\le u^2v$ in every coordinate. Iterating gives the upper bound at once. A common even number of extra steps suffices to return from any vertex reachable in an even number of steps. Choose a path back, then fill the difference with blocks of 10 and 14. Thus a fixed extra length turns the lower bound on total weight into one on return weight, up to the constant $v_s/\max_i v_i$.

The limits exist by concatenation. Fix any even length with a positive count. Repeat blocks of that length, reserving between 48 and 47 plus the fixed length for a final return. The lower limit of the roots is at least the root at the fixed length. Taking the supremum gives existence. The [report](../results/decimal_gap.json) contains all positive counts through length 100. Reproduce it with `python3 -I -B scripts/decimal_gap.py` after building `decimal_gap` with xmake.
