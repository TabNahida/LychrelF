# Binary palindromes that gain three trailing zeros in three additions

**English** · [简体中文](triple-pal.zh-CN.md) · [Topic index](topics.md)

A palindrome can be a Lychrel number under [VanLandingham’s convention](https://p196.org/html/definitions.html), which tests steps $t\ge1$. Here is a way to certify one with only **three additions**. If a positive binary palindrome $y$ satisfies $T^3(y)=8y$, it will never be a palindrome again. At 200 bits there are exactly **20,659,429,692,245** such starting values. No two of those trajectories ever meet, even at different step counts.

Here $T(x)=x+R(x)$ with $R$ reversing the ordinary binary expansion. The smallest example is $45=(101101)_2$. In decimal the first three steps are $45\to90\to135\to360$. The starting value fails the stricter test at step zero. All its positive iterates pass that test.

## Which palindromes work?

Choose a palindromic list $h_1,\ldots,h_{2s-1}$ of nonnegative integers, with $s\ge1$. At odd positions write a packet $P(h)$ and at even positions a gap $Z(h)$. Exponents on bits denote repetitions.

```math
P(h)=10\,1^{h+2}\,01,\qquad Z(h)=0^{h+2},\qquad
y=P(h_1) Z(h_2) P(h_3)\cdots P(h_{2s-1}).
```

This gives every solution exactly once. For instance the two solutions of width 15 are `101111111111101` and `101101000101101`. The second has parameters $(0,1,0)$.

To see the restriction, start with $T(y)=2y$ and $T^2(y)=3y$. The remaining condition is $R(3y)=5y$. Since $3y$ is odd, both products have width $D+2$ for $D$ bits of $y$. Read $y$ followed by two zeros from the high end. The same stream gives the input to multiplication by 5 from the low end, by palindromicity. For multiplication by 3 from the high end, use that stream delayed by two bits.

The state $(p,q,c,v)$ holds the two delayed bits and the two carries. On a bit $a$ set $u=5a+v$, $d=u\bmod2$. The next state is

```math
(q,a,2c+d-3p,\lfloor u/2\rfloor),\qquad 0\le 2c+d-3p\le 2 .
```

Start and finish at $(0,0,0,0)$. The nonzero leading bit forces the following path back to zero. Each column heading is the bit read. A dash omits a transition that cannot finish.

|  | $(p,q,c,v)$ | 0 | 1 |
|---:|:---:|:---:|:---:|
| A | $(0,0,0,0)$ | A | B |
| B | $(0,1,1,2)$ | C | – |
| C | $(1,0,2,1)$ | – | D |
| D | $(0,1,1,3)$ | – | E |
| E | $(1,1,2,4)$ | F | E |
| F | $(1,0,1,2)$ | – | G |
| G | $(0,1,0,3)$ | H | – |
| H | $(1,0,1,1)$ | A | – |

Each excursion from A reads $P(h)$ followed by two zeros, with any extra zeros between excursions. Remove the two padding zeros. The runs of at least two zeros separate the packets uniquely, so reversing the word reverses the parameter list. Conversely the same table accepts every word constructed above. See [the machine](../formal/PalMachine.lean) and [the equivalence](../formal/PalCharacter.lean).

## Why three steps suffice

The numbers $2y$ and $3y$ cannot be palindromes, by the trailing zero and the unequal products respectively. Appending three zeros to $y$ gives $8y$ with the [moving cuts](power-cuts.md) of widths

```math
(4+h_1,4+h_2,\ldots,4+h_{2s-1},5).
```

Every gap in the cut construction equals 1. All steps from here on are nonpalindromic by the cut theorem. Two such orbits meet exactly when their [labels](cut-meetings.md) agree. At a fixed width the label recovers the outer pair sum too. In order, the sums are $8+h_{i-1}+h_i$ with $h_0=1$, so they recover every parameter. This proves disjointness.

For $D=6+2n+e$ with $e\in\lbrace0,1\rbrace$, set $j=s-1$. The $j$ parameters before the middle and half the middle parameter rounded down sum to $n-4j$. Counting these compositions gives

```math
p_n=\sum_{j=0}^{\lfloor n/4\rfloor}\binom{n-3j}{j},
\qquad p_0=p_1=p_2=p_3=1,\qquad p_n=p_{n-1}+p_{n-4}\quad(n\ge4).
```

[Lean](../formal/PalNumbers.lean) proves the recurrence, the exact enumeration and disjointness. There are no solutions below six bits. At 1,000 bits the number exceeds $2\times10^{69}$.

## Parents of two different widths

Among **all** binary palindromes of width $D$, a positive-step Lychrel number with parents of both widths $D$ and $D-1$ exists exactly at

```math
D=6,8,10,12,14,\quad\lor\quad D\ge15 .
```

Every packet solution has the short parent $2y/3$. In fact $P(h)$ has value $3(2^{h+4}-1)$, so $Q=y/3$ is a palindrome made of runs of ones of lengths $h_i+4$ alternating with zero runs of the same rule. Thus $R(2Q)=Q$. For a long parent, an even-width palindrome or one with a zero middle bit can be split by putting all the high bits in the parent and leaving the low half zero. Use $P(2k)$ at even widths and $P(0) Z(2k+1) P(0)$ at odd widths.

Below 15 bits the only palindromes with both parent widths at excluded widths are $9,297,1161,1365,4617,5397,5805$ in decimal. All return to a palindrome in two steps except 5805, which takes twelve. The [width theorem](../formal/PalWidths.lean) includes these exclusions. Compare [strict and positive-step targets without requiring a palindrome](binary-overlap.md).

The parent multiplicities also have simple formulas. A packet solution with $s$ packets of type $P$ has $2^{s-1}$ short parents. Indeed in $2Q$ the opposite sums are adjacent-bit sums of $Q$ with zeros at both ends. There are $2s$ changes of bit, hence $s$ pairs with sum 1 including the forced outer pair. For long parents there can be no carries. At each outer pair equality forces the incoming carry to be zero, and the known zero outgoing carry on the high side rules out a carry on the low side. Peel and repeat. A middle 1 is impossible, and otherwise there are $2^{m/2-1}$ choices for $m$ ones in $y$. This uses [uniqueness of the sum profile](paired-preimages.md) at each input width.

## Verification

The [independent C++ scan](../scripts/triple_pal.cpp) tested all 536,870,910 binary palindromes of at most 56 bits and found 10,814 solutions. The [Python check](../scripts/triple_pal.py) compares the complete distribution of both parent counts against the formulas. These multiplicity formulas are separate from the [dual-kernel replay](../results/triple_pal_lean.json), which covers the language, dynamics, census, short witness and width criterion.

```sh
xmake -b triple_pal
python3 scripts/triple_pal.py --native build/native/triple_pal --lean
```
