# Which integers can reverse-and-add produce?

**English** · [简体中文](two-widths.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Among the nine billion ten-digit decimal integers, exactly **1,759,313** can be written as a positive integer plus its digit reversal. Of those, **21** have parents of two different widths. For example

```math
1098999900+99998901=200999799+997999002=1198998801.
```

Fix the output width $D$. The number with both types of parent is **the same in all odd bases**. It also agrees across all even bases greater than two. Binary has its own formula. These counts concern a single step. The [power-of-two construction](radix-shift.md) and its [binary counterpart](binary-overlap.md) prove when two input widths can occur for targets avoiding palindromes forever.

## 1. Range size and roots

Let $T(x)=x+\mathrm{rev}_b(x)$ with $x>0$. A $D$-digit target can have only $D$-digit or $(D-1)$-digit parents. Write $A_D$ for the number of targets with both. Write $S_d,G_d$ for the numbers of distinct outputs from $d$-digit parents without and with a digit of growth. Thus

```math
I_D=S_D+G_{D-1}-A_D,\qquad
R_D=(b-1)b^{D-1}-I_D.
```

Here $I_D$ counts outputs and $R_D$ counts roots, positive integers with no parent. Put $A_1=G_0=0$. The one-digit values are $S_1=\lfloor(b-1)/2\rfloor$ and $G_1=\lfloor b/2\rfloor$. For $d\ge2$ use

```math
H=(2b-1)^{\lfloor d/2\rfloor-1}b^{d\bmod 2},\qquad
S_d=(b-2)H+\left\lceil H/2\right\rceil,\qquad
G_d=(b-1)H+\left\lfloor H/2\right\rfloor.
```

At fixed input width the [opposite sums and center](quinary-fibers.md) determine the output bijectively. The outer sum ranges from 1 to $2b-2$. Each has $H$ possible interiors. An outer sum below $b-1$ prevents growth and one above it forces growth. In the remaining case read the inner sums from the outside in, doubling any single center digit. The first sum different from $b-1$ decides the carry. Complementing the interior swaps the two decisions. The all-equal case, when present, has no carry.

In particular $I_D$ has order $(2b-1)^{D/2}$ at fixed base. The upper bound follows by addition and the lower bound by keeping the non-growing outputs. Almost every integer is a root in this sense. A root need not be a Lychrel number.

## 2. Exact overlap series

Use $F_b(z)=\sum_{D\ge2} A_D z^{D-2}$. The formulas are formal power series. For example, the first line says $A_D=A_{D-1}+A_{D-2}+A_{D-4}$ for $D\ge6$.

```math
\begin{aligned}
F_b(z)&=\frac1{1-z-z^2-z^4} &&(b\ \mathrm{odd}),\\
F_b(z)&=\frac{z+z^2}{1-2z^2-3z^4-z^6} &&(b\ge4,\ b\ \mathrm{even}).
\end{aligned}
```

```math
F_2(z)=\frac{z^2-2z^4+z^5+z^6-z^7-2z^8}
 {1-3z^2+2z^4-2z^6+z^8+2z^{10}+z^{14}}.
```

| Bases | $D=2$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Odd | 1 | 1 | 2 | 3 | 6 | 10 | 18 | 31 | 55 | 96 | 169 |
| Even, $b\ge4$ | 0 | 1 | 1 | 2 | 2 | 7 | 7 | 21 | 21 | 65 | 65 |
| Binary | 0 | 0 | 1 | 0 | 1 | 1 | 2 | 2 | 4 | 4 | 9 |

## 3. A paired calculation with 14 states

Read the same two output digits $y,x$ from the high and low ends, once with each input width. At a cut, write the remaining output as the sum of the remaining $m$-digit input and its fixed-width reversal, plus a high correction times $b^m$ and a low carry. The two input lengths differ by one. Write the two correction and carry pairs as $(a,c)$ and $(u,d)$ for the longer and shorter parent. Initially all four are zero.

Let the inner cut be $(A,C,U,E)$ and the two input sums be $q,r$. The high digit of the shorter addition is one place further left. Equating digits gives

```math
q=x-c+bC,\quad r=x-d+bE,\quad
A=q+ba-y,\quad U=r+bu-by.
```

Low carries are bits, $a,A$ lie between $-1$ and 0, and $u,U$ between $-1$ and $b-1$. Indeed the remaining output is nonnegative and fits its specified width, while the sum of a word and its reversal plus a bit is less than twice the corresponding power of the base. These bounds give both inequalities at once.

Use $e=u+E-y$. Since $U=x-d+be$, only $e=-1,0,1$ can occur. Enumerate the 24 choices of $C,A,E,e$. They give $y=u+E-e$ and $x=y+c+A-b(C+a)$. Keep legal digits and sums in the range 0 to $2b-2$. At the first pair require $y=1$ and positive input sums. The output then ends in 1 as well.

With one output digit left, it equals $u+d$. Subtract $ba+c$ to get twice the center of the long input. With two digits left take $A=-C$ and $e=0$. In that case $r$ must be twice the center of the short input. Require every center to be an integer digit and every original leading digit nonzero. This includes the special two-digit output with a one-digit parent.

These are necessary and sufficient tests. Working outwards reconstructs the two sums exactly. Conversely the output determines both profiles at the specified widths, and then the column equations recover each cut. There is one accepted path per target. The first pair is kept separate. The remaining graph has 14 vertices and 38 edges for every $b\ge3$, or 22 vertices and 46 edges in binary.

To check all bases, set $b=B+2h$ with $B=3,4$. Only the high offset $u$ varies within a cut. Every quantity tested is affine in $h$, and center parities stay fixed. The [verifier](../scripts/two_widths.py) tracks the value and slope of each bound. An accepted inequality starts nonnegative with nonnegative slope. A rejection either fails parity or fails a bound at zero and a possibly different, nonincreasing bound from one onward. It also checks each label equality used to test for palindromes. Binary is checked separately.

Let $M$ be the adjacency matrix with multiplicity, $v$ the initial row after the first pair, $f_1,f_2$ the columns of legal finishes, and $c_2$ the count of two-digit targets. The graph gives

```math
F_b(z)=c_2+zv(I-z^2M)^{-1}(f_1+zf_2).
```

For $s$ states its numerator and denominator have degree at most $2s$ by the determinant and adjugate formulas. Cross-multiply by the proposed fraction. The [certificate](../results/two_widths.json) checks through degree $2s$ plus the larger proposed degree. The difference is a polynomial of at most that degree, proving all coefficients.

## 4. A short test for palindrome roots

**For $b\ge3$, a positive palindrome has no predecessor exactly when it has odd width and an odd central digit.** For example, 12321 is a decimal root, while 12421 has a parent. In binary, $1110_2+0111_2=10101_2$ shows why the restriction matters.

Without overflow a palindrome forces $C=A=0$ at every pair, starting from zero cuts. Its digits are the input pair sums, and an unpaired center must be even. Conversely such sums can always be split with nonzero leading digit. This includes the one-digit case by halving the digit.

For overflow, start with $u=d=0$ and impose $x=y$ in the shorter calculation. If $u=d$, then $U=E+(b-1)e$ and $r=(b+1)E-e$. The bounds exclude $e=1$ and $e=-1$ when $b\ge3$. Thus $U=E$ and the invariant continues. A single output center is $2u$. An overflowing palindrome therefore also has a parent of the same width.

In fact the overlapping palindromes are precisely $(b+1)v$ where $v$ is a $(D-1)$-digit palindrome in base $b$ using only zero and one. If $b$ is even and $v$ has a center digit, it must be zero. The bits of $v$ are the carries $E$. The input sums are $(b+1)E$, with the single center if present counted twice. Conversely these sums are feasible and multiplying $v$ by $b+1$ adds adjacent bits without overflow.

With the same indexing as $F_b$, the series for overlaps that are themselves palindromes is $(1+z)/(1-2z^2)$ in odd bases and $(z+z^2)/(1-2z^2)$ in even bases above two. The binary case follows by retaining equal output pairs in Section 3. Its series is

```math
\frac{z^2-z^4+z^6+z^7}{1-2z^2+z^4-z^8}.
```

One can ask a different question. How many overlapping targets **have a palindrome parent**? The longer input starts with one and ends in zero. The shorter input can be a palindrome precisely when its pair sums are all even. For even bases the first sum already fails. In odd bases this filter gives $(1+z)/(1-2z^2-z^4+z^6)$.

## 5. Reproduction

The first Python command checks the formulas for all bases. The last command additionally compares 144 base and width combinations by [direct integer enumeration](../scripts/two_widths.cpp) in bases 2 to 20. The [Lean checks](../formal/TwoWidths.lean) on the companion page concern the explicit Lychrel families.

```sh
python3 scripts/two_widths.py --at 10 10
xmake -b two_widths
python3 scripts/two_widths.py --brute --at 10 100
```
