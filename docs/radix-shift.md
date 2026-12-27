# Exact radix shifts and Lychrel targets with two input widths

**English** · [简体中文](radix-shift.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** In every base $b=2^r$ with $r\ge2$, a strict Lychrel number with parents of two different widths exists at **every width from seven onwards**. Seven is sharp, and at that width the strict target is unique. In base 4 it is $1131201_4$. It has one seven-digit parent and 16 six-digit parents. [Binary](binary-overlap.md) has a different threshold and a gap at eleven bits.

The construction also explains how a strictly increasing trajectory can keep appending one zero at fixed time intervals, for any prescribed finite number of intervals. We give the first correction term exactly. This part includes binary.

## 1. Exactly $k+1$ shifts

Put $b=2^r$, $r\ge1$, $n=b-1$, $T=T_b$. Juxtaposition in a word denotes concatenation and exponents denote repetitions. Brackets enclose single digits or explicit lists. For $j,k\ge0$ use the words

```math
V(j,k)=10\,n^{j+k+2}\,[n-1,n]\,0^{j+2},
\qquad A(j)=10\,n^{j+1}\,[n-1,n]\,0^{j+2}.
```

The word $A(j)$ is $A_{j+1}$ in the [power-of-two family](power-of-two-family.md). Read $x=V(j,k)$ as an integer. Its width is $8+2j+k$. It avoids palindromes at all times, including time zero, and

```math
\begin{aligned}
T^{(r+1)i}(x)&=b^i x &&(0\le i\le k+1),\\
T^{(r+1)(k+2)}(x)&=b^{k+2}x+(b^2-1)b^{j+k+3}.
\end{aligned}
```

For the proof define the intermediate word

```math
F(t,j,k)=[t,t]\,0^j\,[b-t,n-t]\,n^k\,[n-t,n-t]\,n^j\,[t-1,t].
```

Adding each word to its reverse gives the three identities below. One algebraic check is to replace each run of $h$ maximal digits by $b^h-1$, multiplying each block by the power of $b$ for the length to its right.

```math
\begin{aligned}
T(V(j,k))&=F(1,j,k),\\
T(F(t,j,k))&=F(2t,j,k) &&(1\le t,\ 2t<b),\\
T(F(b/2,j,k))&=bV(j,k).
\end{aligned}
```

The outside digits of $V$ differ. In $F$ the second digits from the two ends are $t$ and $t-1$. Each group of $r+1$ steps therefore avoids palindromes. As words, $bV(j,k+1)=V(j+1,k)$ and $bV(j,0)=A(j+1)$. Thus $k+1$ groups end at $A(j+k+1)$. The known family takes $A(m)$ to $V(m,0)$ in $r+1$ more steps, and $V(m,0)-bA(m)=(b^2-1)b^{m+2}$, proving the final line.

## 2. Two complete sets of parents

Now suppose $b\ge4$. The [range calculation](two-widths.md) shows that a $D$-digit output has at most two possible parent widths. The following strict targets attain both.

```math
\begin{aligned}
Y_7&=T(A(0))=[1,1,n,b-3,b-2,0,1],\\
Y_{8+k}&=F(1,0,k)=[1,1,n,n-1]\,n^k\,[n-1,n-1,0,1].
\end{aligned}
```

Here are the opposite digit sums of the parents, listed from the outside in. Fill every unspecified input position with $n$. In the seven-digit row for the longer input, the center is $n-1$.

| Output | Input width | Initial sums | Exact number |
|---|---|---|---:|
| $Y_7$ | $7$ | $1,0,2n$ | $1$ |
| $Y_{8+k}$ | $8+k$ | $1,0,2n,2n-1$ | $2$ |
| $Y_D$ for all $D\ge7$ | $D-1$ | $b+1,n,b-3$ | $b(b-2)^2$ |

Direct addition gives the stated targets. The outside sum 1 can only split as $1+0$ because an input cannot start with zero. The sum $2n-1$ has two splits. The shorter row has $b-2,b,b-2$ splits respectively. Uniqueness of the sums at fixed width proves completeness. The outer sums 1 and $b+1$ are odd, so **every parent is itself strict**.

## 3. Why seven is sharp

The overlap and palindrome series give equal counts through width six. At width seven they give seven overlaps, four of them palindromes. Besides $Y_7$, the two nonpalindromes are

```math
B=1211111,\qquad Z=[1,2,0,b-2,n,1,1].
```

To check membership, the longer sums for $B,Z$ are $(1,1,b+1)$ with center 0 and $(1,1,n)$ with center $n$. The shorter sums are $(b+1,b,b)$ and $(b+1,b,b-2)$. The first iterate of $B$ is a palindrome. For $b\ge8$ the iterates of $Z$ start with

```math
T^i(Z)=[t,2t,0,b-2t,n,2t-1,t],\qquad t=2^i\le b/4.
```

Put $h=b/2$. The next four words are

```math
\begin{aligned}
&[h+1,0,0,0,n,n,h],\\
&[1,1,n,n,1,0,0,1],\\
&[2,2,0,1,0,n,1,2],\\
&[4,3,n,1,1,n,3,4].
\end{aligned}
```

The last is a palindrome at step $r+2$. In base 4, $1202311_4$ reaches $213032230312_4$ at step 12. This leaves only $Y_7$ under the strict convention.

### Checking only positive steps

In any base $b\ge5$ a palindrome with both parent widths uses only digits 0, 1 and 2 by the overlap calculation. Doubling it preserves the palindrome. In base 4, the six overlaps below width seven are $121,1111,11011,12221,110011,121121$. Their first positive palindrome times are $2,1,1,3,1,2$ respectively.

At width seven, $1100011,1112111,1210121$ in base 4 return to palindromes at times $1,3,2$. The fourth palindrome is different. Its first six steps are

```math
\begin{aligned}
1222221&\to3111102\to11122221\to30010332\\
&\to113312001\to220131312\to1033323000=V(1,0).
\end{aligned}
```

Thus **seven is still minimal** under the positive-step convention. There are two qualifying seven-digit targets in base 4 and one in each larger power of two. Every parent of $1222221_4$ fails at its first step.

## 4. What was checked

[RadixShift.exactShifts](../formal/RadixShift.lean) proves both sampled identities and strict avoidance for arbitrary parameters. [TwoWidths.every](../formal/TwoWidths.lean) gives the strict target, an injective enumeration at each width and completeness over all positive parents. The exponent is written $r+1$ in Lean. The sharpness and uniqueness argument in Section 3 uses the [overlap series](two-widths.md) and the digit calculations above. It is separate from the [two-kernel replay](../results/two_widths_lean.json).

```sh
python3 scripts/two_widths.py --lean
```
