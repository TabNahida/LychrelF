# Eight tight gaps and a one-digit palindrome switch

**English** · [简体中文](scale-digits.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Fix $b=2^L-1$ with $L\ge5$. For **every** width $D\ge71$ there are two inputs differing by one unit in one central digit. Their widths agree through time $8L+1$. They even agree in the first and last $\lfloor(D-17)/2\rfloor$ positions at **every** step. One input reaches its only palindrome in the window at $2L$. The other reaches none.

Counting additions from 1 and continuing after a palindrome, both gain one digit precisely at the following times. All eight gaps are [tight](mersenne-streaks.md). The initial outer sum is 1. After each increase it is at least 2.

```math
L+1,\quad 2L+1,\quad 3L+1,\quad\ldots,\quad 8L+1.
```

For example, in base 31 the 1000-digit pair agrees in the first and last 491 digits throughout 41 additions. Only the first orbit is palindromic after addition 10. This finite comparison cannot certify an infinite non-palindromic orbit.

## 1. Write down the two inputs

Use the following lists of single digits, high end first. Juxtaposition denotes concatenation and $0^k$ denotes a string of zeros.

```math
\begin{aligned}
H&=[1,0,b-3,b-7,b-1,0,b-25,0,b-12,0,b-29],\\
R&=[b-1,24,b-1,11,b-1,20,b-1,b-1,b-1,0,0],\\
X(C)&=H\,0^{24}\,C\,0^{24}\,R .
\end{aligned}
```

| Width | First center | Second center |
|---|---|---|
| $71+2k$ | $0^k[1]0^k$ | $0^k[2]0^k$ |
| $72+2k$ | $0^k[0,0]0^k$ | $0^k[0,1]0^k$ |

The second number exceeds the first by $b^{35+k}$. In fact [any center](isolated-centers.md) gives the same eight increases and the same outer 27 digits at both ends at each time. The chosen centers make the difference at the landing time easy to see. Inside the common ends, suppress symmetric zeros and put $P=2^L$. The central fragments at $2L$ are

```math
\begin{array}{c|l|l}
D & X_1 & X_2\\ \hline
71+2k &[P/4,3P/4,3P/4,P/4] &[P/2+1,P/2+2,P/2+1,P/2]\\
72+2k &[0,0,0] &[P/2+1,1,P/2]
\end{array}
```

These entries follow by doubling the central digit or pair until the first overflow. At the first increase the central tape acquires a high zero. Add the tape to its padded reversal for the remaining steps. The exact cuts and palindrome predicates are [checked in Lean](../formal/ScaleTwins.lean).

## 2. How to verify every exponent

Keep the high and low blocks of 27 digits together as one list. Verify separately the middle blocks of width 17 or 18, with eight zeros on each side of the selected digits. At each step check that the low block emits no carry and that a growing high block ends in zero. The middle adds with no overflow and receives one leading zero on each increase. The [concatenation identity](../formal/ScaleGlue.lean) then works with any additional equal padding $k$.

Check $5\le L<23$ directly. For $L=23+n$, introduce $M=2^{23}$. In each gap insert $n$ steps after the indicated number of ordinary steps in that gap.

```math
1,2,4,6,8,10,12,14.
```

A digit initially of the form $a+v(2^n-1)$ traverses the following values over the inserted steps.

```math
a+u(2^j-1)+v(2^n-2^j),\qquad 0\le j\le n .
```

For $j<n$, substitute $i=2^j-1$ and $q=2^n-2^{j+1}$. Both are nonnegative. Check one affine column addition in base $(2M-1)+2Mi+Mq$. Each digit's constant term must be legal. Its two slopes must lie between zero and the corresponding base slopes. An unequal mirror pair with strict constant comparison and weak slope comparisons rules out a palindrome. This proves [each inserted stretch](../formal/ScaleStretch.lean) at once.

## 3. Shorter examples

Two other formulas use only 13 or 15 digits. Both give eight tight gaps. The first works for $L\ge7$, with lengths $L,L,L+1,L,L,L,L,L$ and no palindrome through $8L+1$. The second works for $L\ge5$ and has the schedule of Section 1, including the single palindrome at $2L$.

```math
\begin{aligned}
X_{13}&=[1,b-2,b-1,b-1,b-38,0,b-95,112,b-1,b-1,b-1,b-1,0],\\
X_{15}&=[1,0,b-3,b-7,b-1,0,b-25,6,b-1,20,b-1,b-1,b-1,0,0].
\end{aligned}
```

[Python](../scripts/scale_digits.py) checks the two short formulas with the same affine method, from exponents 19 and 16 respectively, and checks every smaller applicable exponent by ordinary integer addition. The [dual kernel replay](../results/scale_digits_lean.json) covers the general paired inputs and arbitrary centers. The [direct checks](../results/scale_digits.json) include 41 pairs of integers. No claim of minimal width is made.

```sh
python3 scripts/scale_digits.py --lean
```
