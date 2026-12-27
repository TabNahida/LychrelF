# Arbitrarily many consecutive palindromes before a shift

**English** · [简体中文](visit-chain.zh-CN.md) · [Topic index](topics.md)

For every $k\ge1$, there is a base $b$ and a **nonpalindromic nine-digit** integer $x$ such that $T_b^{k+3}(x)=bx$ and the intermediate palindrome times are exactly $1,\ldots,k$. This gives arbitrarily long strings of positive-time palindromes at fixed input width, with the base varying. See the [finite census](shift-visits.md) for small bases.

## The construction

Put $t=2^{k-1}$ and $m=8t$. Use the following parameters.

```math
\begin{aligned}
K&=2m^3-m^2-4m+2, &b&=mK+1,\\
A&=4m^3-9m, &C&=6m^3+m^2-12m-1,\\
B&=8m^3-14m.
\end{aligned}
```

Here and below a word is written from left to right. The first addition has no carries.

```math
\begin{aligned}
x&=[1,0,K-2,A,C,B,C,A,K-1],\\
y=T_b(x)&=[K,A,K-2+C,A+B,2C,A+B,K-2+C,A,K].
\end{aligned}
```

The first $k$ iterates are $y,2y,\ldots,ty$. Even after multiplying by $t$, each displayed digit of $y$ fits in one place. For example, at $k=2$ this gives $b=125985$ and the following input.

```math
[1,0,7872,16240,24639,32544,24639,16240,7873].
```

## The last three additions

For a word $d$ indexed $0,\ldots,8$ from the left, let $c_i$ be the carry **out** of column $i$, and set $c_9=0$. The new digit in that column is $d_i+d_{8-i}+c_{i+1}-bc_i$. A leading carry adds a tenth digit. Starting at $ty$, the three successive strings $c_0\ldots c_8$ are

```text
001111100
010111010
100000001
```

Substitution gives two nonpalindromes followed by the input with one zero appended. In the first new word the second digit exceeds its partner by one. In the second word the leading digit exceeds the last by one. To check all inequalities at once, substitute $t=n+1$ in the digit formulas. Each digit and its gap to $b-1$ has nonnegative coefficients in $n$. The [expanded digits](../formal/VisitDigits.lean) and the [induction over doublings](../formal/VisitChain.lean) give an integer proof in Lean.

## Why one intermediate nonpalindrome is unavoidable

Suppose $T_b^p(x)=bx$ with $p\ge2$. **Every** intermediate term is a palindrome if and only if $x$ itself is one. One direction follows from the [palindromic start theorem](pal-shift.md). For the converse write $r=p-1$, $m=2^r$ and let $D$ be the width. If every intermediate term is palindromic, none of the first $r$ additions carries, by the [column test](visit-search.md). The first column then gives $b=mK$ where $K$ exceeds the units digit of $x$ by one.

At cut $j$ read $h_j$ from the left of $x$ and $l_j$ from the right of $bx$, starting at index zero. Set $h_D=0$. In the final addition write $u_j$ for the carry out of the high column and $v_j$ for the carry into the low column. The two boundaries are $(h,l,u,v)=(1,0,1,0)$ and $(0,1,0,1)$. Let $s_j=h_j+l_{j+1}$. Then

```math
\begin{aligned}
ms_j+u_{j+1}&=bu_j+h_{j+1},\\
ms_j+v_j&=bv_{j+1}+l_j.
\end{aligned}
```

Since $ms_j$ and $b$ are multiples of $m\ge2$, the two outputs carry together, so $u_j=v_{j+1}$. Suppose at every cut $h_j\equiv u_j$ and $l_j\equiv v_j$ modulo $P$. This holds for $P=1$. Now $s_j\equiv2u_j$ and $K=s_0\equiv2$. The equations lift both congruences to modulus $mP$. Iteration forces equality, so $K=2$ and $b=2^p$. The [Lean proof](../formal/VisitLimit.lean) implements this argument.

For a nonpalindromic start this bounds the number of intermediate palindromes by $p-2$. The construction reaches $p-3$ for every $p\ge4$. In base 17 the delay $p=3$ attains $p-2$. These arguments leave the sharp bound for larger delays open.
