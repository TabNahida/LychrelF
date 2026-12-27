# The least affine return index is invariant along samples

**English** · [简体中文](slow-periods.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Let $b=2^r$ with $r\ge1$ and put $R=r+1$. Write $T$ for reverse-and-add, $D$ for the width of $x$ and $x_i=T^{iR}(x)$. At $D\ge4$, the [affine certificate](slow-returns.md) of positive index $h$ asks whether

```math
x_{2h}=P_h(x)=b^h x+(b+1)b^{D-2}b^h(b^h-1).
```

If any test passes, there is a unique least index $d$. The indices that pass are **exactly the positive multiples of $d$**. Moreover, every sample $x_i$ has the very same set of passing indices. In particular a trajectory already certified at some index cannot first acquire a shorter index later.

## 1. Subtract the two delays

For a number $y$ of width $w$ define $g(y)=(b+1)b^{w-2}-y$. If the test at $h$ passes, the sample widths are $D+i$ and the same test passes at every sample. Subtract the return equation from the new leading term of $g$. This gives

```math
g(x_{i+2h})=b^h g(x_i).
```

Conversely, once the widths are known, this equality at $i=0$ implies the test at $h$. If $k<h$ also passes, evaluate the equality for $k$ at $i=2(h-k)$. Cancelling $b^k$ proves the test at $h-k$. Subtraction gives the greatest common divisor, and repetition gives every positive multiple. The least index must divide all the others.

## 2. Transfer a later return backwards

Suppose $x$ passes at $h$ and $x_i$ passes at $k$. Choose a multiple $m$ of $h$ with $2m\ge i$. Transfer the second test forward to $x_{2m}$ and compare the two ways of computing the same quantity.

```math
b^m g(x_{2k})=g(x_{2k+2m})=b^k g(x_{2m})=b^k b^m g(x).
```

Cancellation proves that $x$ passes at $k$. The hypothesis that $x$ already passes some test matters. Uncertified ancestors may require an initial transient, and that part must still be checked for palindromes.

## 3. Convert a return to equal widths

Each $x_i$ has the form `10 C 00`. The operation $P_j$ inserts $j$ copies of $b-1$ after `10` and $j$ zeros before `00`. It commutes with complete rounds on this trajectory. For $0\le i\le h$ define $U_i=P_{h-i}(x_{2i})$ and for $i<h$ set $V_i=T^R(U_i)$. Then

```math
U_h=U_0,\qquad |U_i|=D+2h,\qquad |V_i|=D+2h+1,\qquad T^R(V_i)=P_1(U_{i+1}).
```

Here $|U|$ means the number of base-$b$ digits. If $U_0=U_1$, then $U_0=x_{2h}$ passes at index one. Section 2 transfers this to $x$. The [ring calculation](slow-rings.md) shows how far this contraction goes.

[Arithmetic proof](../formal/SlowPeriod.lean) · [Equal widths](../formal/SlowRing.lean) · [Lean and Nanoda replay](../results/slow_rings_lean.json)
