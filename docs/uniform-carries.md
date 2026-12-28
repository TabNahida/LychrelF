# When disagreement at a carry can change the period

**English** · [简体中文](uniform-carries.zh-CN.md) · [Topic index](topics.md)

This is the boundary step of the [period proof](uniform-period.md). Keep $a=2^s\ge4$, $D=a-1$ and the [two bases](uniform-spacing.md) $b<B$, with $M=B-b$. The outer layer is numbered zero. At layer $h-1$ call a row aligned if its high outgoing bit equals its low outgoing bit. Thus $e'=f$ at a growth and $c'=r$ at an ordinary row.

## 1. Where a disagreement can occur

If the two outgoing bits disagree, the input sum at these slots must equal the base minus one. Indeed the two incoming bits differ by at most one. The outgoing bits agree between the two bases, so this happens in both. The input sums therefore differ by $M$. At a growth this makes $y_{h,i}$ integral. At an ordinary row the difference stays a multiple of $M$ through the remaining ordinary rows, so $y_{h,i+1}$ is integral.

Take $k$ from the period proof. For $1\le h<k$ the induction hypothesis excludes integral values, so every earlier row is aligned. Its records reduce to

```math
K=a(e+f)+C+R',\qquad L=2R+f_+ .
```

## 2. Recovering the earlier period in the actual digits

Suppose $Y_h$ for $h<k$ repeat under shift $T$. We need $y_{k-1}$ and $R_{k-1}$ to repeat exactly. Induct from $z_0=y_0=C_0=e_0=R_0=0$. Assume these five arrays repeat through layer $h-1$. The greatest absolute change of $y_h$ under shift $T$, say $w$, satisfies $aw\le w+1$ by the displayed form of $L$. The changes are integers, hence zero. The same equation now fixes $f_{h-1}$ under this shift. Alignment gives the repetition of $e_h,C_h$.

At either base the only part of $K$ still free to vary is $R_h\in[0,a-1]$. For $u_i=z_{h,i+T}-z_{h,i}$ we get $|u_{i+1}-au_i|\le a-1$, so $|u_i|\le1$ by taking a maximum. If $u_i=1$, every subsequent difference is at least one. If $u_i=-1$, every subsequent difference is at most minus one. Both contradict the zero sum of the differences around the cycle. Hence $z_h$ repeats and its equation forces $R_h$ to repeat. The induction covers all $h<k$.

## 3. A bound before the first change

Write $\alpha_i=y_{k-1,i}$. We show $-1/2<\alpha_i<3/2$. This holds at layer one. For any earlier layer $h$ let $E_h$ bound the absolute intercept $|z_{h,i}(B)-B y_{h,i}|$. At the first layer $K_{0,i}=a+R_{1,i}$, so the intercept lies in $[-(2a-1)/D,0]$. At the second layer $0\le K_{1,i}\le3a-1$, since $C_1=0$. Solving the offset equation backwards and taking maxima, the two terms from the preceding intercept and $K$ have opposite signs. We can use

```math
E_2=\frac{\max(a(2a-1)/D,3a-1)}{D}
\le\frac{11}{3}.
```

After this, $K\le4a-2$ gives $E_{h+1}=(a E_h+4a-2)/D\le(4E_h+14)/3$. Thus $E_h<3^h/2$ for $h\ge2$. By the induction hypothesis $B\ge M_h+2\ge3^h+2$. Apply $-1\le z_{h,i}(B)\le B-1$ at $h=k-1$ to get the claimed bound.

## 4. Why the difference cannot have order q alone

Assume $N=q$. Then $q$ is odd, $A\equiv1\pmod q$ and the $q$ values $Y_k(i+lT)$ with $0\le l<q$ form a full translate of the grid of step $1/q$. Work at layer $k-1$. Let $\gamma_i$ be the difference, divided by $M$, of the two input sums to the first ordinary row of group $i$.

```math
\gamma_i=\alpha_i+y_{k,i}+f_i-e_i' .
```

These numbers have odd denominators. At the first ordinary disagreement the normalized input must be one. If it followed any aligned ordinary row, this input would be twice an odd-denominator rational minus an even integer. It could not be one. Thus a group with an ordinary disagreement has $\gamma_i=1$ and $Y_k(i+1)=0$. Every group without such a disagreement satisfies

```math
a\gamma_i=\gamma_{i+1}-\alpha_{i+1}+e'_{i+1}+2R_i .
```

Using Section 3, $0\le R_i\le a-1$ and $e'\in\lbrace0,1\rbrace$, the minimum and maximum of this recursion, including the exceptional value one, give $-1/2<\gamma_i<5/2$. In each set of $q$ indices spaced by $T$, the spread is less than $3/2$. Indeed if the set contains a disagreement this follows from the value one. Otherwise $\alpha_{i+1},R_i$ are common across the set, so the spread is less than $(3+1)/a\le1$.

Apply the recursion once more to just the indices without disagreement. Their spread is less than $(3/2+1)/a\le5/8$. The full set has spread at least $(q-1)/q\ge2/3$ because the fractional parts are equally spaced. Every set must therefore contain a disagreement. Thus in the following set some $Y_k$ is zero. All $Y_k$ are multiples of $1/q$, so the backward equation in the period proof gives $M_k=q$. Since $D\mid M_k$ and $M_{k-1}\ge D^{k-1}$, this forces $D=q$ and $k=2$.

There is at most one disagreement index in a set, since only one fractional part of $\gamma$ can be zero. If $a\ge8$, the others have spread at least $(q-2)/q\ge5/7$, already impossible. Hence $a=4$ and $q=3$. Now $\alpha=1/3$ and $R=R_1$ is constant by Section 2 with shift one. The classes $Y_2$ increase by $1/3$ per group. Just before a disagreement with $\gamma_i=1$, the two preceding groups have nonintegral $\gamma$ and use the ordinary recursion. With $U=3\gamma_{i-2}\in\mathbb Z$ we get

```math
16U=30R+12e_{i-1}'+3e_i'-2 .
```

The right side cannot be divisible by 16. Parity forces $e_i'=0$, after which $R\in\lbrace0,1,2,3\rbrace$ and $e_{i-1}'\in\lbrace0,1\rbrace$ give residues $14,12,10,8$ or $10,8,6,4$. This excludes $N=q$ and finishes the boundary check.
