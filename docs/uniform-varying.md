# The smallest gap when the carry record changes between rounds

**English** · [简体中文](uniform-varying.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Let $s,d\ge2$, $a=2^s$ and $D=a-1$. Use the [equal-interval problem](uniform-spacing.md), now allowing any number of rounds but requiring that the weighted record **varies from one round to another**. Within each round the two bases still share the record. The minimum difference between bases is

```math
\begin{cases}
21 & (s,d)=(2,2),\\
(a+1)D^d & \text{otherwise}.
\end{cases}
```

At depth one the record cannot vary. At greater depths the [two-round construction](uniform-examples.md) gives the second line. The exception needs just three rounds. In particular the basic lower bound $D^d$ on spacing is not a general divisibility claim.

## 1. A difference of 21 instead of a multiple of nine

The following two five-digit inputs return to their own first and last two digits at step nine. Each round has growth pattern `001`. In the order starting with the last growth the pairs $(K,L)$ are $(5,1)$ in the first layer and $(11,2),(4,2),(5,3)$ in the second. The second normalized offsets are $5/21,6/21,10/21$. They force the base difference to be divisible by 21. The congruence on the base is $b\equiv8\pmod{21}$.

```text
71    1 23 62 17 22
92    1 30 81 22 29
```

## 2. The first nonconstant layer

Use $y_h,Y_h,M_h$ from the [period argument](uniform-period.md). Let $k$ be the first layer where the classes $Y_k$ vary, and $t>1$ their least period. This layer exists. If the classes were constant at all depths, the [carry reconstruction](uniform-carries.md) with shift one would make every weighted pair constant. Through depth $k-1$ all offsets are constant in time and $M_{k-1}=D^{k-1}$. In particular $\alpha=y_{k-1}$ has denominator exactly $D^{k-1}$.

All outgoing bits align. Write $R=R_{k-1}$, constant in time, and $f_i=f_{k-1,i}$. The offset at layer $k$ repeats exactly after $t$ groups. To see this, changes under that shift are integers whose maximum absolute value is at most $1/D$. Solving the recurrence gives a constant plus a repeating radix-$a$ fraction in the two digits zero and one.

```math
y_{k,i}=\frac{2R-a\alpha}{D}+w_i,\qquad
w_i=\sum_{j\ge1}\frac{f_{i+j}}{a^j}.
```

The constant has denominator $D^k$. Each $w_i$ has denominator dividing $a^t-1$ and lies in $[0,1/D]$. By the period proof some divisor of $M_k$ coprime to $D$ strictly exceeds $D$. It is odd, hence at least $a+1$. If the denominator $D^k$ survives, we have the desired lower bound already. Subsequent layers multiply the spacing by at least $D$.

## 3. When part of the denominator cancels

For any prime $p\mid D$, the binomial expansion gives $v_p(a^t-1)=v_p(D)+v_p(t)$. Indeed raising a number congruent to one modulo $p$ to a power coprime to $p$ preserves the valuation of its difference from one. Raising it to the odd prime $p$ increases that valuation by one. Thus cancellation requires $v_p(t)\ge(k-1)v_p(D)$ for some such prime. This excludes $t=2,4$.

Let $N$ be the common denominator of the differences $w_i-w_0$ and $U$ the part of $N$ coprime to $D$. Here $M_k$ is divisible by $U D^{k-1}$. The differences are multiples of $D/(a^t-1)$ since rotation preserves the sum of the digits. By the preceding valuation formula $N/U$ divides $t$.

If $t\ge5$, choose $l$ with $2^l<t\le2^{l+1}$. Two distinct rotations agree on their first $l$ digits. Their distance is at most $1/(Da^l)$ and at least $1/N$. Thus

```math
U\ge\frac{Da^l}{t}\ge \frac{Da^l}{2^{l+1}}.
```

For $a\ge16$ this gives $U\ge D(a+1)$ already at $l=2$. For $a=8$ the same holds for $l\ge3$. With $a=8,l=2$ cancellation requires $t=7$, giving $U\ge64>63$. If $t=3$, the nonconstant digit word has one or two ones. Its rotations give $N=a^2+a+1$. Cancellation requires $k=2$ and $v_3(D)=1$. Only a factor three can be lost from $D^k$, while $U=(a^2+a+1)/3\ge3(a+1)$ for $a\ge16$. The case $a=8$ has $3\nmid D$.

## 4. The smaller multiplier four

For $a=4$ a cancellation at $k\ge3$ needs $9\mid t$. For $9\le t\le16$ only nine is possible, giving $U\ge192/9>15$. For $t\ge17$ the displayed bound is at least 24. Both give $M_k\ge5\cdot3^k$.

Only $k=2$ with $3\mid t$ remains. The largest prime of $t$ is at least three, so the [new prime](uniform-period.md) is at least seven. Thus $M_2\ge21$. If $d\ge3$ the next time period is still a multiple of three. The same argument gives $M_3\ge7M_2\ge147>135$. This leaves only the stated exception.
