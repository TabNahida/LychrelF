# How a longer time period forces a larger denominator

**English** · [简体中文](uniform-period.zh-CN.md) · [Topic index](topics.md)

We prove the [spacing theorem](uniform-spacing.md) for $g$ repetitions of a group with $s\ge2$ ordinary rows. Put $a=2^s$ and $D=a-1$. Work with rational numbers modulo one. Write $Y_h(i)$ for the class of $y_{h,i}$, the normalized difference of the two offsets. Its order is the denominator in lowest terms.

```math
Y_h(i+1)=a(Y_h(i)+Y_{h-1}(i)),\qquad Y_0=0,\qquad Y_1=1/D .
```

Prove by induction on $d$ that $M_d/M_{d-1}\ge D$ and no $Y_d(i)$ is zero. The first layer is immediate. At depth $d$ the least time period $t$ of $Y_d$ is a multiple of every earlier period. Indeed multiplication by $a$ is invertible on these odd-order classes, so one can recover $Y_{h-1}$ from $Y_h$.

If $t=1$, all layers are constant modulo one. Thus $D Y_h=-aY_{h-1}$ for $h\ge2$. Starting at $1/D$, the order at layer $h$ is $D^h$. Indeed the right side has order $D^{h-1}$, so every prime of $D$ must contribute its full additional power in the order of $Y_h$. This gives the equality case.

## 1. The first change under a shorter shift

Suppose $t>1$. Let $q$ be its largest prime factor, $T=t/q$ and $A=a^T$. Take the first layer $k$ on which shifting by $T$ changes the classes. Thus $2\le k\le d$. Put $\delta_i=Y_k(i+T)-Y_k(i)$. The earlier layers cancel, so $\delta_{i+1}=a\delta_i$. All differences have the same odd order $N>1$. Summing around the $q$ shifts gives

```math
N\mid 1+A+\cdots+A^{q-1}.
```

A prime $p\ne q$ of this sum has $A$ of order $q$ modulo $p$, hence $p\equiv1\pmod q$ and $p>q$. In particular $p\nmid t$. If the odd prime $q$ itself occurs, then $A\equiv1\pmod q$ by Fermat's theorem. Substituting $A=1+qv$ shows that the sum is congruent to $q$ modulo $q^2$. For $q=2$ use the oddness of $N$. Consequently

```math
N=P\ \text{or}\ N=qP,\qquad
P=\prod_{p>q}p^{v_p(N)} .
```

The [carry argument](uniform-carries.md) rules out $N=q$ using only the induction hypotheses at depths below $d$. Therefore $P>1$.

## 2. Every prime in P contributes again at the last layer

Fix $p\mid P$. It divides $a^t-1$ but does not divide $a^T-1$. Unrolling the recurrence through $T$ groups shows that the orders before layer $k$ have no factor $p$. In detail, the following binomial expansion holds at any length $n$. With $n=T$ before layer $k$, induction gives orders dividing $(a^T-1)^h$.

```math
Y_h(i+n)=a^n\sum_{j=0}^{\min(n,h-1)}
\binom nj Y_{h-j}(i).
```

At layer $k$ the exponent of $p$ in the denominator is the same for all $i$ by the one-step equation. It is at least $v_p(N)$ because the difference has order $N$. At every subsequent layer set $n=t$ in the expansion and move the term $j=0$ to the left.

```math
(1-a^t)Y_h(i)=a^t t Y_{h-1}(i)+a^t
\sum_{j=2}^{\min(t,h-1)}\binom tj Y_{h-j}(i).
```

The first term on the right has strictly greater denominator exponent than all others since $p\nmid at$. It survives addition. Hence the exponent increases by $v_p(a^t-1)\ge v_p(N)$ at every layer. This proves $P\mid M_d/M_{d-1}$ and proves that no $Y_d(i)$ vanishes. In particular all rows at the new depth have matching outgoing carries, by the [boundary lemma](uniform-carries.md).

## 3. Fitting q points in a short interval

The earlier layers repeat under $T$, including the actual carries they determine. The [carry argument](uniform-carries.md) gives $R_{k-1,i+T}=R_{k-1,i}$ and $y_{k-1,i+T}=y_{k-1,i}$. Now $L_{k-1,i}=2R_{k-1,i}+f_{k-1,i+1}$. The last bit can change by at most one. Taking the greatest spread of $y_k$ over indices congruent modulo $T$, say $w$, gives $aw\le w+1$, hence $w\le1/D$.

At indices $i,i+T,\ldots,i+(q-1)T$ the $q$ classes are distinct. Indeed a return after $0<l<q$ shifts would make $1+A+\cdots+A^{l-1}$ divisible by $p\mid P$, although $A$ has order $q$ modulo $p$. The $q$ values lie on a translate of the grid of step $1/N$. Therefore $N\ge(q-1)D$.

If $N=P$ this gives $P\ge D$. Otherwise $N=qP$ with $q\ge3$. Suppose $P<D$. In units of $1/N$ the spread is less than $q$, so the $q$ values occupy **consecutive** grid points. Choose neighbors and advance one group. Their difference in grid units is now congruent to $a$ up to sign modulo $N$, but its absolute value is at most $q-1$. This is impossible. Indeed $P\ge q+1$, $D\ge q+2$ and

```math
a=D+1>q-1,\qquad N-a\ge(q-2)D-1>q-1.
```

Thus $P\ge D$ in all cases. Every prime of $P$ is coprime to $D$ since it does not divide $a^T-1$. Thus $P$ cannot equal the lower bound. This completes the induction.
