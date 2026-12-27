# How many layers identify the base?

**English** · [简体中文](rim-prefix.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Start at an exterior cut with $g\ge1$ groups, each an ordinary step followed by a growing one. Use the [four counts and two recursions](rim-radix.md). In base $b\ge5$ the first $d$ layers identify the base as soon as

```math
2^{d-2}\ge b^2.
```

In particular $2\lceil\log_2 b\rceil+2$ layers suffice. We use the two updates per layer, including the two incoming low carry totals on the last cut, with no hint of where a loop might start. A finite path suffices. For $k\ge6$, [adjacent bases](rim-neighbors.md) just below $2^k$ can agree through $2k-1$ layers, so the factor two is optimal.

## 1. A decoder without a known upper bound

The buffered high digit minus its carry lies in $[-1,b-1]$. Thus $-2g\le W\le (b+1)g$. Substitute into $W+3F=(b-1)K$. At any depth the true $b$ lies in the interval of integers $m\ge5$ satisfying

```math
\left|(m-1)(2K-g)-6F\right|\le g(m+3).
```

The decoder stops when this interval contains a single integer. In the [177 checks](../results/rim_radix.json) it stops after **10 to 33** layers. For base 90866 it needs 33, far short of the 23,961 pairs before the known loop. In base 26 it needs one more layer than using the known equal cuts at depths 8 and 9.

## 2. Three forced layers

Use the group notation of the [derivation](rim-radix.md). Subscripts $+$ refer to the next time group. In group $i$ at depth $j$ set $v_j=f-e'$ and $D_j=c-r_++v_j$. The dependence on $i$ is suppressed. Define $P_0=0$ and $P_{j+1}=-2P_j+D_j$. The sum of the $P_j$ over groups is $F_j$. We prove

```math
D_0=0,\qquad D_1=-1,\qquad 0\le D_2\le1.
```

At the first layer $r=c=e=0$ and $f=1$. Every $q$ is at most $n=b-1$. The high carried digit forces $u\ge n$. Equality would give $q_+=b$, so $e'=1$ and $q_+=2q+r'-n$. The deficits $x=n-q$ satisfy $x_+=2x-r'$. A deficit above one would increase without bound. Zero forces another zero with $r'=0$.

In the zero case the next layer has $(c,r,e,z)=(0,0,1,n-1)$ in every group. Hence $n-1\le q\le n$. The ordinary sum is at least $2n-2$, so $e'=f=1$ and $q_+=u>n$, impossible. The deficit is therefore one throughout. This gives $D_0=0$ and the second layer starts with $(0,1,1,n-2)$.

Now all $q\ge n$. Here $u=n$ would give $q_+\le n-1$, so the two overflow carries agree. Also $q=n$ would force $u=n$. Thus $c'=1$, $D_1=-1$ and $0\le z'<n$. At the third layer $c=1$. If $v_2=-1$, then $q_+=z<n$, forcing $r_+=0$. If $v_2=1$, then $q_+=b+z\ge b$, forcing $r_+=1$. The bound on $D_2$ follows.

## 3. Unequal carries cannot cancel the drift

Always $|D_j|\le2$. If $D_{j+1}=2$, the column rules give $v_{j+1}=1$, $r_+=0$ and $q_+=b+z\le n$ on that layer. Hence $z=-1$ there and the incoming low overflow carry is zero. This requires $v_j=1$, so $D_j\ge0$. For $D_{j+1}=-2$ the same reasoning gives $z=n$, incoming bit one, $v_j=-1$ and $D_j\le0$. This is the [split calculation](../formal/RimGroup.lean).

Starting with $P_2=-1$ and $P_3\in\lbrace 2,3\rbrace$, signs alternate. We have $P_4\le-3$ because $D_3=2$ would force $v_2=1$ and $D_2=1$. For $j\ge3$,

```math
2^{j-3}+1\le |P_j|\le2^{j-1}-1.
```

Induct one step when $|D_j|\le1$. For a correction of magnitude two use $P_{j+1}=4P_{j-1}-2D_{j-1}+D_j$. If the last correction opposes $4P_{j-1}$, the preceding term helps or vanishes, and conversely for the upper bound. The two-step error in the relevant direction is therefore at most two. Also $|D_j-D_{j-1}|\le3$, so the full two-step error is at most five. Since $4x-5>x$ for $x\ge2$, each new score from depth two is strictly outside the preceding range. All groups have the same sign at a given depth, so the bounds add.

## 4. Uniqueness

At depth $d$, use $6|F|\ge g(6\cdot2^{d-3}+6)$ and the interval test for $b$. Together they imply $|2K-g|>g(2b+7)$, since $3b^2+6-(b+3)-(b-1)(2b+7)=(b-3)^2+1$. If $m\ne b$ also passed, subtraction would give

```math
|m-b|\cdot|2K-g|\le g(m+b+6)\le g|m-b|(2b+7),
```

a contradiction. The [finite-prefix theorem](../formal/RimCounts.lean) compares two paths with the same updates. The [interval proof](../formal/RimPrecision.lean) rules out even an arbitrary second integer in the interval.
