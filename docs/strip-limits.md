# Exact lengths of two periodic output strips

**English** · [简体中文](strip-limits.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** In base ten, a 3-cycle and a 5-cycle can face each other for **28 digit pairs** after reverse addition. The 29th pair is impossible. In base three the maximum falls to **20**. Both bounds hold for all integers, at every starting depth.

## What is maximized?

Take a positive integer $n$ of width $D$ in base $b$, with $b\ge3$. Reverse its ordinary digits and add. Index the slots of the sum **from the units**, with index 0. Choose a depth $j\ge0$. Read the digits at $j+i$ and $D-1-j-i$ for $0\le i<m$, with $2(j+m)\le D$. A possible overflow at slot $D$ is excluded.

Both readings must be prefixes of infinite words with prescribed **least** periods $u,v\ge2$. The words, $n$, and $j$ may vary. The period condition concerns the infinite extensions even for short prefixes. Call the largest possible $m$ the limit $M_b(u,v)$.

If $\gcd(u,v)>1$, [every finite length is possible](strip-periods.md). Otherwise the table is exact. Reversing the finite match and swapping sides exchanges $u$ and $v$, so take $u<v$. For $u=2$, $v$ is odd.

| Coprime periods | Base and parity | $M_b(u,v)$ |
| --- | --- | ---: |
| $u\ge3$ | $b=3$ or $uv$ even | $uv+u+v-3$ |
| $u\ge3$ | $b\ge4$ and $uv$ odd | $uv+2(u+v)-3$ |
| $u=2$ | $b=3$, $v\equiv1\pmod8$ | $2v+1$ |
| $u=2$ | $b=3$, $v\not\equiv1\pmod8$ | $2v+3$ |
| $u=2$ | $b\ge5$, $v=3$ | $5$ |
| $u=2$ | All other $b\ge4$ | $v+4$ |

Every admissible $m$, including the maximum, has a witness of width $2m+6$ at depth two with **no overflow**. This is a uniform construction. The witness need not have the shortest possible width.

## A decimal example

The lines below give $n$ and its sum with its reversal. Read inward after skipping two digits at each end of the second line. From the right one gets 28 digits of `211` repeated, from the left 28 digits of `11122` repeated.

```text
19111219111909119909199909999900211220212020220020300020000010
20111221112211122111221112211101211211211211211211211211211201
```

## Constructing the two long cases

Take $u,v\ge3$ coprime. Choose $0<r<u$ and $0<s<v$ with $us-vr=1$ by inverting $u$ modulo $v$. Put $N=uv+u+v$ and define

```math
A_i=\left\lfloor\frac{(i+1)r}{u}\right\rfloor,\qquad
B_i=\left\lfloor\frac{(i+1)s-1}{v}\right\rfloor,\qquad
F_i=B_i-A_i.
```

For $t=i+1<N$ we have $F_i\in\lbrace0,1\rbrace$. Indeed $ts/v>tr/u$ and $B_i$ is the largest integer strictly below $ts/v$. If $B_i\ge A_i+2$, then $ts\ge v(A_i+2)+1$ and $tr\le u(A_i+1)-1$, giving $t=u(ts)-v(tr)\ge N$.

For $m=N-3$, use the following low and high words and boundary carries.

```math
L_i=A_{i+2}-A_i,\qquad H_i=B_{i+2}-B_i,\qquad
c_i=F_i,\qquad d_i=c_{i+1}.
```

Then $H_i-L_i=c_{i+2}-c_i$, which gives the [two column equations](strip-periods.md). The common input sum is $q_i=L_i+b c_{i+1}-c_i$. Even at $b=3$ it lies between 0 and $2b-2$. When $L_i=0$, the first step of $A$ is zero so $c_{i+1}\ge c_i$. When $L_i=2$, that step is one so $c_{i+1}\le c_i$.

For $b\ge4$ and $w=uv$ odd, use $m=w+2(u+v)-3$. Set $J_i=(i+w-1)/2$ for even $i$ and $J_i=(i-1)/2$ for odd $i$. Use

```math
L_i=1+A_{J_i+1}-A_{J_i},\quad H_i=1+B_{J_i+1}-B_{J_i},
\quad c_i=F_{J_i},\quad d_i=c_{i+1}.
```

We have $J_{i+2}=J_i+1$, so the same column equations hold. Both digits lie in $\lbrace1,2\rbrace$. For $0\le i\le m+1$ we still have $J_i+1<N$.

For a jump of size 1 or 2 the larger increment occurs on a nonempty proper interval of residues of the numerator. Addition of $r$ modulo $u$ visits every residue. A translation preserving that interval must fix its first point, so the least period is $u$. The argument for $v$ is identical. In the second construction $2J_i\equiv i-1\pmod w$, so the interleaving preserves both periods, and the odd subsequence recovers the original increments.

## Verification and scope

See [the upper bounds](strip-parity.md) and [the period-two exception](strip-two.md). [FareyActual.lean](../formal/FareyActual.lean) connects all cases to the digits of ordinary integers. The [replay](../results/strip_limits_lean.json) checked 5,753 declarations in both kernels. Each kernel rejected a corrupted proof of `Ribbon.Farey.integerRule`. For periods of at least three, the [classification of equality](strip-shapes.md) also lists all possible pairs.

The [native census](../scripts/strip_limits.cpp) enumerates low words, the four boundary states and all legal high prefixes through one high period. It then extends the two fixed words to failure. In the [164 cases checked](../results/strip_limits.json), 545,677,436 primitive pairs with their starting states reached this first period. Python also verifies 1,445 actual additions in bases 3, 4, 5, 10 and 257.

```sh
xmake -b strip_limits
python3 scripts/strip_limits.py --search --lean
python3 -m unittest tests.test_strip_limits
```

In a proposed growing-word return this gives a finite cutoff for incompatible periodic ends. It says nothing by itself about survival past the next addition or the existence of decimal Lychrel numbers.
