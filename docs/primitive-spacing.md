# A sharp gap of 3ᵈ from d layers of carries

**English** · [简体中文](primitive-spacing.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Consider the [weighted carry records](cadence-radix.md) of two bases. Each growth has at least one ordinary step after it and some growth has at least two. Suppose the cyclic list of these gap lengths is **primitive**, meaning that its rotations are distinct. If the first $d$ layers agree and the bases differ by $M>0$, then

```math
M\ge 3^d.
```

The exponent no longer depends on the number of growths. A search interval narrower than $3^d$ can contain at most one answer. This improves the [all-schedule estimate](cadence-spacing.md) for primitive lists. The bound is sharp for every positive depth, even when **all carry bits** agree and the matching ends come from [actual integers](spacing-construction.md).

## 1. The initial slopes distinguish rotations

Write $s_i$ for the ordinary steps after growth $i$, with indices modulo the number of growths $g$. Define

```math
a_i=2^{s_i},\qquad D=2^{\sum_i s_i}-1,\qquad
a_i A_i-A_{i+1}=D,\qquad H=\frac{D}{\gcd(D,A_0)}.
```

The solution has $0<A_i<D$. The [first-row bounds](cadence-radix.md) give the weak upper inequality. Equality would force every later $A_i$ to equal $D$ and every $a_i$ to equal two. From $D<a_i A_i<2D$ there is only one possible power of two $a_i$. Knowing $A_i$ thus determines $s_i$, then $A_{i+1}$ and the entire rotation.

All $H A_i/D$ are integers strictly between zero and $H$. For a primitive list they are distinct, so $H>g$. In particular $D\nmid g A_0$. The [rotation proof](../formal/CadenceRotations.lean) and the [factor selection](../formal/CadenceFactors.lean) use just this last obstruction.

## 2. Growth of a prime power

For any odd prime $q$ write $e=v_q(D)$, $h=v_q(g)$, $u=v_q(A_0)$. Whenever $e>h+u$, the following [divisibility](../formal/CadenceGain.lean) holds even without primitivity.

```math
q^{e-u+(d-1)(e-h)}\mid M .
```

For a primitive list, some prime dividing $D$ works by Section 1. It is at least three and the exponent is at least $d$. In fact if $Q=D/\gcd(D,g A_0)$, multiplying the bounds for these primes and using $H\mid M$ gives $H Q^{d-1}\mid M$.

For $(4,1,1)$ we have $D=63$, $g=3$, $A_0=7$. No divisor of 63 greater than one is coprime to $g A_0$. Taking $q=3$ still gives $3^{d+1}\mid M$. Through 16 steps this list and its rotations are the only three out of 1,553 primitive ordered lists where the earlier coprime test supplies no factor.

## 3. Why each extra layer costs another power

Use the [integer numerators](cadence-spacing.md) $P_{j,i}$ of the offset slopes at depth $j$, over $D^j$. Set $N_n=P_{n+1,0}$ and $F(X)=\sum_{n\ge0}N_n X^n$. Then $N_0=A_0$. A step in the time cycle multiplies the coefficient sequence by $a_i(1+DX)$, up to multiples of $D^{n+1}$ in degree $n$. This precision is preserved by the next multiplication. After [one full turn](../formal/CadenceFold.lean) the coefficient of $X^n$ in

```math
\big((D+1)(1+DX)^g-1\big)F(X)
```

is divisible by $D^{n+1}$. For $n\ge1$, divide by $D$ to obtain

```math
N_n+(D+1)\sum_{k=1}^{\min(n,g)}\binom{g}{k}D^{k-1}N_{n-k}
\equiv 0 \pmod{D^n}.
```

Inductively $v_q(N_n)=u+nh$. The term with $k=1$ has exactly this valuation. For $k\ge2$, use $v_q(\binom{g}{k})\ge h-v_q(k)$. The extra valuation is at least $(k-1)(e-h)-v_q(k)>0$ because $q$ is odd. The modulus itself has valuation $ne>u+nh$. No cancellation is possible at the lowest power. Finally $D^d\mid M N_{d-1}$ by subtraction of integral offsets.

[Lean](../formal/CadenceMultiple.lean) proves the linear-term estimate by grouping repeated shifts in blocks of odd length. The [dual replay](../results/primitive_spacing_lean.json) includes the prime-power bound and the [uniform inequality](../formal/CadencePrimitive.lean). Multiplication over distinct primes and the matching constructions on the next pages are separate mathematical arguments.
