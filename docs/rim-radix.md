# Reading the base of an alternating return from carry counts

**English** · [简体中文](rim-radix.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Erase all the digits, including the base. Keep just four carry counts per layer of an alternating return, reading in from the ends. If we know which two cuts agree, **the base is unique**. In fact a [short prefix](rim-prefix.md) suffices even without a repetition. The counts can forget which time slot contributed each bit.

For [other growth schedules](cadence-radix.md) a weighted record gives a related uniqueness theorem. A [uniform finiteness bound](cadence-limit.md) also applies to words with any number of growing blocks.

## 1. An example

Consider $2g$ additions in base $b\ge5$, alternating an ordinary step and a step that grows by one digit. At each depth count the low and high carry bits in the $g$ ordinary additions, then in the $g$ growing additions. The first record of the [survey](../results/rim_radix.json) gives these counts $(C,R,E,H)$ in order, with equal cuts at 8 and 9.

```text
depth    0     1     2     3     4     5     6     7     8     9
C R E H  0002  0220  2002  0220  2200  2002  0022  0020  0220  0220
```

A prime denotes the next cut. Start with $F=K=0$ and apply the two recursions.

```math
\begin{aligned}
F'&=-2F+C-R+H-E',\\
K'&=-2K+C'+R+2E'-H.
\end{aligned}
```

For equal cuts at depths $s<t$ the answer is

```math
b=1+\frac{3(F_t-F_s)}{K_t-K_s}
  =1+\frac{1950}{78}=26.
```

Equality of cuts includes a high-side digit offset in each growing step. Equality of counts alone does not certify this. The inversion gives one necessary base for a proposed record. Verifying an infinite Lychrel family also requires the middle and a mismatch at every phase. Compare the [separate inversion for a shift](carry-inversion.md).

## 2. What the counts measure

Use the [exterior equations](end-recurrence.md) with the pair sums closed in time. Number the ordinary–growing groups cyclically by $i$. At depth $j$ in one group write $c,r$ for the low incoming and high outgoing ordinary carries. Write $e,f$ for the corresponding growing carries. The next inward bits are $c',r',e'$. Each uppercase count sums one bit over all groups. In the growing step the leading one shifts the high side. Store $z$, the buffered high output digit minus $f$. At the outer cut $(c,r,e,z)=(0,0,0,0)$ and $f=1$.

If the input sum is $q$, the ordinary output digits sum to $u$. The two growing outputs sum to the next group's input $q_+$. All four displayed digits lie between zero and $b-1$.

```math
\begin{aligned}
u&=(q+c-bc')+(q+r'-br),\\
q_+&=(u+e-be')+(z+f),\qquad z'=u-bf.
\end{aligned}
```

Put $n=b-1$. At a cut let $W$ be the sum of $z+e-c+r$ over the groups. Substitute the two equations and cancel the sum of $q_+-q$. This gives the first line below. The second follows by induction from the empty cut.

```math
\begin{aligned}
W'&=-2W-3(C-R+H-E')+n(C'+R+2E'-H),\\
W_j+3F_j&=nK_j.
\end{aligned}
```

Thus equal weights give the stated ratio whenever the divisor is nonzero. The [prefix argument](rim-prefix.md) shows that $F_j$ takes a new extreme value at every depth from two on. At the first cut $W_1=ng>0=W_0$. Hence both differences in the ratio are nonzero. The same proof gives an explicit bound on the base, at fixed depth of entry $s$ and return $t$.

```math
b-1\le 3g\left(2^{\max(0,t-1)}+2^{\max(0,s-1)}-2\right).
```

## 3. Reproduction

The [program](../scripts/rim_radix.py) reconstructs the carries by ordinary digit addition and checks the full cut before erasing digits. All **177** records in **175** bases recover the original radix. There are **8,715,696** opposite pairs across the additions. Both [base-197 examples](triple-197.md) use three different layers in the loop. The [Lean theorem](../formal/RimCounts.lean) starts from the [column equations](../formal/RimGroup.lean). The [replay](../results/rim_radix_lean.json) checks the general results in Lean and Nanoda.

```sh
python3 -B -I scripts/rim_radix.py
python3 -B -I scripts/rim_radix.py --lean
```
