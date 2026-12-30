# A fixed neutral cut determines its own future

**English** · [简体中文](decimal-lock.zh-CN.md) · [Topic index](topics.md)

**Result.** Whenever a cut stays neutral, the pair sums outside it determine all later exterior digits, growth bits and readings through the end of that run. If it stays neutral forever, all these sequences are eventually periodic. No growth schedule is prescribed. The two 202-digit inputs used for [the SAC calculation](decimal-synthetic.md) attain the following sharp finite limits.

| Pair sums retained at each end | 79 | 80 | 81 |
|---|---:|---:|---:|
| Maximum consecutive neutral readings, starting at time zero | **106** | **108** | **110** |

For either input and any column of the table, the maximum is over all positive integers of sufficient width with those same initial pair sums. It permits arbitrary splits of the sums and an arbitrary middle, including changes of total length. The two displayed limits beyond 106 do not require the growth word to continue.

## 1. One step from the outside alone

Write $x_t=T^t(x)$ for decimal reverse and add, continuing through palindromes, and $w_t$ for its width. At a given time let $q_i$ be the sum of the two digits at depth $i$, counted from zero. A cut of depth $j$ follows the first $j$ pairs, with $1\le j\le w_t$. The two ends may overlap. Set

```math
d=10^{w_{t+1}-w_t},\quad M=10^j,\quad
F=\sum_{i<j}10^{j-1-i}q_i,\quad V=\sum_{i<j}10^i q_i .
```

Let $H,L$ be the first and last $j$ digits of the output in ordinary order, retaining any initial zeros in the last block. The [signed gate](decimal-panel.md) has high offset $a=F-dH$ and low carry $c=\lfloor V/M\rfloor$. Neutrality means $a=dc-1$. Hence

```math
F+1=d(H+c),\qquad L=V-Mc,\qquad M/10\le H<M .
```

For each $c$ the ranges of $F+1$ for $d=1$ and $d=10$ are disjoint. This gives at most one possible output, with divisibility by ten required at growth. The interior may still prevent that step. The output determines the next $j$ pair sums, so [induction](../formal/ResetStop.lean) applies to any two actual runs that remain neutral.

For the [two inputs](../formal/SignalExamples.lean), at the proposed extra row the outermost sum is at least ten. Growth is compulsory. Modulo ten the first equation then requires $q_{j-1}=9$, since $0\le q_{j-1}\le18$. The last pair violates this condition in [all six cases](../results/decimal_reset.json). [Lean](../formal/ResetWitness.lean) checks attainment and the universal upper bounds. The claim concerns these cuts. Other cuts can still certify later outputs.

## 2. The first and last sums can both be omitted

Read the low output digits in reverse order, giving $U$. Modulo eleven the internal carries cancel in opposite positions, so $U\equiv F+c$. With $F'=H+U$, this gives

```math
F'+1\equiv(d+1)(H+c)\pmod{11}.
```

[After one growth](../formal/ResetResidue.lean), $F+1$ is divisible by eleven for as long as the cut stays neutral. A flat step multiplies the residue by two. At each subsequent growth, $q_{j-1}=9$, and $9\le q_0\le18$. The missing residue class of $q_0$ modulo eleven is uniquely specified by the other sums. Thus for $j\ge2$ only $q_1,\ldots,q_{j-2}$ are needed at such a time.

Let $r=19^{j-2}$. Every five consecutive additions include growth. From each window $[5i+5,5i+9]$, $0\le i\le r$, select one growth time. Two selected states agree. Consequently, if neutrality persists forever, some $u<v\le5r+9$ have identical futures for the sums, growth and readings. For the actual exterior digits the equality starts one output later. With no omission, the [basic bound](../formal/ResetFinite.lean) is $v\le19^j$.

## 3. What remains after the SAC realization?

Suppose the [53-step growth word](decimal-projection.md) repeats. Its first step gains a digit. Sample at $53,106,\ldots,53(r+1)$. By [the sampled bound](../formal/ResetAnchor.lean), every permanent reading has a periodic tail with period at most $r$ **in blocks**. No two-sided extension of the original transient is assumed. Extend only the periodic tail in both directions.

Use $A=2^{11}11^{21}$, $B=5^{21}$, $P=A-Bz$ and $R=\mathbb Z[z,z^{-1}]$. In the compact group $X_P$ of the [original projection](decimal-synthetic.md), all these tails for a fixed $j$ belong to one finite subgroup. With $L_j$ the least common multiple of $1,\ldots,r$, the subgroup is the kernel of $z^{L_j}-1$ and its character group is

```math
R/(P,z^{L_j}-1)\simeq\mathbb Z/(A^{L_j}-B^{L_j})\mathbb Z.
```

Indeed $A$ and $B$ are units in this quotient. The two polynomials have no common irreducible factor since $A/B>1$. The module is finitely generated over the specified Laurent ring. Using the same rank-one reference lattice and rank-limit shift as before, [SAC II kills modules supported in codimension at least two](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5365-L5388). Thus the realized length of this entire finite quotient is **zero**. Its individual characters can be nonzero in ordinary arithmetic. The earlier length $\log A$ concerns the submodule generated by a finite difference padded with zeros, before imposing any time relation.

There is a direct finite check on the rate. Even allowing arbitrary growth, at most $18\cdot19^{j-1}$ distinct histories of any given length can stay neutral at a fixed $j$. An equality tensor on the admissible labels has rank their number. In the [two-site ATG comparison](decimal-synthetic.md) its value per block tends to zero whenever such records exist at all lengths. More generally a choice of initial depths bounded by $o(n)$ gives subexponentially many histories of length $n$, by summing the geometric bound. This also covers a different initial number at every length.

A neutral gate anywhere rules out a palindrome at the next output by [the digit criterion](../formal/SignalMirror.lean). A permanent one would therefore suffice for the positive-step definition of a decimal Lychrel number. We have proved restrictions on such a gate. Its existence remains open. [Propagation to deeper digits](decimal-reset.md) gives an additional consequence when a short pattern recurs.
