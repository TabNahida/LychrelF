# Reading a decimal carry record on a circle

**English** · [简体中文](decimal-coding.zh-CN.md) · [Topic index](topics.md)

The [53-step word](decimal-projection.md) has 21 gains and 32 flat steps. At a neutral cut, if the first sum inside stays different from nine, each gain flips the low carry. The 32 free bits admit an exact arithmetic encoding. There are two ways to read the same point, one from low carries at the cut and one from high carries one position deeper.

All blocks here begin at the following phase. We use $D=2^{32}$ throughout this note.

```text
10101001010100101000100010101001001110000111000110000
```

## 1. From two columns of carries to one identity

Let $q$ be the first sum inside the cut and $c$ the low carry. Call a path **active** while this sum avoids nine, including the final row on a finite interval. By the [column equations](decimal-entropy.md), $c$ is 1 for $q<9$ and 0 for $q>9$. On a flat step let $\delta$ be the high carry into this column from the inside. Put $\delta=0$ on a gain as a placeholder.

| Step | Next sum | Gate passed inwards |
|---|---|---|
| Flat | $2q-20+21c+\delta$ | $(-\delta,\lfloor q/10\rfloor)$ |
| Gain | $q-10+20c$ | $(q\bmod 10,\lfloor q/10\rfloor)$ |

These [two maps](../formal/CodeCell.lean) can also be written as $2q+1+\delta$ modulo 21 and $q+10$ modulo 20, respectively. For each fixed bit the map is injective on the allowed sums. Distinct sums cannot coalesce while reading the same bits.

Partition a block just after each flat step. Each group consists of zero or more gains followed by one flat step. Write $b$ for its first carry. A pair of gains restores the sum. An odd number puts the sum on the opposite side of nine. Hence a group sends $q$ to $2q-H(b)+\delta$ with

```math
H(b)=
\begin{cases}
20-21b & \text{even number of gains},\\
19-19b & \text{odd number of gains}.
\end{cases}
```

Number the groups $i=0,\ldots,31$ in time order. Pack the high bits into an unsigned word $\Delta_r$ and the costs from the low record into a signed integer $\beta_r$. If $Q_r$ is the first sum at time $53r$, iteration gives the [integer identity](../formal/CodePack.lean)

```math
\Delta_r=\sum_i 2^{31-i}\delta_{r,i},\qquad
\beta_r=\sum_i 2^{31-i}H_i(b_{r,i}),\qquad
DQ_r-Q_{r+1}=\beta_r-\Delta_r.
```

For now allow every low record respecting just the flips on gains. The values of $\beta_r$ form a complete residue system modulo $D$. Both slopes are odd. Take the parity to read the last free bit, subtract that cost, divide by two and repeat. More generally the last $h$ free bits of $n$ blocks determine, and are determined by, the residue modulo $2^h$ of the concatenated cost $\sum_{r=0}^{n-1} D^{n-1-r}\beta_r$, for $0\le h\le32n$.

## 2. What ATG and SAC II compute

At two sites $L,R$ compare identical low words of length $53n$. At a third site $O$ also record the last residue from Section 1. Relabel by free bits and permute the basis at $O$ by the proved bijection. The equality tensor is now a product of binary diagonals on two or three sites. The resulting code is a subgroup. In an ordinary spectral system on a whole Euclidean flat the [ATG Gaussian formula](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6991-L7048) gives, with normalized mean width $W$,

```math
(32n-h)W(L,R)+hW(L,R,O).
```

In particular, with $h=0$ and the two ends one unit apart the rate is 32 bits per block. Now use $R_0=\mathbb Z[z,z^{-1}]$ with $z$ advancing one block. The operator on the left of the integer identity is $P=D-z$. The quotient $M=R_0/(P)$ is finitely presented and torsion. As an ordinary ring it is $\mathbb Z[1/2]$. Use the [rank-one reference lattice and rank-limit shift of SAC II](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5283-L5314) for the exact realization $E$. The polynomial is nonzero and primitive. By the [Mahler length theorem](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5041-L5105) and the circle mean value formula,

```math
\ell(E(M))=\int_0^1\log|D-e^{2\pi i t}|\,dt
=\log D=32\log 2 .
```

This is the full rate allowed by the flip rule. The [local digit tests](decimal-entropy.md) lower the rate already at one column. The next two sections identify exactly how an arithmetic point retains information about these more restricted words.

## 3. A map onto the full compact group

The character group of $M$ has coordinates indexed by the powers of $z$. For any doubly infinite sequence of blocks respecting the flip rule define

```math
X_D=\{x\in(\mathbb R/\mathbb Z)^{\mathbb Z}:Dx_r=x_{r+1}\},\qquad
Y_r=\sum_{j\ge0}\frac{\beta_{r+j}}{D^{j+1}},\qquad
x_r=Y_r\bmod 1 .
```

The lift lies in $[-1,20]$ and satisfies $DY_r-Y_{r+1}=\beta_r$. Uniform convergence gives a continuous map commuting with the shift. **Every point has at least one and at most 22 preimages.**

To prove existence, choose any lift in this interval at the right endpoint of a finite window. Going left, the required congruence for $\beta_r$ selects a unique block because the residues are complete. Taking $(Y_{r+1}+\beta_r)/D$ keeps the lift in the interval, since $-(D-1)\le\beta_r\le20(D-1)$. Take a convergent subsequence on expanding windows by compactness. The bounded lift then equals the stated series. For the upper bound each right endpoint has at most 22 lifts, so at most 22 restrictions can occur on any finite window. Any 23 distinct sequences could be distinguished within one sufficiently large window.

For one-sided sequences keep only $x_0$ on the circle. All subsequent coordinates follow by multiplication by $D$. The same window argument works with left endpoint zero.

## 4. What actual digits add

Return to active paths. Telescoping the identity of Section 1 gives

```math
Y_r=Q_r+\sum_{j\ge0}\frac{\Delta_{r+j}}{D^{j+1}}.
```

There is no ambiguity from terminating binary fractions. Starting with any of the 18 allowed sums, keeping the high bit zero on every flat step fails by addition 76. The same holds for one. The [calculation](../scripts/decimal_collision.py) uses only the first column. [Lean](../formal/CodeConstant.lean) checks that even two full constant blocks are impossible. This excludes every eventually constant tail.

Consequently two one-sided records agree on the circle exactly when all their high bits on flat steps agree. Equivalently, there exists a bounded integer sequence $v$ satisfying

```math
\beta_r-\widetilde\beta_r=Dv_r-v_{r+1}\qquad(r\ge0).
```

Indeed equal circle coordinates give integral differences of the bounded lifts. Conversely the bounded solution to the real recurrence is unique by forward expansion, so an integral solution gives equality modulo one. The [integer equivalence](../formal/CodeBound.lean) and its [specialization to positive integers](../formal/CodeReal.lean) are checked independently of the real series. No assumption about a past extension is needed. For two-sided records apply the one-sided test starting at every block.

The difference of two distinct low records can still satisfy this test. [The exact threshold](decimal-collision.md) is seven consecutive inner columns. The distinction matters because the synthetic length cannot detect the finite group generated by the two-sided exceptions.
