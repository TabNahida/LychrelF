# Reading the phase from the high carry on flat steps

**English** · [简体中文](decimal-alignment.zh-CN.md) · [Topic index](topics.md)

Keep a neutral cut in the decimal [column model](decimal-entropy.md). Assume that the sum in the first column inside it never equals nine. Fix the following repeating growth word, with 1 denoting an extra digit.

```text
10101001010100101000100010101001001110000111000110000
```

A group consists of zero or more growth steps followed by one flat step. Record only the high carry entering that first column from the inside on the flat step. There are 32 such bits in 53 additions. If the group labels have been lost, can we tell which bit belongs to which group?

- **Nine columns suffice.** Any 767 consecutive bits from complete groups determine the first group index modulo 32. This is a sufficient length. Eight columns allow ambiguity even for an infinite record.
- **Seven columns already control periods.** The least eventual bit period, if it exists, is divisible by 32. Six columns admit a least period of 80.
- These statements apply to ordinary integers by the [end-of-input rule](decimal-padding.md). The counterexamples live in the strip with free boundary data. They do not assert that any decimal integer follows the pattern forever.

## 1. All ambiguities on two-sided records

Let $u$ shift a binary record one group to the left, $z=u^{32}$, and $Y_k$ be the set of doubly infinite records supported by $k$ columns with group zero at the origin. The columns must obey the [digit equations](decimal-panel.md) at every time. The last inner gate is free. At a gain the first sum changes by ten modulo twenty. At a flat it goes from $q$ to $(2q+1+\delta)\bmod 21$ with recorded bit $\delta$. Thus the group label, the first sum and the bit determine the whole first-column transition.

The table gives the cardinality of $Y_k\cap u^rY_k$. Offsets are modulo 32. For a negative offset the cardinality is unchanged.

| Offset up to sign | Seven columns | Eight columns | Nine columns | Least bit period if present |
|---|---:|---:|---:|---:|
| 7 | 2 | 2 | 0 | 64 |
| 12 | 2 | 0 | 0 | 64 |
| 16 | 10 | 0 | 0 | 160 |
| Other nonzero | 0 | 0 | 0 | — |

No three translates meet. No sum of two elements of $\{7,12,16,20,25\}$ lies in this set modulo 32. Across all 32 translates the numbers of binary records admitting two phases are therefore $16(4+4+10)=288$, $16\cdot4=64$ and zero. The factor 16 counts ordered phase pairs and divides by two.

If a two-sided record has period $p$ with $32\nmid p$, it belongs to a nontrivial intersection. The table forces its least period to be 64 or 160. Neither can divide such a $p$. For an eventually periodic one-sided record, shift by arbitrarily large multiples of both 32 and its eventual period. On each finite interval only finitely many column patterns occur. A diagonal subsequence gives a two-sided path for the periodic tail with the same least period. This proves the period claim.

## 2. Exhausting the offsets

1. Swap the two paths if necessary to leave $1\le r\le16$. Start their groups at zero and $r$. In five columns propagate both sets of possible four-sum vectors for 160 bits, requiring the same bit on both sides. Keep the central 64 bits, together with the two first sums at their start. Complementing all sums about nine and flipping the bits restores the omitted orientation.
2. Join windows at stride 32. Require the overlapping bits and the two first sums to agree at the join. Repeatedly remove windows lacking a predecessor or a successor. Each simultaneous deletion round costs another 32 bits of margin on either side.
3. Test each side separately on its own addition times with [layered graphs](decimal-laps.md). Use seven columns at lengths 64, 96 and 128, then eight and nine at 128. Each extension joins adjacent windows before the next test. Allowing fresh interior values at the ends can only enlarge the candidate set.
4. Every final nonempty graph at length 128 is a union of disjoint cycles. Both the prefix and suffix keys occur once each. The retained windows agree exactly with the rotations and complements of the [closed paths](../formal/CodeAlignment.lean). Thus every reported overlap is attained, and the relaxation leaves no extra bit record.

At offset 16 the seven-column counts after pruning are 30, 10 and 10. The eight-column test removes all ten. This is the largest required window, $128+2\cdot304=736$. At any unknown starting phase discard at most 31 complete groups to start the first path at group zero. Thus $736+31=767$ suffices at nine columns. With one free end the two-sided table alone would not justify this finite bound.

## 3. What ATG and SAC II measure

The [circle coding](decimal-coding.md) excludes eventually constant bit tails, so there is no ambiguity of binary expansion. At group $i$ read the future bits as a binary fraction $x_i$ modulo one. Then $x_{i+1}=2x_i$ modulo one. We work in the compact group of **all** such two-sided circle sequences, called the dyadic solenoid. The shift $u$ is invertible here. The allowed subset $Y_k$ need not be a subgroup.

**Finite comparison.** Let $F_k(m)$ count the records in $Y_k$ fixed by $z^m$, for $m\ge1$. Forget the phase label on all 32 copies. The number of distinct records becomes $32F_k(m)-A_k(m)$, where the brackets are indicators.

```math
A_7(m)=128[2\mid m]+160[5\mid m],\qquad
A_8(m)=64[2\mid m],\qquad A_k(m)=0\quad(k\ge9).
```

Indeed the exceptional periods in whole blocks are two and five, and there are no triple overlaps. When the set is nonempty relabel it by a cyclic group of the same size. Equality at two sites is a diagonal subgroup. In an ordinary spectral system on a whole Euclidean flat, at distance one and over any field, the [ATG Gaussian cut formula](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6991-L7048) gives the base-two logarithm of this count. For $k\ge9$ admitting all phases adds exactly five bits to comparison at a specified phase.

**Arithmetic realization.** On the full compact group the coordinate at zero generates the character module $M=\mathbb Z[u,u^{-1}]/(2-u)$. As an additive group this is $\mathbb Z[1/2]$. With $z=u^{32}$ the same group has the one-generator presentation $\mathbb Z[z,z^{-1}]/(2^{32}-z)$. Inverting $2^{32}$ also inverts two. Both are finitely presented torsion modules over their respective Laurent rings. Take one axis, the rank-one reference lattice and its rank-limit shift in [SAC II](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5041-L5105). The two linear polynomials are primitive. The Mahler length theorem gives $\log 2$ per group and $32\log 2$ per block, in natural units. These are lengths of the ambient system.

The ambiguous records across all phases generate a finite subgroup of order

```math
N_7=(2^{80}+1)(2^{32}+1),\qquad N_8=2^{32}+1,\qquad N_k=1\quad(k\ge9).
```

A periodic bit word of length $n$ and value $h$ has coordinate $h/(2^n-1)$. The [reduced denominators](../formal/CodeAlignment.lean) are $2^{32}+1$ and $2^{80}+1$, coprime. For odd $N$ the subgroup killed by $N$ is cyclic of order $N$, since doubling is invertible on its possible initial coordinates. This proves the claim. The character quotient is $M/N_kM$. Its annihilators $2-u$ and $N_k$ have no common irreducible factor. [Exact Laurent realization](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5283-L5324) therefore [kills this quotient](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5365-L5388). Equality on the entire generated subgroup still costs $\log_2 N_k$ under ATG. In particular the synthetic lengths alone cannot separate seven columns from eight.

## 4. Checks

[C++](../scripts/decimal_alignment.cpp) starts with four columns before adding a fifth. [Python](../scripts/decimal_alignment.py) starts with five and tests the last two columns of later lifts jointly. They agree on the sorted windows at every stage for all 16 offsets. The [report](../results/decimal_alignment.json) gives counts, margins and digests. [Lean and both replay kernels](../results/decimal_alignment_lean.json) check the seven closed paths, phases, least periods and denominators. The exhaustive exclusions are separate finite computations.

```bash
xmake -b decimal_alignment
python3 -I -B scripts/decimal_alignment.py --native --lean
python3 -B -m unittest tests.test_decimal_alignment
```
