# Counting carry records that keep a digit sum away from nine

**English** · [简体中文](decimal-entropy.zh-CN.md) · [Topic index](topics.md)

**One extra column can change the answer.** On the 53-step pattern below, 746,165,704 carry records allow the first sum inside a neutral cut to avoid nine if we inspect one column. The count falls to **1,464,850** with four columns. We can also compute the exponential rate for arbitrarily many blocks.

```text
10101001010100101000100010101001001110000111000110000
```

## 1. What is counted

Repeat the displayed word $n$ times. Each 1 means that the decimal width increases by one. Use $d=10$ at such a step and $d=1$ otherwise. Record the low carry $c$ at a [neutral cut](decimal-lock.md), whose high offset is $dc-1$. A column consists of the time history of one pair of digits at equal depth from the ends.

For each of $k$ consecutive columns impose the [digit equations](decimal-panel.md). The input sum $q$ lies between 0 and 18. The output digits $h,l$ lie between 0 and 9. Use the right gate $(a',c')$ as the left gate of the next column.

```math
q+10a=dh+a',\qquad q+c=l+10c',\qquad
q'=h+l,\qquad -1\le a'<d,\quad c'\in\{0,1\}.
```

Let $C_k(n)$ count distinct strings of $53n$ carries for which the first column avoids nine at **all** times from $0$ through $53n$. Leave the final gate free. Time need not close up. No outer digits or meeting condition at the middle are imposed. A genuine integer [of any width](decimal-padding.md) gives such a path if its first sum avoids nine. Conversely, a path may not come from any integer.

When a record fails this test, a genuine run with that record must have sum nine by the final row. [Nine persists](decimal-reset.md) as long as neutrality continues. This gives a one-way test even when the record is not periodic.

| $k$ | $C_k(1)$ | $C_k(2)$ | Bits per block, rounded |
|---:|---:|---:|---:|
| 1 | 746,165,704 | 435,362,523,441,371,108 | 29.120074022 |
| 2 | 18,879,896 | 131,969,737,918,790 | 22.736836045 |
| 3 | 3,212,792 | 2,241,489,527,142 | 19.412090165 |
| 4 | 1,464,850 | 285,836,207,632 | 17.573188890 |

The [two 202-digit inputs](decimal-synthetic.md) illustrate the difference between a block and a concatenation. At depth 82 both second blocks are genuine examples with the first sum avoiding nine. For both inputs, each 53-step half of the record passes the four-column test in isolation. Joining the two halves of the **second** record already fails at two columns. On the **first** record, changing bit 38 of the second half alone makes that half pass three columns and fail four. The modified string is a test case with no claim of realization. Indices start at zero.

## 2. Counting each word once

At a first sum below nine the carry is 1. Above nine it is 0. Complementing each digit sends every sum to $18-q$ and reverses both carry choices. Thus we may start with carry 1 and multiply by two. At each time keep the **set** of all compatible vectors of $k$ sums. Form all successors, discard first sums equal to nine and split the remainder by whether the next carry changes. Reflect a changed set before storing it. The two labelled edges are counted separately even when their target is the same.

A word and its initial orientation now determine a single path up to the last step. At that step count one if any successor exists. Counting both outgoing choices instead gives a number between $C_k(n)$ and $2C_k(n)$. With growth, the carry must flip. The 21 gains and the final flat step leave exactly 32 freely selectable bits per block before applying any further digit constraints.

The [C++ enumerator](../scripts/decimal_entropy.cpp) stores explicit sets of base-19 integers. The [Python verifier](../scripts/decimal_entropy.py) uses digit tries and independent local transitions. They agree on every numbered edge, the size of every layer and its total number of vectors. The [report](../results/decimal_entropy.json) records the fingerprints and rational bounds.

## 3. The limiting rate and an isolated root

At two successive block boundaries the sets of vertices become identical. Match their names and let $T$ be the product of the 53 transition matrices in the repeating part. The row convention counts edges from an input to an output. Let $m$ be the size of this square matrix. All vertices are reached from the initial set. With a positive entry vector at the first repeated boundary, the final-edge comparison above gives

```math
h_k=\lim_{n\to\infty}\frac{\log_2 C_k(n)}{n}
=\log_2\rho(T).
```

Indeed, up to constant factors the count is the sum of all entries of a power of $T$, with a fixed shift of the exponent. The spectral radius formula applies without irreducibility. We next locate a single eigenvalue outside $H=2^{17}$.

Put $v=T^2\mathbf 1$, $w=Tv$ and choose $s$ maximizing $v_s$. A row with $v_i=0$ has no path of length two, so these rows form a closed nilpotent part. On the remaining indices let $B_{ij}=T_{ij}v_j/v_i$ and $r_i=w_i/v_i$. In the basis consisting of $4\mathbf 1$ and the coordinate vectors other than $e_s$, the first Gershgorin disc has centre $r_s$ and radius at most $r_s/4$. Every other disc is contained in the closed disc of radius

```math
M=\max_{i\ne s}\left(4|r_i-r_s|+\sum_j|B_{ij}-B_{sj}|\right).
```

The verifier compares integers after clearing denominators. It includes the pivot column in the sum, which only enlarges the bound.

| $k$ | $m$ | Positive entries of $v$ | Upper bound for $M$ | Lower bound for $3r_s/4$ |
|---:|---:|---:|---:|---:|
| 1 | 9 | 9 | 50 | 437,599,704 |
| 2 | 38 | 38 | 12,045 | 5,242,409 |
| 3 | 362 | 362 | 25,701 | 523,217 |
| 4 | 4,724 | 4,719 | 113,266 | 146,257 |

Thus $M<H<3r_s/4$. By the disjoint-disc theorem there is exactly one eigenvalue outside radius $H$, counted with multiplicity. It is real by conjugation, positive by its disc and equal to $\lambda=\rho(T)$. The nonzero component ratios of $T^{13}\mathbf 1$ to $T^{12}\mathbf 1$ enclose it. Bounding the logarithm by a rational series gives an interval of width $10^{-10}$ bits for every rate.

## 4. Two ways to measure the same rate

For each $n$ compare two copies of the actual **local language** by an equality tensor. Number the words arbitrarily by elements of a cyclic group of order $C_k(n)$. Its diagonal is a subgroup and the tensor has rank $C_k(n)$ over every field. Put the two sites one unit apart in an ordinary spectral system on a whole Euclidean flat. The [ATG Gaussian cut formula](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6991-L7048) gives $\log_2 C_k(n)$. This uses only relabelling. It does not give the words a digitwise group law.

Use $R=\mathbb Z[z,z^{-1}]$ and the rank-one reference lattice with its rank-limit shift in [SAC II](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5283-L5314). The nonzero integer polynomial $P(z)=\det(HzI_m-T)$ has leading coefficient $H^m$. Its principal quotient is a finitely presented torsion module. By the [Mahler length theorem](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5041-L5105), with natural logarithms,

```math
\ell(E(R/(P)))=m\log H+\sum_{\mu}\log\max(1,|\mu|/H)
=(m-1)\log H+\log\lambda .
```

The sum runs over all eigenvalues with multiplicity. Without the isolation check other eigenvalues could contribute. After subtracting the known term and dividing by $\log 2$, the synthetic length gives exactly the limiting ATG value per block.

These rates concern the relaxed digit equations. For a **fixed** neutral depth in actual integers, [the outer digits bound the number of records independently of time](decimal-lock.md). Nothing here proves that the decimal orbit of 196 avoids palindromes forever.
