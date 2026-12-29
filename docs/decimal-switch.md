# One free carry bit, three different outcomes

**English** · [简体中文](decimal-switch.zh-CN.md) · [Topic index](topics.md)

The following two low readings differ only at position 45, counting from zero. Use the [same 53 growth steps](decimal-coding.md) every time. Call the first reading letter 0 and the second letter 1. Either letter can follow either letter when we test twelve inner columns. Checking two more columns makes every infinite record impossible.

```text
10101000101100100111011110010110110101101010111010001
10101000101100100111011110010110110101101010101010001
```

Our paths start at a neutral cut. The first sum inside must avoid nine, including the final row of a finite path. Use the ordinary [local equations](decimal-entropy.md) throughout. There is no prescribed value for the innermost carry.

| Columns | Admissible two-sided infinite records | Number of distinct $n$-block words for $n>0$ |
|---|---|---:|
| 12 | All binary sequences | $2^n$ |
| 13 | Any number of ones followed by zeros, including both constant sequences | $n+1$ |
| 14 | None | 0 |

Here the last column counts words occurring inside a two-sided infinite record. With open endpoints the longest fourteen-column prefix has **263 additions**. Even the choice at the end of the fifth block cannot get past step 264.

## 1. Exact transitions and two finite exclusions

[Lean witnesses](../formal/CodeChoice.lean) give the following transitions. Each state is a vector of sums at the start of a block. Each arrow represents 53 legal additions. The number on the arrow is the letter read. The [certificate](../scripts/decimal_forcing.py) stores just the incoming bits and endpoints.

```text
12   L0 --0--> L0     L0 --0--> L1
     L1 --1--> L0     L1 --1--> L1

13   H1 --1--> H1     H1 --1--> J
      J --0--> H0     H0 --0--> H0
```

For twelve columns choose the state indexed by the current letter. For thirteen use H1 on ones, J on the first zero following a one and H0 on subsequent zeros or the all-zero record. The first sum is two at each boundary. Letters 0 and 1 give the high words 1026665257 and 1026665929, respectively.

To see that this list is complete for two-sided **records**, take seven consecutive blocks. Allow both choices everywhere except that the third block reads 0 and the fourth reads 1. [The lift](../results/decimal_forcing.txt) called `rise` is empty at thirteen columns. A rise anywhere in a two-sided sequence would give such a window. A one-sided infinite record must therefore be nonincreasing from its third block on. No extension of its initial two blocks to the past is assumed.

The `mixed` test leaves all choices free. No fourteen-column strip lasts 264 additions. The prefix of `10010` truncated to 263 additions has a [checked realization](../formal/CodeSharp.lean). Both exclusions use the [open-window argument](decimal-forcing.md), keeping every possible starting sum except nine. Interior columns can change on every block.

## 2. A consequence for actual integers

Suppose an integer has at least $j+14$ digits and gives these neutral readings at cut $j$ for $5m$ blocks. Its first $m$ sums starting at depth $j$ all equal nine at time $265m$. In fact the first sum must become nine by step 264. By [persistence and transfer](decimal-reset.md) it stays nine and passes the readings to the next column. Five blocks add 105 digits, so there is still room to apply the same proof. Induction proves the claim. The choices in the five-block windows may be arbitrary.

An infinite run with this property would avoid palindromes at every positive step. Existence of the outer digits and a moving centre realizing such a run remains open. At a fixed neutral depth the [exterior also forces eventual periodicity](decimal-lock.md), so most of the binary sequences in the first row cannot occur in this way.

## 3. What each measurement detects

Take $D=2^{32}$ and the notation of the [circle encoding](decimal-coding.md). Since $Q_r=2$ in the displayed realizations, a block of letter $s$ has cost

```math
\beta(s)=2(D-1)+1026665257+p s,\qquad p=672=2^5\cdot21 .
```

For each $n$ compare the admissible $n$-block words at two sites a unit distance apart. Relabel each finite set by a cyclic group of the same size so that equality becomes the diagonal subgroup. In an ordinary spectral system on a whole Euclidean flat, [ATG's Gaussian cut formula](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6991-L7048) gives $n$ and $\log_2(n+1)$ for twelve and thirteen columns, respectively. Per block these tend to **one bit and zero bits**.

At twelve columns a third site can observe the concatenated cost modulo $2^h$ for any integer $h\ge0$. If two words have exactly $l$ common final letters, their cost difference has 2-adic valuation $5+32l$. The last differing term has that valuation and every earlier term has larger valuation. Thus equality at the third site is equality of the last $r$ letters with

```math
r=\min\!\left(n,\max\!\left(0,\left\lceil\frac{h-5}{32}\right\rceil\right)\right).
```

After reindexing the observed residues, the tensor is a product of binary diagonals. With the normalized mean width $W$, its ATG value is $(n-r)W(L,R)+rW(L,R,O)$.

For SAC II take the module generated by **finite changes** in the two-sided costs. Over $R_0=\mathbb Z[z,z^{-1}]$ reduce their Laurent polynomials in $M=R_0/(D-z)$. At either width a change in exactly one block is possible. At thirteen columns move the change from ones to zeros forward by one block. All other finite changes have coefficients divisible by $p$, hence the generated submodule in both cases is exactly $pM$.

In $M\simeq\mathbb Z[1/2]$ the quotient $M/pM$ has order 21. The nonzero polynomials $D-z$ and 21 have no common irreducible factor. All modules are finitely generated and the quotient is supported in codimension two. Take the [rank-one reference lattice with its rank-limit shift](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5283-L5314). By [exactness and vanishing in codimension two](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5365-L5388), inclusion gives an isomorphism $E(pM)\to E(M)$. Applying the [Mahler length theorem](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5041-L5105) to the primitive polynomial $D-z$ yields

```math
\ell(E(pM))=\ell(E(M))=\log D=32\log 2.
```

The length of the generated module stays the same when the growth rate of the words drops to zero. The exactness theorem explains why even the finite index 21 disappears. To decide which words survive one must retain the digit constraints.

## 4. A distinction inside the compact group

Write $Y_k$ for the image in $X_D$ of the corresponding two-sided records. At both widths differences generate a **dense** subgroup. An isolated change at time $i$ contributes $p/D^{i+1-r}$ at coordinate $r\le i$ and zero later. At any fixed $r$, integer multiples as $i$ varies give all dyadic points, since the odd factor 21 is a unit modulo every power of two. Approximating the leftmost coordinate of a finite window suffices because each later one is obtained by multiplication by $D$.

There is a sharp difference for ordinary sums of a fixed number of elements, allowing repetition. **Exactly 4,294,967,295 summands are needed for $Y_{12}$ to cover $X_D$.** No finite number works for $Y_{13}$, a countable set.

Indeed, after translation by the constant part, a sum of $m$ twelve-column records is $p$ times a base-$D$ expansion with arbitrary digits from 0 through $m$. These choices are independent across all times. For $m=D-1$ the expansions cover $X_D$. On each finite window one can prescribe the leftmost coordinate by a base expansion and hence all later coordinates. Compactness then gives a two-sided expansion. Multiplication by $p$ is onto by the same finite-window argument on the circle. For $m<D-1$, the projection to any one coordinate is covered by $(m+1)^n$ intervals of length $pmD^{-n}/(D-1)$, taken modulo one. Their total length tends to zero.

## 5. Verification

The [two-kernel report](../results/decimal_forcing_lean.json) covers the constructive transitions and finite examples, including the four [periodic thresholds](decimal-forcing.md). The window exclusions use two separate implementations. Sections 3 and 4 are mathematical arguments.

```bash
xmake -b decimal_forcing
python3 -I -B scripts/decimal_forcing.py --native --lean
python3 -B -m unittest tests.test_decimal_forcing
```
