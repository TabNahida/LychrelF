# Lychrel numbers with no predecessor

**English** · [简体中文](root-images.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Can a number have very many predecessors, with **none of them** having a predecessor of its own? This occurs even when the target and its entire ancestry avoid palindromes forever.

Write $T$ for reverse-and-add in base $b$. A **root** here is a positive integer outside the image of $T$. We count all positive integers that reach a given target $y$ in one or more steps. A target has **depth one** if this set is nonempty and every such arrival is at step one. The target itself adds one more integer if time zero counts.

## 1. A small binary example

The first number below reaches the second in one addition. The second has exactly **16** positive-time ancestors. All have 25 digits and none has an incoming edge.

```text
1100011111001010011100001
10100111011110100011000100
```

There are four opposite pairs of sum one in the first number. Each can be split in two ways. All other pairs and the central digit are forced. In particular, the first five opposite sums are `2,1,0,0,0`. Section 3 shows why they exclude every previous step. The target ends in zero, which excludes a second input width. The [full data](../results/root_images.json) also include a 27-digit binary target with 32 ancestors.

For a larger instance, [the first output of the 1,595-digit base-five seed](quinary-fibers.md) has more than $6.2\times10^{362}$ ancestors. That particular case needs only a congruence modulo four to rule out a second step.

## 2. Counting starts and targets separately

**Theorem with integer certificates.** For every sufficiently large input length $D$, the following bounds hold simultaneously. There is a collection of depth-one targets, each a strict Lychrel number. All their positive-time ancestors are strict Lychrel numbers of exactly $D$ digits. Denote the total number of those ancestors by $R_b(D)$ and the number of distinct targets by $I_b(D)$. The two counts satisfy

```math
R_b(D)=\Omega_b(\lambda^{D/2}),\qquad I_b(D)=\Omega_b(\mu^{D/2}).
```

| Base | $\lambda$ | $\mu$ | Two initial widths | Target width | Steps to the common family |
|---:|---:|---:|---:|---:|---:|
| 2 | 3.56 | 2.55 | 25, 26 | $D+1$ | 17 |
| 3 | 6.44 | 3.56 | 108, 109 | $D+1$ | 14 |
| 4 | 9.09 | 3.95 | 16, 17 | $D+1$ | 13 |
| 5 | 13.30 | 4.73 | 1,633, 1,720 | $D$ | 14 |
| 6 | 13.86 | 4.12 | 140, 141 | $D+1$ | 13 |
| 8 | 23.10 | 5.24 | 16, 17 | $D+1$ | 13 |
| 9 | 27.37 | 5.74 | 118, 113 | $D$ | 12 |
| 11 | 26.48 | 4.38 | 80, 81 | $D$ | 9 |
| 16 | 54.23 | 6.36 | 16, 17 | $D+1$ | 11 |

The final column counts from the input. At each fixed width in the construction the paths merge, so these are different first images. [Permanently disjoint trajectories](quinary-orbits.md) require other arguments.

Counting up to $X$ gives exponents $\log_b(\lambda)/2$ for roots and $\log_b(\mu)/2$ for targets. In binary these exceed 0.9159 and 0.6752. In base five they exceed 0.8039 and 0.4827. For example the first base-five inequality follows from $13.3^{5000}>5^{8039}$.

**One very large set of ancestors.** Start with either initial width $D_0$ from the table and let $N_0$ be the corresponding exact count in the [examples](../results/root_images.json). At every width $D=D_0+2k$ one target has exactly $N_0 b^k$ positive-time ancestors. Each added neutral pair has sum $b-1$ and admits all $b$ splits. In binary the two counts are $16\cdot2^k$ and $32\cdot2^k$.

This gives the largest possible exponential rate for a single target of depth one. At a fixed input width, each pair has at most $b$ splits and the center is forced. Even allowing both possible input widths, the count for an $E$-digit target is at most $2b^{\lfloor E/2\rfloor}$. The [uniform construction for powers of two](power-roots.md) proves this growth rate for every such base. These bounds say nothing about how many earlier generations more general targets can have.

## 3. How to exclude the previous generation

**Eliminating a second width.** If the output grows by one digit, it starts with 1. A same-width input giving this leading digit would need its two outer digits to sum to 1, so the output would end in 1 as well. All growing rows in the table have a different last digit. In every remaining row the output starts with at least 2, excluding growth.

**Recovering the sums.** At fixed width the [output determines all opposite sums](quinary-fibers.md). Thus every parent of this target shares the following initial sums. The fixed outer sums are followed by one block at the start of the variable strip. All sums in the block are written in decimal. The last column gives the first impossible prefix lengths for a hypothetical earlier addition, with unchanged and increased width respectively.

| Base | Fixed pairs | Inserted sums, outside in | Prefix lengths |
|---:|---:|---|---:|
| 2 | 2 | `0 0 0 2 2 2 1 1` | 4, 5 |
| 3 | 7 | `3 1 2 0 0 4 4 0 1 2` | 12, 12 |
| 4 | 2 | `2 0 4 3` | 4, 4 |
| 5 | 623 | `7 1` | 269, 625 |
| 6 | 5 | `8 6 0 8 7 10 9 6 0 1 5 5 5 5 5` | 8, 1 |
| 8 | 2 | `6 0 8 7` | 4, 4 |
| 9 | 46 | `16 16 6 4 1 13 3` | 48, 3 |
| 11 | 7 | `11 5 20 18 15 4 16 15 2 15 9 10` | 10, 10 |
| 16 | 2 | `14 0 16 15` | 4, 4 |

**Trying an earlier addition.** Let $g$ be the growth bit, $h$ the carry out of the high column and $c$ the carry into the low column. Start with $h=g,c=0$. When $g=1$ retain a pending high digit, initially 1. For each sum $r$ in the prefix, try every earlier sum $0\le q\le2b-2$ and inward high carry $H\in\lbrace 0,1\rbrace$. Compute digits $x,y$ and the next low carry $C$ by

```math
x=q+c-bC,\qquad y=q+H-bh,\qquad 0\le x,y<b .
```

Without growth require $r=x+y$. With growth require the sum of $x$ and the pending digit to equal $r$, then replace the pending digit by $y$. Continue with $(H,C)$. In both cases the set of states becomes empty. The search permits a zero leading pair and ignores possible dependencies across the center, so a surviving state is inconclusive. [Lean proves necessity](../formal/AncestorCut.lean) and checks [the nine rejection certificates](../formal/RootBlocks.lean). All nine fixed prefixes have an odd sum somewhere. Consequently every split gives a nonpalindrome.

## 4. Why the same lower bounds survive

Each inserted block is a closed walk at the root of the [carry graph](paired-preimages.md). Here is a direct check. Write $k$ for the block width, $Q$ for its base-$b$ value, and $Q^*$ for the value of the reversed list. These sums may exceed one digit. At a step with growth $\delta$ and prescribed carry $c$, let $s=b^\delta$ and $a=sc-1$. Recover the two output blocks in ordinary reading order by

```math
sY=Q+a(b^k-1),\qquad X=Q^*+c-cb^k,\qquad 0\le X,Y<b^k .
```

Require exact division, then pair the digits of $Y$ with those of $X$ in reverse order and repeat. At the end every sum is $b-1$. The offsets at both edges are equal, so this block can precede **any** accepted walk. Its fixed cost only changes the constant in a lower bound. The fixed exterior excludes later palindromes until the final addition joins the certified family.

Counting with weight $b-|b-1-q|$ per variable pair gives the first bound. Counting every edge with weight one gives the second. Distinct closed walks have distinct input sum lists by uniqueness of every subsequent addition with fixed boundaries. Distinct lists have distinct first images. For each matrix $A$ the native program reconstructs an integer witness $w\ge0$ with $w\ne0$ and checks $1000Aw\ge t w$ coordinate by coordinate, where $t$ is the relevant factor times 1,000. The proof using the root loop and strong connectivity is in the [growth argument](paired-preimages.md#4-rigorous-growth-and-reproducibility).

Both parities of the **value** can also be prescribed in bases 3, 5, 9 and 11 with the same exponents. After the fixed block use the `parity_switch` list in the [report](../results/root_images.json) or an equal number of neutral pairs. Both are closed walks. The first has odd total sum and the second has even total sum. Each variable continuation can therefore be assigned either parity without changing the length. For bases 5 and 9 the odd choice also excludes a second step by the congruence modulo four.

## 5. Verification

The [weighted](../results/paired_preimages.json) and [unweighted](../results/root_images.json) graph bounds use finite integer certificates. The [C++ search](../scripts/paired_preimages.cpp) tracks possible high offsets and low carries. The [Python verifier](../scripts/root_images.py) uses the pending digit instead, checks both input lengths, and computes the ordinary sums to the join. The [dual-kernel report](../results/root_blocks_lean.json) covers rejection of predecessors. The spectral bounds and the full count in this nine-base table rely on the separate arithmetic arguments above.

```sh
xmake -b paired_preimages
python3 -B -I scripts/verify_paired_preimages.py --bin-dir build/native
python3 -B -I scripts/root_images.py --bin-dir build/native
python3 -B -I scripts/root_blocks.py --lean
```
