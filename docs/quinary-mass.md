# Quinary roots and first images at every length

**English** · [简体中文](quinary-mass.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Fix the number $D$ of **input digits** in base five. Count strict Lychrel numbers, testing for palindromes even at time zero. We can require every start to be odd and to have no predecessor. We can also require every positive-time ancestor of its first image to have exactly $D$ digits, to be strict, and to arrive in just one step.

Let $R(D)$ count the starts with these properties and $I(D)$ their distinct first images. The following bounds hold at **every** indicated width. The powers of ten in the table are rounded down.

```math
D\ge1589\qquad\Longrightarrow\qquad
R(D)>3.65^{D-625},\qquad I(D)>2.21^{D-1050}.
```

| $D$ | $R(D)$ | $I(D)$ |
| ---: | ---: | ---: |
| 1,589 | $>3.50\times10^{545}$ | $>1.18\times10^{194}$ |
| 1,590 | $>9.75\times10^{542}$ | $>2.28\times10^{186}$ |
| 1,600 | $>5.54\times10^{580}$ | $>1.15\times10^{220}$ |
| 1,700 | $>2.80\times10^{635}$ | $>5.20\times10^{264}$ |
| 2,000 | $>1.16\times10^{804}$ | $>1.09\times10^{368}$ |
| 3,000 | $>2.28\times10^{1366}$ | $>2.70\times10^{712}$ |

Both counts allow later mergers. They answer a different question from [trajectories that never meet](quinary-orbits.md). Up to a size limit $X$, they give lower bounds of order $X^{0.8044}$ and $X^{0.4927}$ respectively, by using a whole input width with $5^{D+1}\le X$. The exponents follow by raising the two decimal bases to the 10,000th power and comparing with powers of five.

## 1. Keeping one generation of ancestors

Write $T$ for reverse-and-add. Since $5\equiv1\pmod4$, reversing digits preserves the residue modulo four. Thus $T(x)\equiv2x\pmod4$. For odd $x$ every parent of $T(x)$ must be odd, and no odd number can be an output of $T$.

Fix the first six opposite sums and keep the outer six digit pairs fixed after the first step. Check an odd sum at time zero and an unequal pair at every later step in the finite construction. Also check that the first output does not both start and end with 1. This forces a unique input width. Growth would give a leading 1. To give the same leading digit without growth, the outer sum would have to be 1, forcing a final 1 as well.

At that width [the image determines the opposite sums and center](quinary-fibers.md). Hence the odd sum excludes a palindrome for **all** parents. Counting the different lists of sums with the fixed center gives the image count. Counting their ordered splits gives the start count. An interior sum $s$ has $5-|s-4|$ splits. At the outermost pair exclude a leading zero.

## 2. Independent intervals of pairs

Start from a [proved reference trajectory](quinary.md). For each of $m$ steps preserve its growth bit $g$ and its boundary data at both ends of each interval. A cut at distance $j$ from the ends has high correction $a$ and low carry $c$. Moving inward by one pair changes these to $h,d$. If $s$ is the current sum, the new high and low digits are

```math
y=\frac{s+5a-h}{5^g},\qquad x=s+c-5d,\qquad s'=x+y.
```

Require integer digits from zero to four. At time $m$, require all sums in each interval to match the reference. Unchanged regions, including the original center, have the same cut data as before. The [column equations](paired-preimages.md) therefore join across every cut. One further addition gives exactly the proved trajectory, even when the final splits differ.

There is no overcount from choices of cuts. Fix the initial sums and choose any admissible split. Ordinary addition fixes every subsequent word. From the outside in, the two equations recover $h,d$ uniquely. Thus even an unweighted path is determined by its input sums. We track both counts by the parity of the digit sum. Adjacent intervals combine by multiplying counts and adding parities modulo two. Keep the odd total.

The [47 recipes](../scripts/quinary_mass.py) use the first [1,589-digit start](../results/quinary_heads.txt#L1), selected steps of the [1,590-digit orbit](../results/quinary_span.txt), and five phases on the first two lines of the [family file](../results/quinary_digits.txt). Work backwards from the terminal sums. An entire row of choices can be discarded to control size. This gives lower bounds even where many further paths exist.

## 3. Extending to all widths

At distance 623 from each end insert $k$ more pairs. Here the cut is neutral, $a=5^g c-1$, at all 14 steps. At the end of the window require the inserted pairs to have sum four. After one further step the result belongs to the same growing family with the extra pairs. Taking the smaller of the two fixed parity counts allows either parity on the inserted interval.

| Count | Phase | Initial widths | Vertices | Edges | Last checked length $n$ |
| --- | ---: | --- | ---: | ---: | ---: |
| $R$ | 17 | 1,628 / 1,715 | 3,530,049 | 12,044,824 | 256 |
| $I$ | 20 | 1,630 / 1,717 | 5,371,206 | 17,851,201 | 128 |

The remaining odd widths from 1,631 to 1,715 use phase 21 of the first line with $0\le k\le42$. Insert only sums of four, giving $5^k$ different splits. Widths through 1,630 have individual checks. The [integer report](../results/quinary_mass.json) contains the four parity counts for every finite interval and the closed-walk lower bounds at each checked length.

A graph vertex is a list of 14 cuts, and an inward edge is checked by the column equations at every time. Walks start and end at the neutral list, vertex zero. Let $B$ be the transpose of the adjacency matrix, weighted by the number of splits for $R$ and with unit weights for $I$. Starting from the unit vector $e_0$, find a nonnegative vector $v$ with

```math
v\le B^n e_0,\qquad v_0>0,\qquad Bv\ge \lambda v,
\qquad\lambda\in\{5329/400,48841/10000\}.
```

The two factors are the squares of 3.65 and 2.21. For every $j\ge0$, at least $v_0\lambda^j$ closed walks are available at length $n+j$, which adds $2j$ digits beyond the last tested width. The finite comparisons and this inequality prove the result at every subsequent width.

[C++](../scripts/quinary_rates.cpp) rounds down with a common power-of-two scale and retains 96 bits. It bounds every product before using 128-bit arithmetic. At a fixed length it may lower individual coordinates to the smaller of $v_i$ and $\lfloor (Bv)_i/\lambda\rfloor$, then tests every inequality anew. Lowering coordinates preserves the first inequality. The phase-17 check used three such rounds.

## 4. Reproduction and scope

```sh
python3 -B -I scripts/quinary_heads.py
python3 -B -I scripts/quinary_mass.py --width 3000
xmake -b quinary_entrance
xmake -b quinary_rates
python3 -B -I scripts/quinary_mass.py --audit --audit-powers
```

The first two commands use saved data. The last reconstructs all retained finite intervals in Python from the output columns and checks the C++ computations. The additional `--audit-powers` pass checks the two complete edge lists in Python, computes walks with unbounded integers without any rescaling, and independently tests the tail inequalities. It needs several gigabytes of memory. The [entry into the family](../formal/QuinaryHeads.lean) has a Lean proof. The two counting bounds rely on finite graph computations.
