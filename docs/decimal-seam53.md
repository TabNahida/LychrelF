# How long can the 53-step decimal boundary repeat?

**English** · [简体中文](decimal-seam53.zh-CN.md) · [Topic index](topics.md)

**The exact limit is 130 additions from the reference phase and 135 from the best phase.** This concerns the [53-step return with 55,143 matching digits at each end](decimal-53-record.md). The test compares the exterior **at every step**, including steps between returns. It is enough to compare the sums of opposing digits.

There is also an infinite local construction. Start with a specific 110,298-digit integer and repeat those exterior sums forever. Six further columns admit independent binary choices at every round and a non-palindrome signal on every row. **Seven columns are impossible.** The actual orbit of that same integer first leaves the exterior pattern at addition 32. This separates three questions about a word of growth bits, a history on a fixed set of columns, and a full integer orbit.

## 1. What is repeated?

Write $T$ for decimal reverse-and-add. Let $R$ be the [110,299-digit reference integer](../results/decimal_55143.txt), $D=55143$ and $R_i=T^{i\bmod 53}(R)$. At time $i$ the input is $T^i(x)$, so its output is addition $i+1$. For $0\le j<D$ put $q_j$ equal to the sum of the digits at distance $j$ from the two ends, counting from zero. Beyond the width both digits are zero.

At a cut after $j$ pairs the label is $(d,a,c)$. The width factor $d$ is 1 or 10. The low carry $c$ is 0 or 1. The signed high offset satisfies $-1\le a<d$. With primes denoting the cut one position deeper, and $h,l$ the new high and low digits, the cell equations are

```math
q+10a=dh+a',\qquad q+c=l+10c',\qquad q^{+}=h+l.
```

The reference label $G_i$ is read at depth $D$ on input $R_i$. Use letters A through Z numbered by $2(a+1)+c$, adding 4 when $d=10$. This is one period.

```text
AJDICWBBICJDACXBAAXBWBZADOADWXPADCAETYBBBGQABDDYAEDSD
```

Fix the initial phase $p$. Consider three separate requirements on a positive decimal input.

1. At some fixed depth, read $G_{p+i}$ for $0\le i<n$. The depth can be chosen freely, including overlapping ends.
2. At every $0\le i\le n$, all $D$ sums of $T^i(x)$ agree with those of $R_{p+i}$.
3. At every $0\le i\le n$, both ends agree digit by digit to depth $D$.

[The sharp theorem](../formal/DecimalSeam.lean) gives the same maximum number of additions for each requirement. It does not assume a growth schedule for tests 2 and 3.

```math
L(p)=83+((47-p)\bmod 53),\qquad L(0)=130,\quad L(47)=83,\quad L(48)=135.
```

The common length does not mean that the three sets of inputs coincide. In particular, test 1 places no condition on the initial exterior. The [test at multiples of 53 alone](decimal-laps.md) is a separate problem.

## 2. Why the limit is sharp

**Recovering the cut.** The units digit of the output follows from $q_0$. The next outer sum then gives the leading digit. For $q_0\le8$ the width stays fixed, and for $q_0\ge10$ it grows. At $q_0=9$ the leading digit distinguishes 9 from 1. Given the mode, the low equation fixes the next low carry and digit. Subtract that digit from the new sum to get the high digit, then solve for the next high offset. This [recovers every cut](../formal/SeamProfile.lean) from two consecutive rows of sums. For local rows we also impose the positive leading digit condition at the outer edge.

Conversely, when the initial sums agree, the width factor and last cut force all the new exterior digits. Low carries agree by induction from the outside. In a growing step the high equation limits two candidate high offsets to a difference of at most 1. The preceding cell requires congruence modulo 10. In a flat step the following cell determines the offset directly. This gives the [profile equivalence](../formal/SeamOptimal.lean).

**Upper bound.** Starting at phase 47, even 12 further columns cannot satisfy 84 successive rows. The [85 decision diagrams](../formal/SeamBook.lean) test predicates on 12 sums. The initial predicate accepts everything, the final one accepts nothing. For every intervening row, [Lean checks](../formal/SeamBarrier.lean) that every legal transition preserves acceptance. The checker tries both high-carry possibilities where necessary and uses the cell equations even across the middle. An orbit starting at any phase reaches phase 47 in $(47-p)\bmod 53$ steps.

**Attainment.** Keep the two $D$-digit ends of $R_{48}$ and insert the following 33 digits.

```text
911499901791998942070000005090006
```

The resulting 110,319-digit integer matches both ends through addition 135. At addition 136 the first 55,142 digits still match and the next high digit differs. Each of the first 135 additions has an unaligned cut at depth 3 or 9. Advancing the input by $(p-48)\bmod 53$ steps attains the bound for phase $p$. The [full witness](../formal/SeamLong.lean) and [a 253-digit witness at depth 110](../formal/SeamSamples.lean) are checked independently in Lean.

## 3. Where the genuine boundary changes

The middle of $R$ changes from `8159285829608` to `9336886646583669890664746466886340` in 53 additions. The first signed gate was $(1,-1,0)$. Trying it again would give a negative next middle, $-226226706941669119671397066227321$. The genuine gate is $(1,0,0)$.

To test the [integer projection](decimal-projection.md), read adjacent cuts at depths $D$ and $D+1$ from the [actual 153-step orbit](../formal/SeamRecord.lean). Its windows beginning at times 47 and 100 have the required growth pattern. For a projected right-hand side $v$, put $a=\lceil v/A\rceil$ and divide $Aa-v$ by $B$. The quotient must be in $[0,18]$ and the remainder must vanish.

```math
A=15155711885840711887280128,\qquad B=476837158203125.
```

| Input times and edits | Candidate $a$ | Quotient | Remainder |
| --- | ---: | ---: | ---: |
| 47–99, observed | 8 | 0 | 0 |
| 100–152, observed | 0 | 3 | 0 |
| 47–99, reset only time 53 | 9 | 16859042099 | 56648023240753 |
| 47–99, repeat all of the left boundary | 9 | 25479270161 | 152111827389503 |

The two real columns pass the full criterion and join at zero. Each edit holds the right boundary fixed. [Lean rejects both edits](../formal/SeamProject.lean) for every choice of endpoint sums. Both also fail the open path test modulo eight in the [independent arithmetic check](../results/decimal_seam53.json).

## 4. Infinitely many marked histories on six more columns

Take the ends of $R$ and insert `989498020106`. The next six sums at time zero are $(15,8,10,4,11,8)$. Call the resulting integer $x$. On each time row require the sums at $j<D$ to equal the corresponding reference sums. Keep the actual first row of $x$ at **every** position, including zeros beyond its width. Require the true outer edge, the column equations for $0\le j<D+k$, and an unaligned cut at 3 or 9 on each row. For a growing step the aligned labels have $(a,c)=(0,0)$ or $(1,1)$. For a flat step only $(0,0)$ is aligned.

[An infinite history exists exactly for](../formal/SeamDisplay.lean) $k\le6$. The [packed exterior](../formal/SeamExterior.lean) closes in one round. [Two interior paths](../formal/SeamSix.lean) have the same vector of sums at both ends of the round. Choose either independently at each round. At time $53i+43$ the label at depth $D+6$ is B or D, recovering bit $i$ without reading the sums. The [attachment proof](../formal/SeamJoin.lean) gives an injection of all infinite binary sequences.

For the seventh column, the [125 additions beginning at phase 29](../formal/SeamSeven.lean) already give a contradiction. The proof still works after removing the initial condition and all the marks. In the actual [orbit of the very same integer](../formal/SeamPinned.lean), the label at depth $D$ at time 31 is C instead of A. Thus **even a fixed real initial row and an unbounded time horizon do not suffice when the checked depth stays fixed**. In the [criterion for an infinite orbit](decimal-extension.md) the depth must also grow.

## 5. What do ATG and SAC measure here?

**Finite calculation.** Extend the boundary by one column at a time. Store a whole vector of sums in each vertex, together with its phase modulo 53. Remove vertices lacking a predecessor or successor until stable. A one-sided infinite path would retain an infinite suffix after each such pruning. At six columns the graph has 1,196 vertices and 1,389 edges. At seven it is empty.

At phase 10 there are ten six-column states. Let $M$ count 53-step paths between them. The diagonal sum is 426. Of these one-round loops, 414 have at least one unaligned cut among the seven boundary positions on every row, and 144 of these marked loops have the six prescribed sums at phase zero. The integer projection and direct enumeration of all 19 input sums agree on all $426\cdot6=2556$ column tests. The two paths used in Lean suffice for the infinite construction.

The [exact matrix](../results/decimal_seam53.json) has $M^2$ strictly positive. Write $\lambda$ for its Perron root. Newton identities give the characteristic polynomial $z^5 F(z)$ with

```math
F(z)=z^5-426z^4-787308z^3-566684136z^2+10617497856z-264865628160.
```

Put $P(z)=F(1024z)/2^{14}$. Its coefficients have gcd 1 and its leading coefficient is $2^{36}$. For $Q(z^2)=-P(z)P(-z)$ the absolute value of the degree-four coefficient of $Q$ exceeds the sum of all the others in absolute value by 1,121,099,186,930,715,485,111. Rouché's theorem gives four roots of $Q$ inside the unit circle. Its roots are the squares of those of $P$. Evaluating $F$ at 1332 and 1333 gives opposite signs, so $1332<\lambda<1333$ and all other eigenvalues have modulus below 1024.

**Conditional on the cited preprints.** Set $N_m=\mathrm{tr}(M^m)$. This counts closed histories with a specified phase origin, including histories of smaller least period. The adjacent cut histories recover the sums by projection, so the gate records have the same count. Index the records by a cyclic group of order $N_m$ solely to compare equality at two sites one unit apart. The associated diagonal subgroup tensor has rank $N_m$ across the cut over any field. In an ordinary spectral system on a whole Euclidean flat the [ATG Gaussian cut formula](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6991-L7048) gives $\log_2 N_m$. Per round this tends to $\log_2\lambda$.

Use the rank-one lattice and invertible dyadic limit shift $U$ of [SAC II's Mahler length theorem](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5041-L5105) on a single axis. The nonzero integral polynomial $P$ gives a cyclic torsion module over the integral Laurent ring. Primitivity makes the finite reductions of $P(U)$ invertible. Its synthetic cokernel has length given by the logarithmic Mahler measure. Thus the same growth rate is recovered by

```math
\ell=36\log 2+\log(\lambda/1024),\qquad
\lim_{m\to\infty}\frac{\log_2 N_m}{m}
=\frac{\ell}{\log 2}-26 .
```

This computation measures the internal freedom of **six** columns. The seventh-column obstruction explains exactly why positive length or positive entropy cannot certify an infinite decimal orbit here. For a different application involving the arithmetic of the boundary equations themselves, see [the synthetic carry module](decimal-synthetic.md).

## 6. Reproduction and proof scope

[Lean](../formal/DecimalSeam.lean) proves the sharp limits, the two failed boundary edits, the infinite marked construction and its obstruction without the preprints. To handle the long integers it [reverses groups of bytes](../formal/SeamMirror.lean) and [checks all packed column equations](../formal/SeamFrame.lean) before using [the physical orbit theorem](../formal/SeamPhysical.lean). Even an incorrect carry guess would have to pass these equations. The [proof report](../results/decimal_seam53_lean.json) records both kernel replays. The complete matrix census, root calculation and analytic comparisons in Section 5 are outside this Lean proof.

[C++](../scripts/decimal_seam53.cpp) adds individual digits and prunes by a degree queue. [Python](../scripts/decimal_seam53.py) independently reads the small central words, checks the decision diagrams, runs the time passes in reverse order and constructs the matrix by forward path counts. The last command recompiles and replays the proof.

```bash
xmake -b decimal_seam53
python3 -I -B scripts/decimal_seam53.py --native
python3 -I -B scripts/decimal_seam53.py --lean
```
