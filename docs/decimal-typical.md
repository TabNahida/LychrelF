# A longer wait for random decimal inputs

**English** · [简体中文](decimal-typical.zh-CN.md) · [Topic index](topics.md)

The [random marker argument](decimal-samples.md) raises the coefficient below from $11/6$ to $4$ and gives a probability bound for every digit count and time.

Choose a uniformly random $D$-digit positive decimal integer. Let $\tau$ be the first time reverse-and-add gives a palindrome, with $\tau=\infty$ if it never does. Either [starting convention](positive-steps.md) works. As $D$ grows,

```math
\Pr\!\left[\tau\le\frac{11}{6}\log_{10}D\right]\longrightarrow 0.
```

The logarithm is of the **number of digits**. The [earlier argument for general bases](typical-delay.md) gives any coefficient below $4/3$ here. The new bound includes $11/6$ itself. It concerns a distribution of starting values. It leaves the [orbit of 196](decimal-orbit.md) open.

There are two improvements. Many different configurations produce a run of nines within the first eleven steps. After that, tracking three extra sums at each end of the run gives a sharper bound on how fast its protection wears off.

## 1. A worked example

Read pairs of digits inwards from the ends, starting at position zero. Write their sums $q_j$ using `A` through `I` for 10 through 18. The 82-digit integer below starts with pair sums `1`, seven zeros, `0FBF`, three copies of `A44ICF`, `B900` and seven zeros.

```
1000000009999449999449999449999900000000000000000002639001639001639001626000000000
```

Record 1 when a step adds a digit and 0 otherwise. The first six bits are `000010`. At step six the three copies have become **18 consecutive sums of nine**, flanked by 2 and 3. At step seven, 17 consecutive pairs have sum 18. The bound below protects steps 8 through 25. Direct addition also excludes the earlier times.

## 2. The lifetime of the interval

Suppose $L$ consecutive sums equal 9, with both neighboring sums below 9. There are at least three positions on either side. The neighbors stop carries, so each of the $L$ pairs emits two nines. A leading carry shifts the high digits by one. The next row therefore has $L$ or $L-1$ consecutive sums of 18. The adjacent sums are strictly smaller. A sum of 18 rules out a palindrome on the next addition by the [column criterion](verified/appendix-hit/README.md).

Measure either end by the first three sums just outside this maximal interval, nearest first. Write $d=(a,b,c)$, where $a<18$ and $b,c\le18$. Let $s=q_0$ be the leading sum. There are $18\cdot18\cdot19^2=116964$ states $(s,d)$. At each step try both incoming carries at the high end of the leading pair and both outside carries at the three sums.

To reproduce the transition, add the five columns $c,b,a,18,18$ in both directions. From the two 18s the incoming carry is 1. With no growth, charge $w=2$ if this end loses a pair and $w=0$ otherwise. With growth charge $w=1$ at each end, since together they lose one pair. Read the next three sums just outside the surviving interval. Reflection gives the same rule at the other end.

The [integer table](../formal/DecimalPrices.lean) assigns each state a value $V$ between 0 and 149. Every one of the 350,892 transitions, after merging identical choices for the leading pair, satisfies

```math
61w+V(s,d)\le 45+V(s',d').
```

Start all entries at zero and repeatedly raise the destination to at least the source plus $61w-45$. The table stabilizes after 76 rounds. Sum the inequalities at both ends and divide by two. Over $t$ steps the interval loses at most $(45t+149)/61$ pairs while it has room to continue. Keeping two pairs suffices. Thus, counting from the row of nines, **step $t+2$ is safe** whenever

```math
61(L-1-2)\ge45t+149,\qquad 61L\ge45t+332.
```

## 3. Count the inputs that produce nines

If $h$ is the carry into the high digit of the leading pair then the growth bit $e$ and next leading sum $s'$ satisfy

```math
e=\lfloor(s+h)/10\rfloor,\qquad
s'=(s\bmod 10)+
\begin{cases}(s+h)\bmod 10 & e=0,\\ 1 & e=1.\end{cases}
```

Allowing either $h$ gives 390 possible bit strings of length 11. This list may include unrealizable strings. Every one begins with exactly one of the [41 prefixes](../results/decimal_typical.json). Fix one such prefix of length $r$. We build a set of initial blocks that give the desired run whenever those first $r$ width changes occur.

### A column across time

At each time, a cut between two positions stores a low carry $c$ and a high offset $a$. With no growth $a$ is the negative of the high carry. With growth $a$ is the digit shifted across the cut minus that carry. Hence $c$ is 0 or 1 and $-1\le a<10^e$. For one column of sum $q$, output low digit $l$ and high digit $u$, the next cut must satisfy

```math
q+c=l+10c',\qquad q+10a=10^e u+a'.
```

Pass $l+u$ to the next time. A vertex is a list of $r$ cuts. Keep an edge if its final sum is 9. Give it weight $10-|q_0-9|$ for the number of ordered digit pairs with its initial column sum $q_0$. Here the subscript denotes time. The graph can be built backwards, beginning with the single target 9. When prepending a time layer, retain only the component of the chosen vertex in which every point can reach every other.

Each graph has a chosen vertex $z$ and two short words. The left word leads from all-zero cuts to $z$, the right word returns from $z$ to zero. These words can have other final sums. The two positions next to the central path give sums below 9. The report encodes each time with a letter starting at `A` for 0. The code is $-2a+c$ without growth and $4+2(a+1)+c$ with growth.

### Why paths count distinct inputs

For fixed initial sums and fixed end cuts, each row is unique. The low digits follow from left to right. Write $m=10^e$. If two proposed high offsets differ by at least $m$ at some cut, the high equation forces the next difference to be at least $10m-9m=m$. They can never meet again. Starting with equal offsets, different high digits would immediately produce a difference of at least $m$. Apply this argument row by row, including the two short words. The [Lean proof](../formal/DecimalMass.lean) establishes uniqueness for any number of rows.

With zero cuts at both ends the equations describe ordinary addition of the two digit streams. Indeed, reading the sums first as units-first coefficients and then as leading-first coefficients gives respectively the low output and $10^e$ times the high output. Add 24 zero sums at either end. In one step a block of zeros stays zero except possibly at its ends. After $j$ steps the middle $24-2j$ of each buffer still consists of zeros. Those zeros stop carries from outside. Thus through step eleven, the central calculation is valid for arbitrary surrounding digits under the specified growth prefix.

### The lower bound on the number of paths

Let $A$ be the weighted adjacency matrix, summing parallel edges. For each graph the programs verify a positive integer vector $v$ and a return distance to $z$ that strictly decreases along some edge from every other vertex. The largest return distance is 40. Across the 41 graphs the check covers **40,093,092 vertices and 138,468,818 edges**.

```math
1\le v_i\le 2^{40},\qquad 4Av\ge73v,\qquad
(A^L\mathbf{1})_z\ge 2^{-40}(73/4)^L.
```

The last inequality follows by induction. Extend each path of length $L$ by a fixed return from its endpoint. Group by the number $j$ of extra columns. For some $0\le j\le40$ the total weight of distinct closed paths of length $L+j$ is at least $(73/4)^L/(41\cdot2^{40})$. Put the short words on the two sides. Distinct paths now give distinct sum words, and the weights count different digit choices.

## 4. From a count to a probability

Choose a time limit $T\ge0$. Ignore the outermost pair to avoid the nonzero leading-digit restriction. This leaves $n$ independent pairs, each uniform on 100 possibilities. Use

```math
n=\lfloor D/2\rfloor-1,\qquad L=\left\lceil\frac{45T+332}{61}\right\rceil,
\qquad W=L+189.
```

For each growth prefix use the length selected above. Write $P,S$ for the two short words and $Q$ for a central path word of length $L+j$. Superscripts here mean repetition of a sum. The complete marker has length $W$.

```math
0^{85}\,1\,0^{24}\,P\,Q\,S\,0^{24}\,1^{55-j-|P|-|S|}.
```

The exponent at the right is positive since the short words use at most 14 positions together. No $Q$ can contain 23 consecutive zeros. Their middle sum would still be zero after eleven or fewer steps. An internal zero run therefore has length at most $48+14+22=84$, even if all of $Q$ is zero. Two markers for the same prefix cannot overlap. A short overlap contradicts the final 1 and a longer overlap would require a second run of 85 zeros.

At any position the marker probability is at least $p$ below. For the first twelve steps ask separately for `000`, thirteen copies of `I`, then `001`. This 19-pair marker has the same non-overlap property and probability at least $p$. Its odd sum excludes time zero, and the interval of thirteen maximal sums covers the next twelve steps.

```math
p=\frac{(73/400)^L}{41\cdot 2^{40}\cdot100^{189}}.
```

For a marker family of length $W$ and probability $p_0$, let $B_i$ be the probability of no occurrence in $i$ pairs. Separate the words whose first occurrence ends at the last position. Since overlapping occurrences are impossible, for $i\ge W$ we have

```math
B_i=B_{i-1}-p_0 B_{i-W}\le(1-p_0)B_{i-1}.
```

Ask for all 41 families and the short marker in the original input. The actual orbit then selects a family by step eleven. This avoids conditioning the random digits on their growth pattern. The union bound gives

```math
\Pr[\tau\le T]\le 42\exp\!\left(-p\max(0,n-W+1)\right).
```

At $T=\lfloor(11/6)\log_{10}D\rfloor$ the exponent in magnitude grows at least as a positive constant times $D^\delta$, since

```math
\delta=1-\frac{165}{122}\log_{10}(400/73)>0,
\qquad 400^{165}<10^{122}\cdot73^{165}.
```

The probabilities are summable in $D$. In a single stream of independent random digits with a uniform nonzero first digit, almost surely every sufficiently long prefix therefore avoids palindromes through its stated time limit.

### A sharper statement about early hits

The bound also works up to a variable distance below a slightly larger coefficient. For a constant $C>0$, all sufficiently large $D$ and $0\le x\le c\log_{10}D$,

```math
c=\frac{61}{45\log_{10}(400/73)}\approx1.83496334,
\qquad
\Pr[\tau\le c\log_{10}D-x]\le42\exp(-C\,10^{x/c}).
```

Indeed $n-W+1\ge D/5$ eventually and $L\le45T/61+7$. Thus any $x$ tending to infinity suffices for convergence to zero. The constants are very small. The estimate is an asymptotic lower bound and makes no claim about the optimal coefficient or the eventual probability of hitting.

## 5. Verification

[C++](../scripts/decimal_typical.cpp) finds the vectors by iteration and accepts only integer inequalities. [Python](../scripts/decimal_typical.py) independently inverts the column equations using [integer coefficients](../lychrelf/paired.py), checks every return and inequality, and evaluates the short words by whole-block arithmetic. The default check replays a sample closed path in every family. The full check regenerates one graph at a time.

[Lean and Nanoda](../results/decimal_typical_lean.json) check the actual interval bound, its finite table, coverage of growth sequences, uniqueness of grids, the weighted-path implication and the exponent inequality. A [separate check](../results/decimal_fence_lean.json) proves the sliding bound from the non-overlap conditions. The 41 graph computations, identification of the padded markers and passage to probabilities use the independent checks and the arguments above.

```sh
python3 -B -I scripts/decimal_typical.py
xmake -b decimal_typical
python3 -B -I scripts/decimal_typical.py --native
python3 -B -I scripts/decimal_typical.py --full
python3 -B -I scripts/decimal_typical.py --lean
```
