# A nonconstant three-digit return in base 197

**English** · [简体中文](triple-197.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** A repeated two-digit block must [collapse to a single digit](periodic-bulk-dynamics.md) in a return. Three digits suffice to escape that restriction. The construction below also attains the [shortest return and the least base at that length](six-returns.md) for a single nonconstant growing word.

## 1. Insert three digits in the middle

Read the [two digit lines](../results/triple197.txt) from the left. Each comma separates two base-197 digits, written in decimal. Split the first line after digit 258 into $X,Y$ and the second after digit 358 into $P,Q$. Parentheses denote words. A power means consecutive copies.

```math
\begin{aligned}
A(k)&=X\,(3,134,3)^k Y, & T_{197}^6 A(k)&=A(k+1),\\
B(k)&=P\,(193,62,193)^k Q, & T_{197}^6 B(k)&=B(k+1).
\end{aligned}
```

For every $k\ge0$ these are strict Lychrel numbers of lengths $516+3k$ and $716+3k$. The [Lean file](../formal/Triple197.lean) contains the two explicit seeds, all-parameter statements, six-step identities and lengths. [Lean and Nanoda](../results/triple197_lean.json) checked the exported proofs.

To verify the construction by hand or with large integers, start from the original words and take six ordinary sums. In phase $i$ insert the listed triple after the first $\lfloor L_i/2\rfloor$ digits of the phase at parameter zero. The length in the second family exceeds $L_i$ by 200, so add 100 to each insertion position there.

| Phase | $L_i$ | Block in A | Block in B | First and last digits |
|---:|---:|---|---|---|
| 0 | 516 | 3, 134, 3 | 193, 62, 193 | 196, 195 |
| 1 | 517 | 6, 7, 71 | 190, 189, 125 | 1, 194 |
| 2 | 517 | 12, 78, 78 | 184, 118, 118 | 196, 195 |
| 3 | 518 | 24, 156, 156 | 172, 40, 40 | 1, 194 |
| 4 | 518 | 181, 115, 180 | 15, 81, 16 | 196, 195 |
| 5 | 519 | 165, 165, 34 | 31, 31, 162 | 1, 194 |

**Why two checks suffice.** Let $f(k)$ be the value of a word $XU^kY$ in base $b$, where $|U|=3$. Write brackets for numerical value. The first differences satisfy

```math
f(k+1)-f(k)=b^{3k}\big((b^3-1)[X]+[U]\big)b^{|Y|}.
```

Reversal exchanges and reverses the flanks and reverses the triple. It has the same geometric ratio. The forward sum and the next word therefore agree for all parameters if they agree for 0 and 1. The final step targets parameters 1 and 2. The [integer verifier](../scripts/triple197.py) recovers the triples from the ordinary iterates and compares the initial values and differences. In [Lean](../formal/BlockCertificate.lean) the same argument works for a block of arbitrary positive width.

**Separation.** The first and last digits differ in all six phases. No triple in A has the same multiset of digits as any triple in B. If two trajectories met, keep adding six steps at a time. Their interiors would overlap in at least three successive positions, which would require equal multisets. This also separates both families from every [single-run return](base197-one-run.md), whose interior stays constant at each phase. Different parameters of A alone, or B alone, belong to the same trajectory.

## 2. Count paths without counting later mergers

For $N$-digit starts in base 197 the following lower bounds count trajectories that never share any integer, even at different times. The last column includes the earlier [single-run code](base197-one-run.md). The formulas count the specified languages exactly. They give lower bounds for unrestricted starts.

| Digits | Three-digit blocks alone | Including constant runs |
|---:|---:|---:|
| 518 | 1 | 10 |
| 604 | 2 | 20 |
| 718 | 3 | 42 |
| 1,000 | 20 | 200 |
| 3,000 | **416,021** | **3,432,428** |
| 10,000 | 212,310,619,144,482,121,731 | 1,775,918,888,484,286,893,198 |

Start the six-step schedule one phase after a growth, with ordinary and growing steps alternating. The [full exterior traversal](../scripts/triple197.cpp) checks two solvers at every reachable cut. It finds 183,927 vertices including the root and 185,896 edges. Keep only paths to the 18 [possible interior cuts](triple-spectrum.md). The [remaining graph](../results/triple197_graph.txt) has 3,279 vertices and 3,315 edges. Its starting phase differs from the two shorter entrances in section 1. Three additions from either entrance reach the corresponding path in the graph.

The [verifier](../scripts/triple_paths.py) solves the cyclic column equations on each retained edge and checks each terminal at two consecutive parameters. A path with $w$ edges fixes $w$ digits at each end. If $j$ is the axis position counted from the right modulo three, the remaining gap length has residue $2j+1$ modulo three. Rotation by two time steps permutes paths of the same width and cycles the three residues. The graph explicitly checks this permutation.

Stop at the **first** terminal. No path is a proper prefix of another, and outgoing edges at a vertex have distinct phase-zero digit pairs. For each $w$ with $2w\le N$, exactly one residue gives a gap of length $N-2w$. Extend it by complete triples. After $t$ steps the length is $N+\lfloor t/2\rfloor$ and the leading digit alternates between 1 and 196. If two such paths met, the times would be equal. Continuing to a multiple of six preserves the different digit pairs at their first branching point. Thus they cannot meet.

## 3. A generating function and a finite proof

Let $F(z)$ count first-arrival paths by width for **one** gap residue. Then the count at length $N$ is the coefficient of $x^N$ in $F(x^2)/(1-x)$.

```math
\begin{aligned}
D(z)&=(1-z^{100})(1-z^{107}-z^{128}-z^{143}-z^{150}\\
&\qquad\qquad\quad +z^{250}+z^{271}-z^{355}),\\
F(z)&=\frac{z^{259}+z^{302}+z^{379}-z^{402}}{D(z)}.
\end{aligned}
```

Use a series $G_v$ for each vertex, summing all three residues. At a terminal $G_v=1$. Elsewhere $G_v=z\sum_{v\to u}G_u$. Multiply every equation by $D$. Beyond degree 455 the coefficient vector evolves by the same homogeneous linear rule. At degree 521 **all** components vanish, so every later vector vanishes too. At the root the product equals three times the displayed numerator. The earlier single-run series uses the same denominator. The verifier [computes both counts](../results/triple197_paths.json) with integer coefficients.

The path count is a separate finite certificate. The Lean proofs in section 1 need only the two input lines.

```sh
python3 -B -I scripts/triple197.py
python3 -B -I scripts/triple_paths.py
xmake build triple197
python3 -B -I scripts/triple_paths.py --search
python3 -B -I scripts/triple197.py --lean
```
