# Mixing centers of different lengths

**English** · [简体中文](mixed-centers.zh-CN.md) · [Topic index](topics.md)

In base **5954** four choices of center can be used in any order. They have two different lengths. At 40,000 digits this gives at least **495,349,473,100 pairwise disjoint trajectories** of strict Lychrel numbers. Disjointness includes meetings after different numbers of steps. The same construction works with two choices in seven other bases.

The table gives rigorous lower bounds at three digit lengths. A dash means that the construction starts later. The [full counts](../results/mixed_centers.json) also cover 200, 3,000 and 10,000 digits. The minimum is for this construction only.

| Base | First width | End width $w$ | Radii, each twice | Marker $d$ | 1,000 digits | 40,000 digits | 100,000 digits |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 114 | 272 | 73 | 63 | 3 | 50,682 | $>2.69\times10^{280}$ | $>3.63\times10^{704}$ |
| 126 | 182 | 28 | 63 | 14 | 171,022 | $>1.16\times10^{281}$ | $>1.57\times10^{705}$ |
| 242 | 694 | 170 | 177 | 17 | 2 | $>9.95\times10^{118}$ | $>2.32\times10^{301}$ |
| 834 | 826 | 93 | 320 | 1 | 2 | $>9.64\times10^{71}$ | $>1.03\times10^{183}$ |
| 1794 | 4,012 | 853 | 1,153 | 7 | — | $>4.67\times10^{21}$ | $>4.67\times10^{58}$ |
| 3702 | 5,552 | 632 | 2,144 | 13 | — | 221,198,319,170 | $>2.09\times10^{33}$ |
| 5954 | 6,158 | 959 | 2,120 and 2,925 | 394 | — | 495,349,473,100 | $>6.20\times10^{33}$ |
| 17666 | 33,078 | 6,920 | 9,619 | 306 | — | 2 | 56,894 |

## One exterior, several centers

Use the digit files in [short cycles](short-cycles.md), [center powers](center-powers.md), [deep centers](deep-centers.md) and [center branches](center-branches.md). Each eight-step return here grows on steps 2, 4, 6 and 8. Take the initial word and the word after four steps with one padding pair removed. Each supplies a different center. For base 5954 do this for both returns.

At each phase all choices share the two exterior words, the padding digits $a,c$ with $a+c=b-1$, and the parity of the center length. Center $Z_i$ has length $2R_i$ at a short phase and $2R_i+1$ at a long phase. An overbar means replacing each digit by its complement to $b-1$. Construct an interior recursively, then attach the exterior words once.

```math
U\ \longrightarrow\ Z_i,\qquad aUc,\qquad
\begin{cases}
 Z_i c\,\overline U\,a Z_i & \text{short},\\
 Z_i\,\overline U\, Z_i & \text{long}.
\end{cases}
```

Any index may be used at each level. The [one-center identity](switch-codes.md) applies to the outermost layer since it uses only the incoming carry and the two change-of-length factors of the inner word. These agree for every choice. Induction gives the same code at the next phase, with one new outer padding pair exactly on a change from long to short. A fixed mismatch in the exterior excludes every palindrome.

## Reading and counting

At phase zero no center begins and ends in the padding pair. Reading the first and last $d$ digits identifies its index. This works for both a terminal and a wrapper since $d$ does not exceed the shortest center length. Their lengths distinguish those two cases. In a wrapper strip its sides and undo the complement. Thus the code is unique.

Equal initial lengths imply equal lengths at every common time. If two trajectories meet at times $s<t$, determinism would make the shared length sequence eventually periodic with period $t-s$. This contradicts unbounded growth. At equal times one can continue to phase zero, remove the known number of padding pairs and decode. This proves disjointness even for all later representatives.

At phase zero put $n$ equal to half the interior length. An ordinary pad costs 1, a wrapper costs $2R_i+1$, and a terminal costs $R_i$. Counting by the outermost choice gives

```math
C(n)=C(n-1)+\sum_i C(n-2R_i-1)+\sum_i [n=R_i],
\qquad C(j)=0\quad(j<0).
```

At any digit width $D$ take $n=\lfloor D/2\rfloor-w$. For odd $D$ advance each seed to the next width. The resulting lower bound is $C(n)$. For base 5954 the generating function is

```math
\sum_{n\ge0} C(n)z^n=\frac{2z^{2120}+2z^{2925}}{1-z-2z^{4241}-2z^{5851}}.
```

[Lean](../formal/MixedCount.lean) proves the general lower bound with a doubled cost, $2n+1$, the short interior length plus one. The [two kernels](../results/mixed_centers_lean.json) replay the proof. [Python](../scripts/mixed_centers.py) verifies the concrete phase equations, the markers and the table, and tests a mixed word for two periods in each base.

```sh
python3 scripts/mixed_centers.py --lean
```
