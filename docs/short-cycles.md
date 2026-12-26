# Eight bases with six- or eight-step returns

**English** · [简体中文](short-cycles.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** These eight bases extend the [index](bases.md) from 410 to 418. Each construction gives a strict Lychrel number of **every length from the indicated length on**. In the four eight-step cases there are **two disjoint trajectories** from two digits beyond that length on.

## 1. Read a digit line

Every entry in the [digit file](../results/short_cycles.txt) is one base-$b$ digit written in decimal. Read each line from left to right, most significant digit first. Let $w$ be the common width of the two ends and split the line into $X,C,Y$ with $|X|=|Y|=w$. Here powers denote repetitions of a digit.

```math
W(k)=X\,a^k C\,d^k Y,\qquad d=b-1-a,\qquad T_b^p(W(k))=W(k+h)\quad(k\ge0).
```

| Line | Base | Initial digits | $w$ | $a$ | $p$ | $h$ | Farthest first mismatch, counting from 1 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 114 | 272 | 73 | 0 | 8 | 2 | 1 |
| 2 | 126 | 182 | 28 | 0 | 8 | 2 | 1 |
| 3 | 242 | 694 | 170 | 241 | 8 | 2 | 1 |
| 4 | 668 | 644 | 10 | 667 | 6 | 1 | 2 |
| 5 | 834 | 826 | 93 | 0 | 8 | 2 | 1 |
| 6 | 1172 | 478 | 47 | 1171 | 6 | 1 | 8 |
| 7 | 10113 | 190 | 18 | 10112 | 6 | 1 | 3 |
| 8 | 33473 | 702 | 44 | 33472 | 6 | 1 | 3 |

The [phase table](../results/short_cycles.json) gives all mismatch positions, starting at zero. For base 1172 the endpoints alone would miss the proof. The first disagreement is in pair eight at steps 1 and 4. The width grows without bound, at most one digit per addition, which proves the assertion about lengths.

## 2. Why one check covers all repetitions

In each phase split the ordinary iterate of the original line at the same width $w$. The inserted high-side digit is $b-1$ times the preceding carry bit in the cyclic table. Write $z=b^k$, $m=b-1$, $v=b^w$, $t=b^{|C|}$, and use brackets for base-$b$ value. Geometric summation gives

```math
m[W(k)]=m[Y]-dv+(m[C]+d-at)vz+(m[X]+a)tvz^2.
```

Reverse the three fixed words, exchange the ends and swap $a,d$ for the reversed value. The verifier compares all three coefficients of the sum with the next phase. In the last step the next polynomial uses $b^h z$. Every mismatch lies inside the fixed ends. This proves the return and excludes palindromes for all phases, including time zero. [Lean](../formal/ShortCycles.lean) checks the eight explicit starts with the [general checker](../formal/RunCertificate.lean). The [replay](../results/short_cycles_lean.json) binds the exported integers to the digit lines.

## 3. Why the eight steps do not split into two identical rounds

For the four eight-step rows, $W(0)$ and $W(1)$ never meet, even at different times. Both grow on every second addition. If they met, their next growth bits would agree. Equal lengths would then force the trajectory from the shorter word to be exactly four steps ahead. Continue together until the other trajectory returns to phase zero.

This would require $T_b^4(W(k))=W(k+1)$ for some even $k$. Both sides have the same fixed ends and the same two variable runs of length $k$. Remove them. The remaining middles already differ at the following zero-based offsets. This comparison uses the [integer certificate](../scripts/short_cycles.py) separately from the Lean statements.

| Base | Offset | Phase four | Next seed |
|---:|---:|---:|---:|
| 114 | 4 | 41 | 97 |
| 126 | 14 | 25 | 24 |
| 242 | 18 | 78 | 199 |
| 834 | 2 | 624 | 417 |

## 4. Reproduce

Run the first command for the arithmetic proof alone. The last two reconstruct the search paths and replay both kernels. The search for base 834 needs about 2 GiB. The table gives explicit examples without a claim of least starting value or priority.

```sh
python3 -B -I scripts/short_cycles.py
xmake build paired_short
python3 -B -I scripts/short_cycles.py --search --lean
```
