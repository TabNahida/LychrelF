# Decimal growth near one new digit every four steps

**English** · [简体中文](decimal-quarter.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** A positive decimal integer gains at least $(t-4)/4$ digits in $t$ reverse-and-add steps. How often can it approach this lower bound?

**Dichotomy.** Write $g_t$ for the number of new digits. Either the growth bits eventually repeat `0001` up to rotation, or $4g_t-t$ tends to positive infinity. Even a fixed upper bound on this difference **along a single unbounded subsequence** forces the repeating tail. The condition $g_t/t\to 1/4$ alone would be weaker.

This is a restriction on all orbits. Whether any integer sustains `0001` forever remains open here. Compare the [upper growth boundary](decimal-deficit.md), where equality to bounded error forces alternation.

## 1. Counting the excess

Use the [outer-sum credit](decimal-spatial.md). At an addition let $A$ be the sum of the first and last digits, counting a single digit twice. Write $A'$ for the next sum and $G$ for the growth bit. Continue through palindromes.

| $A$ | 1 | 2 | 3–5 | 6–10 | 11–18 |
|---|---:|---:|---:|---:|---:|
| $P(A)$ | 4 | 3 | 2 | 1 | 0 |

```math
u=4G-1+P(A)-P(A'),\qquad
4g_t-t=P(A_t)-P(A_0)+\sum_{i=0}^{t-1}u_i .
```

For each $A$ there are at most two possibilities, according to the carry arriving at the leading digit. In all 36 cases $0\le u\le3$. This [identity](../formal/QuarterCost.lean) proves the digit bound. Starting at 10000, four steps give no gain, so the constant 4 is sharp. Call a step with $u=0$ quiet. A quiet step may gain a digit.

If $4g_t-t$ stays bounded above along an unbounded subsequence, the nondecreasing integer sum of the charges $u$ must stop increasing. From the ninth quiet step of this tail onward, the only possible outer sums cycle through $1,2,5,10$. The next section proves the restriction to these four values. The only edges with $u=0$ within the set give this order and the growth bits `0001`. Conversely any tail gaining exactly one digit in every four steps gives a bounded difference. [Lean proof of both directions](../formal/QuarterLimit.lean).

## 2. Two runs of nine quiet steps

Between two runs of nine quiet steps, take a middle interval of **any length**. If the sum of $u$ over the interval is less than 6, delete initial and final zeros. Only four words can remain. The table gives actual decimal starts, with enough quiet steps on either side to apply the result.

| Sum | Trimmed charges | Start | Zeros before and after |
|---:|:---|---:|:---|
| 0 | empty | 10349 | 9 + 1 quiet step + 9 |
| 3 | `3` | 100474 | 13 + 9 |
| 3 | `1001001` | 10019949 | 13 + 9 |
| 5 | `23` | 1001874 | 14 + 9 |

Neither nine can be replaced by eight. From 10124 the charges are nine zeros, `30001` and eight zeros. From 10806592960 they are eight zeros, `1001001001` and nine zeros. Both middle sums are 4. [Lean examples](../formal/QuarterExamples.lean).

## 3. Why three pairs suffice

Use three opposite sums $A,B,C$, padding past the [full width](decimal-padding.md) with zeros. There are $18\cdot19^2=6498$ states. Try both incoming high carries at the third pair. This gives 12,996 moves. Any actual addition occurs in the graph. An arbitrary graph path need not come from an integer.

At every cut in the middle let $i$ be the charge already paid and $j$ the amount left. Propagate reachability from the end of nine quiet steps to the cut, and backwards from the start of nine quiet steps to the same cut. Keep totals 0 through 5 in both directions. These are the only possibilities with $i+j<6$. Write $S=\{1,2,5,10\}$.

| $i$ | $j$ | Possible $A$ |
|---:|---:|:---|
| 0, 3 or 5 | 0 | $S$ |
| 0 | 3 | $S\cup\{4,9\}$ |
| 1 | 2 | $3,6,12$ |
| 2 | 1 | $3,7,14$ |
| 0 | 5 | $S\cup\{4,9,18\}$ |
| 2 | 3 | $9$ |

For example, paying one unit first forces the move $1\to3$. At each following cut the table and the two candidate carries force the path $3,6,12,3,7,14,5$. The remaining charges are `001001`. A single payment of three goes from 9 to 10. The five-unit case uses $18,9,10$.

[Lean checks](../formal/QuarterFlow.lean) the boundary cases, closure of both sets under every move and the allowed sums at every cut. A [second induction](../formal/QuarterShape.lean) checks the remaining word from any cut. The generated [table](../formal/QuarterData.lean) is only a certificate. No assumption about the search program is needed for the proof.

## 4. A repeated growth block

Suppose the growth sequence repeats a block of length $p>0$ from now on. The block need not have least period $p$. Let $g$ count its ones and $E=4g-p$. The [nine-bit decoder](decimal-gauge.md) gives the same period for $A$. Thus the sum of the charges $u$ on any turn is exactly $E$.

* $E=0$ forces `0001` up to rotation.
* $E=1$ is impossible.
* $E=2$ forces $p=2$ and alternation. The current integer then avoids every **positive** palindrome visit, and its successor avoids palindromes even at time zero.
* $E=4$ forces $p\le36$. The independent [period census](decimal-periods.md) leaves only `01` twice or `000100100011`. Both exclude arbitrarily late visits. This last enumeration uses C++.

For the proof, if $p>9E$, some nine consecutive charges vanish. Otherwise the $p$ disjoint nine-step groups in nine turns would cost at least $p$. Apply the middle-interval result between that quiet stretch and its next copy. This excludes 1, 2 and 4 for such periods.

For $E=1$ the remaining lengths are 3 and 7. For $E=2$ they are 2, 6, 10, 14, 18. Start at any step with $u>0$. Enumerate one closed turn of $A$ with the given total. For each word test whether the first two sums can follow it for at least $\max(9,p+5)$ steps. At lengths 3 and 6 also test three sums for nine steps. **Only $A=17,8$ survives**, at period 2. The inner sums were free to vary from one turn to the next. [Lean checks the finite deductions](../formal/QuarterTiny.lean) and the [resulting theorems](../formal/DecimalQuarter.lean).

For $E=3$ or 5 and $p>9E$, the same proof puts a complete turn into the four shapes of Section 2 after rotation. Following the single-pair edges gives three possible families of growth bits. Up to rotation, append any number of `0001` blocks to `00011` or `000100101` for $E=3$, and to `0000111` for $E=5$. In fact the positive charges fix the outer-sum paths in Section 3. The quiet return to the start of that path follows $5,10,1$ or $10,1$, then possibly $2,4,9$ and 18. Its only repeatable loop is $1,2,5,10$. The charge shapes are formalized. This last translation to growth words is by hand.

## 5. Reproduction

[Python](../scripts/decimal_quarter.py) computes both sets of reachable states independently by breadth-first search. It checks every field against the [C++ table](../scripts/decimal_quarter.cpp) and verifies the [decimal examples](../results/decimal_quarter.json). The last command checks the [exported proofs](../results/decimal_quarter_lean.json) with two kernels.

```sh
xmake -b decimal_quarter
python3 scripts/decimal_quarter.py --search
python3 scripts/decimal_quarter.py --lean
```
