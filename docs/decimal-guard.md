# An arbitrary middle with the first ten million mismatches of 196

**English** · [简体中文](decimal-guard.zh-CN.md) · [Topic index](topics.md)

**Result.** In a decimal word, read digit pairs from the two ends. Require the first three sums to be $7,18,7$, followed by $k$ zero sums. The remaining $r$ middle digits are completely free, including the case $r=0$. For $k=1666667$, all these integers avoid palindromes through **10,019,558 additions**.

For the first ten million additions the growth bit and the first unequal pair at **every** step agree with [196](decimal-orbit.md). This is a finite statement. It does not require the complete outer copies used in the [uniform copying theorem](copy-budget.md).

For example, write the digit string `196` twice in the same order, with $k$ zeros on each side of an arbitrary middle $V$. Replacing the two copies by `393` and `494` also works. At length $2(k+3)+r$ the count is exactly

```math
7\cdot1\cdot8\cdot10^r=56\cdot10^r.
```

The first split forbids a leading zero. Sum 18 forces two nines. The third split allows zero on either side. The outer sum 7 is odd, so time zero is safe as well.

| $k$ | Steps with the same first mismatch | Tail limit | Known pairs left | Extra steps |
|---:|---:|---:|---:|---:|
| 16,667 | 100,000 | 4,096 | 73 | 99 |
| 166,667 | 1,000,000 | 4,096 | 934 | 1,327 |
| 1,666,667 | 10,000,000 | 6,144 | 13,833 | 19,558 |

These are three verified choices of $k$. Neither minimality nor a general linear rule for all horizons is asserted.

With no required zeros the earliest possible palindrome is at step 10. With one zero pair it is at step 14. Both are sharp over [every finite middle](decimal-delay.md).

## What is known at a cut

Index the sums from zero, writing $q_i$ for the sum in the reference orbit of 196. Read the **whole** number in each direction, padding with zeros only after its full length. Initially this gives $7,18,7,0,0,\ldots$. At each step keep

* the first $m$ sums, which agree with the reference, initially with $m=k+3$,
* a set $S$ of possible next strings of $L\le12$ sums, initially the single empty string.

The invariant includes all actual inputs and the padded reference. Let $j$ be the last index below $m$ where $q_j\ne9$. The verifier requires it to exist. The high carry going out of that position is fixed, so the width change $e$ agrees with the reference. Low digits are fixed through index $m-1$.

Take every tail in $S$ with both possible incoming high carries at its inner end. If they all induce the same high carry into the known block, keep $h=m$. Otherwise a change can propagate across the final nines up to and including position $j$. After accounting for the possible new leading 1, keep

```math
h=\min(m,j+e).
```

The first $h$ high and low digits of the output match their reference digits separately. The reference mismatch must lie strictly before $h$. The next uncertain sums are computed for every choice above, keeping at most $\min(12,m+L-h)$ sums starting at $h$. If the set is too large, remove the innermost symbol **from every string** and take distinct prefixes again. No possible prefix is thrown away. Set $m=h$ and repeat.

Finally use only the known pairs and the [two-carry argument](decimal-orbit.md). At the longest horizon the 13,833 pairs force 19,558 more mismatches. Eight pairs remain at the last successful step. The next step is inconclusive from that information.

The same extension applies to 196 itself. For 196 and every member $n$ of the last family, the [frequency inequality](decimal-window.md) after step 10,019,558 gives

```math
11H(n,t)\le\max(0,t-10019455).
```

## Independent checks

The [generator](../scripts/decimal_guard.cpp) packs one sum into five bits. For each step it writes $m$, the length $m-1-j$ of the final run of nines, $q_j$ and the low carry into $j$. These use 4, 2, 1 and 1 bytes in little-endian order. A [CPU](../scripts/decimal_orbit.cpp) or [CUDA](../scripts/cuda_orbit.cu) replay verifies these values against the complete integers. The ten-million-step replay on CUDA matched both ordinary transcripts byte for byte.

The [separate auditor](../scripts/audit_decimal_guard.cpp) reconstructs the tail sets by ordinary integer division. For ten million additions it processed 19,401,041,810 tail states, counting repeats at different times. The [Python checker](../scripts/decimal_guard.py) enumerates whole prefixes in small cases, tests altered records and independently recomputes all three extensions. The [report](../results/decimal_guard.json) identifies the raw files by their hashes.

```sh
xmake -j 4 decimal_orbit decimal_guard audit_decimal_guard
python3 -m unittest tests.test_decimal_guard
python3 scripts/decimal_guard.py --long
```

For an additional GPU replay, build `cuda_orbit` and add `--cuda` to the last command. To retain the data, add `--keep` followed by a new directory name.
