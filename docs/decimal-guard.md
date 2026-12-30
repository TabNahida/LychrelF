# An arbitrary middle with 100,733,730 palindrome-free additions

**English** · [简体中文](decimal-guard.zh-CN.md) · [Topic index](topics.md)

**Result.** In a decimal word, read digit pairs from the two ends. Require the first three sums to be $7,18,7$, followed by $k$ zero sums. The remaining $r$ middle digits are completely free, including the case $r=0$. For $k=16666667$, all these integers avoid palindromes through **100,733,730 additions**.

[An additional check](decimal-reach.md) allows the first mismatches to move independently and extends the exclusion through step **100,733,743**.

Through step 100,733,730 the growth bit and the first unequal pair at **every** step agree with [196](decimal-100m.md). This is a finite statement. It does not require the complete outer copies used in the [uniform copying theorem](copy-budget.md).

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
| 16,666,667 | 100,000,000 | 6,144 | 134,171 | 733,730 |

These are four verified choices of $k$. Neither minimality nor a general linear rule for all horizons is asserted.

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

For the first three rows, use only the known pairs and the [two-carry argument](decimal-orbit.md). At ten million steps the 13,833 pairs force 19,558 more mismatches. Eight pairs remain at the last successful step. The next step is inconclusive from that information.

## Restarting at 100 million

The last row uses the same tail calculation twice. At step 100,000,000, take 134,171 digits from each end of the 41,388,546-digit number. Concatenate these two blocks, discarding everything between them. The resulting 268,342-digit reference has the prescribed ends. The actual term of 196 and the terms reached by all the free-middle inputs still have those ends as well.

Start with these 134,171 known pairs and an empty tail. Raise the tail limit to 65,536. For another **733,730** steps the verifier forces the width increment and the first mismatch, leaving five fixed pairs. The shorter reference finishes with 572,284 digits. The full orbit of 196 may have a different interior throughout this second calculation. Its actual width at the new endpoint follows by adding the same increments, giving **41,692,488 digits**.

For each member $n$ of this family and for 196, the [frequency bound](decimal-frequency.md) with the last nine cuts gives

```math
254H(n,t)\le\max(0,23(t-100733730)+1103).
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

At 100 million steps the [paired CUDA program](../scripts/cuda_pairs.cu) generated the orbit and the cuts together. The full-digit program checked each cut in 50 segments of two million additions. The combined transcript matches the [earlier 39-segment replay](../results/decimal_replay.json) byte for byte. The independent auditor processed 193,908,355,522 and 5,711,033,117 tail states in the two stages. The [two-stage report](../results/decimal_guard_100m.json) gives the segment boundaries and fingerprints.

The [reproduction script](../scripts/decimal_guard_100m.py) runs a short control without a directory argument. Use a fresh directory for a full run. The second Python command reuses the cuts and repeats the full-digit replay and both tail audits.

```sh
xmake -b cuda_pairs
xmake -b cuda_orbit
xmake -b decimal_guard
xmake -b audit_decimal_guard
python3 -B scripts/decimal_guard_100m.py --cuda --keep build/guard100
python3 -B scripts/decimal_guard_100m.py --cuda --read build/guard100
```
