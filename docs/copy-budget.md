# How many zeros keep two copies in step?

**English** · [简体中文](copy-budget.zh-CN.md) · [Topic index](topics.md)

Take a positive decimal integer $x$. Put its usual digit string at both ends of a longer word, **in the same order**. Between the copies write any string $V$, including the empty string, with $k$ zeros on each side. Keep any leading zeros of $V$. In the display, juxtaposition means concatenation.

```math
n=x\ 0^k\ V\ 0^k\ x .
```

Write $T$ for decimal reverse-and-add. We want the first and last blocks of $T^j(n)$ both to read exactly $T^j(x)$, using the **new** width of $T^j(x)$, for every $0\le j\le t$. The following numbers of zeros per side suffice.

| Reference | Sufficient $k$ | At $t=100$ |
|---|---:|---:|
| Any $x>0$ | $\lfloor (3t+10)/5\rfloor$ | 62 |
| $196$ | $\lfloor (3t+7)/5\rfloor$ | 61 |

More zeros always meet the same guarantee. Each time the reference is asymmetric, so is the whole word, regardless of the center. This gives a [finite way to copy a trajectory](guarded-comparison.md) through arbitrary data. A fixed finite padding gives no all-time conclusion about 196.

**Optimal universal rate.** If $\lfloor (at+c)/b\rfloor$ works for every $x$ and every $t$, for nonnegative integers $a,b,c$ with $b>0$, then $5a\ge3b$. With $a=3$ and $b=5$ one must have $c\ge10$. This only asserts optimality among those formulas. Already at $t=1$ a single zero per side suffices.

For 196 the [recorded growth sequence](decimal-copy.md) lowers the sufficient padding for ten million steps from 6,000,001 to **5,376,822** zeros on each side.

## 1. When is a zero needed?

At one step let $w$ be the current reference width and $k$ the remaining padding. Number the outside pairs from zero. The first pair beyond the zeros has index $i=w+k$. Let $e$ be the extra leading digit of the reference sum (zero if absent), and $h$ the carry from pair $i$ toward the high copy. Both are bits.

```math
d=\max(e,h),\qquad f=d-e,\qquad (w+k)_{\mathrm{next}}=i-f .
```

Whenever $d\le k$, the two new copies have width $w+e$ and at least $k-d$ zero pairs remain. A low carry out of the copy can use one zero. An incoming high carry is stopped by a zero. If no zero remains and $d=0$, neither carry crosses the boundary. The [column identities](../formal/CopyColumns.lean) also handle overlap and zero padding beyond the full word.

To predict the cost, keep the first **two** opposite-digit sums of the reference and the first **three** starting at $i$ in the large word. For each block add from the low side with carry zero and from the high side with either incoming bit. Read both output streams from the outside inward.

* If $e=1$, prepend 1 to the reference high stream.
* If $d=1$, prepend $h$ to the middle high stream. If $f=1$, prepend zero to the middle low stream as well.
* Sum the two streams of each block pairwise. Keep two or three entries as before.

## 2. Paying for a step

The reference has $18\cdot19=342$ possible sum pairs. The middle has $19^3=6859$ possible triples. Each of the 2,345,778 combinations permits two incoming bits per block. Treating them as independent can only add possibilities. The [class maps](../results/copy_classes.txt) reduce the two sets to 25 and 28 classes. Record every projected edge, joining only edges with the same $e$. The 62 reference edges and 203 middle edges give 6,462 inequalities for a table of 700 nonnegative integer prices $P$.

```math
0\le P\le10,\qquad 5d+P_{\mathrm{next}}\le3+P .
```

The [finite verification](../formal/CopyPrice.lean) includes the maps and checks every edge. For 196 the first two sums are 7 and 18. All 28 prices on that row are at most 7. Summing for $j$ steps gives $5\sum d\le 3j+P_0$. There is no circular assumption about zeros remaining. If the next charge would be the first to exceed $k$, the forecast inequality already bounds that proposed charge together with all previous ones by $\lfloor(3j+P_0)/5\rfloor\le k$. This contradiction justifies the [arithmetic step and induction](../formal/CopyBudget.lean).

## 3. Why the coefficient cannot be lowered

For every positive $m$ there is a word of width $192m-2$ with a $60m$-digit reference, a $60m$-digit center and $6m-1$ zeros per side. Its first failure occurs at step $10m$. The [two arrays of sums](../results/copy_cycles.txt) encode 0 through 18 as `a` through `s`.

| Array | Time phases | Initial columns | Repeating columns |
|---|---:|---:|---:|
| Reference | 8 | 39 | 20 |
| Center | 10 | 25 | 18 |

Extend each row by repeating its last block. Take the first $30m$ entries of row zero of each array. Realize each sum $q$ with the high digit $\min(q,9)$ and the low digit $\max(0,q-9)$. This gives actual finite integers. The arrays describe the outside pairs only while enough columns remain.

Check the column equations across the seam as well. No three consecutive sums are all 9, so at most three additional columns settle the high carry. Low carries propagate from the outside. Each step can therefore discard three columns and preserve the rest. The reference grows on odd phases, numbered from zero. Only phases divisible by ten require a zero in addition to this growth. After $j$ steps the number used per side is

```math
\lfloor j/2\rfloor+\lceil j/10\rceil .
```

At $j=10m-1$ the zeros are exhausted and three columns still agree with the prediction. The next reference gains a leading 1. At that position on the low side of the large word the sum is 9 and the carry is 1, giving 0. This proves the [failure for every $m$](../formal/CopyRepeat.lean). Any smaller slope with fixed additive allowance fails for large enough $m$.

Finally take $x=9$, $V=99$ and $k=4$. After five additions `900009900009` becomes `1089013928320890`, while 9 becomes `10890`. The last five digits differ. Consequently $\lfloor(15+c)/5\rfloor$ must be at least 5. This forces $c\ge10$ in the [exact rate theorem](../formal/CopySharp.lean).

## 4. Reproduction

Python reconstructs the projected graph, checks the packed Lean constants and tests literal examples up to 3,070 digits. The C++ search also solves the full uncompressed price problem and recovers the two spatial cycles. The [finite checks](../results/copy_budget.json) and [two kernel checks](../results/copy_budget_lean.json) are separate. The last command requires the Lean replay tools.

```sh
xmake -b copy_budget
python3 -B -I scripts/copy_budget.py --search
python3 -B -I scripts/copy_budget.py --lean
```
