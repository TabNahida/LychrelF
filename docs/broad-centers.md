# Six more bases with an eight-step return

**English** · [简体中文](broad-centers.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Each line below identifies a strict Lychrel number. In each base, at every digit length starting at the listed one, at least two trajectories are disjoint even if the two clocks start at different times. The last column counts enough digits at **each end of the center** to distinguish two choices.

| Line | Base $b$ | Digits | End width $w$ | Radius $r$ | Left pad $a$ | Marker |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 8762 | 268,848 | 878 | 133,546 | 8761 | 36 |
| 2 | 22242 | 87,664 | 3,654 | 40,178 | 0 | 278 |
| 3 | 29754 | 129,318 | 10,053 | 54,606 | 0 | 107 |
| 4 | 42626 | 28,180 | 1,387 | 12,703 | 42625 | 19 |
| 5 | 63870 | 114,802 | 41,464 | 15,937 | 0 | 173 |
| 6 | 90866 | 71,686 | 23,961 | 11,882 | 90865 | 24 |

Decompress the [six digit strings](../results/broad_centers.txt.xz) with XZ. Each line lists decimal digits of the indicated base, most significant first, separated by commas. The [index](../results/broad_centers.json) gives lengths and checksums. No minimality of the inputs or centers is assumed.

## Why the construction continues forever

Split each line into $XMY$, with $w$ digits in each of $X,Y$ and $2r$ in $M$. Put $c=b-1-a$. A superscript on a digit repeats it. The successive changes in length are `01010101` and the first and last digits differ in all eight phases.

```math
W(k)=Xa^kMc^kY,\qquad T_b^8 W(k)=W(k+2)\quad(k\ge0).
```

[Lean and Nanoda](../results/broad_centers_lean.json) verify the six concrete numbers. The [independent check](../scripts/broad_centers.py) verifies coefficient identities in $b^k$. It also verifies a second center obtained after four steps by removing one pad at each side. The [two phases](center-branches.md) share the same exterior throughout the cycle. This allows the [mixed-center construction](mixed-centers.md) to be applied separately in each base.

## Counting disjoint trajectories

Given a digit length $D$, put $n=\lfloor D/2\rfloor-w$. A terminal costs $r$, a wrapper costs $2r+1$ and a pad costs one unit. With $j$ wrappers, choose their positions among all pads and wrappers. Each wrapper and the terminal independently have two choices. This gives the lower bound

```math
\sum_{j\ge0,\ r+(2r+1)j\le n}2^{j+1}\binom{n-r-2rj}{j}.
```

At one million digits these bounds in table order are **393,938**, $>2.54\times10^{23}$, **3,331,875,491,154,966**, $>2.37\times10^{71}$, $>5.74\times10^{52}$ and $>2.37\times10^{72}$. The marker depths certify unique decoding. An independent recurrence agrees with the exact integers in the index.

## Reproduction

The first command uses the compressed numbers. The optional search rebuilds them from scratch. The [C++ traversal](../scripts/center_branches.cpp) checks every ancestor on the current path for full equality and also caches a sample of visited states. The six searches together expand 28,264,447,547 nodes including revisits. A limit reached without a match leaves the question open.

```sh
python3 scripts/broad_centers.py
xmake -b center_branches
python3 scripts/broad_centers.py --search --lean
```
