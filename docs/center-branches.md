# Base 17666 and four disjoint trajectories in base 5954

**English** · [简体中文](center-branches.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Base **17666** joins the catalogue with a strict Lychrel number of 33,078 digits. Starting at that width, every larger width also has at least two representatives with disjoint trajectories. In base **5954**, the new center combined with the [earlier one](deep-centers.md) gives at least four disjoint trajectories at every width from 7,768 onward.

## The two new starting words

The [digit file](../results/center_branches.txt) uses comma-separated digits, most significant first. In each row reserve $w$ digits at each end, leaving a center of length $2r$. The last column is the number of expanded nodes up to the first match in the specified depth-first traversal. It can include repeat visits.

| Line | Base | Digits | $w$ | $r$ | Nodes |
|---:|---:|---:|---:|---:|---:|
| 1 | 5954 | 7,768 | 959 | 2,925 | 226,185,837 |
| 2 | 17666 | 33,078 | 6,920 | 9,619 | 653,805,959 |

Write the row as $XMY$. Put $n=b-1$, and write superscripts on digits for repetition. The eight phases have successive width changes `01010101`. At every phase the first and last digits differ, including at time zero. With $k\ge0$,

```math
W(k)=Xn^k M0^k Y,\qquad T_b^8 W(k)=W(k+2).
```

The [Lean and Nanoda report](../results/center_branches_lean.json) checks both concrete starts against the strict definition. The polynomial identities are also verified in Python. The word on the second line has the shortest possible **return period** in the [growing-word model](center-powers.md). Neither initial value is claimed to be the smallest Lychrel number in its base.

## Separating the trajectories

After four additions to $W(0)$, remove one maximal digit immediately after $X$ and one zero immediately before $Y$. Call the remaining center $N$. Put $V(k)=Xn^k N0^k Y$. The [independent digit check](../scripts/center_branches.py) verifies the new starting word again, including its unpadded end case.

```math
T_b^4 W(k)=V(k+1),\qquad T_b^4 V(k)=W(k+1).
```

For base 5954 also take $W(805)$ and $V(805)$ from the earlier 6,158-digit construction. This aligns all four starts at 7,768 digits. The [first mismatches](../results/center_branches.json) counted from the left starting at 1 are as follows.

| Comparison | Position | Digits |
|---|---:|---|
| 5954, earlier pair | 1,858 | 4478, 4479 |
| 5954, new pair | 1,053 | 4478, 4479 |
| 5954, any earlier vs any new | 961 | 5953, 2976 |
| 17666, new pair | 7,227 | 883, 9716 |

A meeting would force identical future length changes. Since the schedule alternates, the meeting times have the same parity. Every two additions gain one digit, so equal lengths force equal times. Continue to the next multiple of eight. At that point all the mismatches above have moved inward by the same amount and still distinguish the words. The width tends to infinity without skipping a length. This proves the stated bounds.

## Reproduction

The [depth-first search](../scripts/center_branches.cpp) shares its [transition and path reconstruction code](../scripts/paired_walk.hpp) with the [breadth-first search](../scripts/deep_centers.cpp). Each group occupies at most 40 bits. A bounded cache stores whole keys in selected slots. A replacement can cause a revisit. Only equality of the full keys can suppress a branch. Reaching a resource limit leaves the search undecided. This traversal makes no minimality claim about either radius.

```sh
python3 scripts/center_branches.py
xmake -b center_branches
python3 scripts/center_branches.py --search --lean
```
