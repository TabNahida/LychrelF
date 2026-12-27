# Two disjoint trajectories in base 5954 from 6,155 digits

**English** · [简体中文](deep-centers.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** In base 5954, every length $D\ge6155$ occurs on each of two disjoint strict Lychrel trajectories. The [two starting integers](../results/deep_starts.txt) themselves have no positive predecessor. The bound 6,155 is a proved starting width. Minimality is open.

## 1. The eight-step identity

Write $T$ for reverse-and-add in this base. Split the [6,158 digits](../results/deep_centers.txt), listed from most significant to least, into $X,M,Y$ of lengths 959, 4,240 and 959. Each comma separates two digits. With exponent denoting repetition, set

```math
W(k)=X\,(5953)^k\,M\,0^k\,Y,\qquad T^8 W(k)=W(k+2)\quad(k\ge0).
```

The first and last digits are $(1,5951)$ at even phases and $(5953,5952)$ at odd phases. Every second addition increases the width by one. In each of the eight phases the value and its reversal are quadratic polynomials in $5954^k$ after multiplication by 5,953. [Checking their coefficients](../scripts/paired_seeds.py) proves the identity for every $k$. The [Lean replay](../results/deep_centers_lean.json) checks the concrete start and its infinite palindrome avoidance.

## 2. Two shorter starts

For the first and second lines of the [shorter data](../results/deep_starts.txt), call the integers $u,v$. Both have leading digit 5,952 and last digit 5,953. An addition with overflow would start with one. Without overflow the high digit is at least the low one. This proves the root assertion.

```math
T^5(u)=W(0),\qquad T^9(v)=W(1).
```

The [finite entrance check](../results/deep_starts.json) tests every intermediate width and rejects palindromes. To prove that the two orbits never meet, the key is a strict inequality between **consecutive** terms.

```math
T^3 W(k)<W(k+1)<T^4 W(k).
```

The left comparison follows from length. For the right comparison, the first different digits at $k=0$ are 4,478 and 4,479, at position 1,054 from the left. Inserting the same $k$ pairs preserves the order. The [formal proof](../formal/StrideGap.lean) checks both comparisons by coefficient inequalities in $5954^k-1$.

If a meeting occurred, advance both orbits to a later term of the form $W(2j+1)$ on the second orbit. This term lies strictly between two consecutive values on the first, an impossibility because positive orbits strictly increase. Each orbit is unbounded and gains at most one digit at a time, so each visits every larger width.

## 3. Finding and verifying the integers

The [center search](../scripts/deep_centers.cpp) takes the two-step exterior `01` four times and joins two identical temporal groups as in the [earlier construction](center-powers.md). It processes 636,840,249 states before finding the first closure at radius 2,120. A reversible permutation splits each 64-bit key between a bucket index and an exact suffix. For reconstruction each new child contributes a branch index. A delimiter ends each parent’s list. Scanning this sequence backwards recovers the selected path and replay restores the time order.

The [inverse search](../scripts/deep_profiles.cpp) runs five steps backwards from $W(0)$ and from the fourth phase with one pair removed. Each layer stores possible lists of opposite digit sums, sharing identical continuations. The independent [entrance verifier](../scripts/deep_starts.py) uses only the saved digits. Its [two-kernel report](../results/deep_starts_lean.json) covers both starts, disjointness and every width. It also records rejection of a deliberately altered proof.

The first two commands replay the proofs from the digit files. The remaining commands rebuild and repeat the searches. The center search needs several gigabytes of memory.

```sh
python3 scripts/deep_centers.py --lean
python3 scripts/deep_starts.py --lean
xmake -b deep_centers
xmake -b deep_profiles
python3 scripts/deep_centers.py --search
python3 scripts/deep_starts.py --search
```
