# An exact four-step criterion for minimum binary growth

**English** · [简体中文](binary-rate.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Let $T$ add the binary reversal and let $D_t$ be the bit length of $T^t(n)$, for any positive integer $n$. The orbit grows by one bit every two additions up to a bounded error **if and only if** some iterate $x$, with bit length $D\ge4$, satisfies

```math
T^4(x)=2x+3\cdot 2^{D-1}.
```

In every other case $2D_t-t$ tends to $+\infty$. The two alternatives are disjoint. The second allows sublinear excess. It does not imply a growth rate strictly above $1/2$.

**Which inputs are Lychrel?** The test certifies $x$ and every later term under both conventions. Check all terms before $x$ separately, including step zero for the strict convention and starting at step one for VanLandingham's convention. For example $22$ goes to $35$, then $84$, which passes since its next four outputs are $105,180,225,360$. $5$ and its first output $10$ lead to the same eventual regime, but $5$ is a palindrome and $T^2(5)=15$ is another one.

## 1. A fixed phase can be decided in finite time

For $D_0\ge4$, call a pair successful when its first step keeps the width. Its second step must then add a bit. Set $N=2^{D_0-2}$. The following three tests are equivalent.

1. Every pair starting at times $0,2,4,\ldots$ succeeds.
2. Pairs indexed from $0$ through $N+4$ all succeed.
3. For some $i$ with $i+2\le N$, the first $i$ pairs succeed and $T^{2i}(n)$ passes the four-step test.

Every one of these conditions proves strict palindrome avoidance from time zero. In practice stop at the first failed pair or the first passing sample. The bound applies to this fixed phase. A failure leaves open what happens after a later change of phase. The [cycle proof](half-cycles.md) explains why every successful infinite wait reaches the test.

The [shorter decision bound](half-limits.md) reduces the sufficient number of pairs from $2^{D_0-2}+5$ to $O(1.306205^{D_0})$. At 44 bits, 292,133 pairs suffice.

## 2. Why bounded error is enough

The growth argument works for every $b=2^r$, $r\ge1$. Use base-$b$ lengths and put $R=r+1$. In $R$ steps at least one digit must be gained. Until a carry creates a digit, the sum of the outside digits at least doubles. Define $E(t)=R D_t-t$. Thus

```math
E(t+R)\ge E(t),\qquad E(t+s)\ge E(t)-r\quad(s\ge0).
```

If $E$ is unbounded above, the second inequality forces divergence to infinity. Otherwise choose a time with maximal $E$ on the tail of widths at least four. The same maximum holds every $R$ steps thereafter. An earlier overflow in any block would exceed that maximum. Conversely, this exact schedule makes $E$ bounded.

Three consecutive blocks with the latest possible overflow force the first input to have the form `10 C 00`. The outer digits initially sum to one. The next block forces the preceding exterior doubling to be exact. The second pair of digits then starts with sum at most one. A positive sum would give at least two at the start of the next block, contradicting the third delay. The [outer-digit proof](../formal/SlowRegime.lean) also shows every intermediate step is nonpalindromic. This part holds in every stated base. The deduction of the four-step equality uses binary digits.

## 3. Exact counts through 44 bits

The [C++ enumeration](../scripts/half_cycles.cpp) covers all possible starting words `10 C 00`. Group the bits of $C$ by opposite sums, keeping the central bit separately for an odd length. A sum of one gives two orientations. Every member of a class has the same first image. For a hit at time zero the common fourth image determines at most one input. Check its opposite sums explicitly, then follow one shared orbit for the rest.

| Bits | Pass at once | Successful forever from pair zero | Latest first hit in additions | Longest finite run in pairs |
|---:|---:|---:|---:|---:|
| 7 | 1 | 1 | 0 | 3 |
| 16 | 9 | 549 | 20 | 9 |
| 24 | 81 | 108,026 | 36 | 17 |
| 32 | 737 | 22,447,973 | 56 | 27 |
| 40 | 6,895 | 4,703,117,891 | 72 | 31 |
| 42 | 12,060 | 17,888,474,256 | 80 | 33 |
| 43 | 15,941 | 32,379,278,395 | 82 | 38 |
| 44 | 21,089 | 68,328,114,187 | 84 | 37 |

In the last column we count only framed inputs. Other inputs of width at least four cannot complete three such pairs. At 44 bits the least start taking 84 additions is `11344707053756`. There are 1,408 starts at this delay. The least start with exactly 37 successful pairs before failure is `11221452971772`. The [full summary](../results/half_cycles.json) and [individual delay classes](../results/half_cycles.txt) distinguish finite runs (`F`) from first hits (`H`), both indexed by pairs.

Across widths 4–44 the sweep covers 2,199,023,255,551 framed inputs in 8,716,961,001 classes. Exactly **136,376,053,838** starts follow the prescribed phase forever. This counts starting integers. They may merge. Python checks every reported least example by literal integer reversal, exhausts the framed words through 16 bits and compares the immediate counts at every width with the [independent graph](slow-graph.md). The unrestricted theorems are [kernel-checked](../results/half_cycles_lean.json). The large finite counts come from enumeration.

```sh
xmake -b half_cycles
python3 scripts/half_cycles.py --search --lean
```
