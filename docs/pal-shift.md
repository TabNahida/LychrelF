# Which shifts start at a palindrome?

**English** · [简体中文](pal-shift.zh-CN.md) · [Topic index](topics.md)

Let $b\ge2$, $x>0$ and assume $T_b^j(x)=bx$. There is an exact test for a palindrome at time zero.

```math
x=R_b(x)\quad\Longleftrightarrow\quad b=2^j .
```

Here $R_b$ reverses unpadded digits. When $b=2^j$, the complete list is the set of palindromes with only digits 0 and 1. Every one of the first $j$ terms, counting the input, is a palindrome. The next addition appends a zero. There are $2^{\lfloor(D-1)/2\rfloor}$ such inputs of width $D$.

In base eight, for instance, `1001` becomes `2002`, `4004` and then `10010`. An extra step in the **delay** changes the conclusion completely. In that same base, $T_8^4(x)=8x$ implies [strict palindrome avoidance for all time](shift-certificate.md).

## Proof

Put $m=2^{j-1}$. The last addition is the sole overflow. If the input is palindromic, the leading and units digits both equal 1. Hence $b=2m+A$ by the [outer-column equation](shift-rigidity.md). The second high digit is at most one, so the second pair sum starts at 0 or 2 if present. No earlier carry enters at the low end. Until addition $j-1$, the sum just before addition $i+1$ is below $3\cdot2^i$, since the next sum is at most twice the previous one plus one. Even adding the incoming high carry leaves the result below the base. Thus the high carry code $A$ is zero. At width one there is no second pair, with the same conclusion.

Conversely, let $b=2m$. Read from both ends. Initially all earlier external carry codes vanish. On the final addition the outgoing high carry equals the current high input digit $h$, and the incoming low carry equals the preceding low digit. These properties propagate to the next pair.

Indeed, let $l$ be the low digit and $C$ the code of high carries entering this pair before the last addition. With both external codes zero, no low carry can leave the pair in those additions. The resulting sum just before the last addition is $m(h+l)+C$, where $0\le C<m$. The final low output matches the incoming bit, and its high output is consistent with carry $h$, so this sum must be $bh$. It follows that $l=h\le1$ and $C=0$. The final high output equals the inward carry, proving the induction. To see sufficiency directly, the digits 0 and 1 double in place until the last addition. See the [Lean theorem](../formal/PalShift.lean).

## Time zero and later visits

A nonpalindromic input can still visit a palindrome before a shift. In base 17, with all values shown in decimal, the first addition gives the five digits $[4,9,6,9,4]$.

```math
84544\longrightarrow380192\longrightarrow760384
\longrightarrow1437248=17\cdot84544.
```

## Verification

The [native scan](../scripts/one_shift.cpp) starts from every positive integer of each complete width with $b^D\le2^{28}$, in bases 3 through 32 and bases 63 and 127. The first increase in width ends a trial because a final zero requires an overflow on that addition. The [table](../results/one_shift.json) records 612 hits from 3,255,402,159 starts. [Python](../scripts/one_shift.py) replays the integers, enumerates masks independently and checks the classification in each applicable base.

The [proof report](../results/one_shift_lean.json) also covers the [sharp palindrome time](one-shift.md), [duration](shift-duration.md) and [Mersenne classification](mersenne-shifts.md). The final command compiles the proofs and runs Lean and Nanoda, including a rejection test on an altered proof.

```sh
xmake -b one_shift
python3 scripts/one_shift.py
python3 scripts/one_shift.py --native build/native/one_shift --workers 3
python3 scripts/one_shift.py --lean
```
