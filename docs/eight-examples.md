# Disjoint eight-step pairs in bases 1045 and 2889

**English** · [简体中文](eight-examples.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** In each of these two odd bases, two strict Lychrel numbers of the same length produce trajectories that **never share an integer**, even at different times. They supply two representatives of every length from 2,646 digits in base 1045 and 859 digits in base 2889. By the [classification through seven steps](center-powers.md#2-a-common-classification-through-seven-steps), eight is the shortest growing-word return in both bases. The starting values need not be minimal.

## 1. Four explicit integers

Read a [digit line](../results/eight_examples.txt) from left to right, with each digit written in decimal. Split the line into $X,C,Y$, with both ends of width $w$. Put $n=b-1$. The two centers in each base are digitwise complements. Superscripts on single digits mean repetition.

```math
W(k)=X\,a^k C\,(n-a)^k Y,\qquad T_b^8(W(k))=W(k+1)\quad(k\ge0).
```

| Base | Lines | Digits | $w$ | Center digits | $a$ in line order | First unequal pair between trajectories |
|---:|---:|---:|---:|---:|---:|---:|
| 1045 | 1, 2 | 2,646 | 1,292 | 62 | 1044, 0 | 3 |
| 2889 | 3, 4 | 859 | 245 | 369 | 0, 2888 | 140 |

The [eight phases](../results/eight_examples.json) grow according to `10001000`, where 1 means an increase of one digit. The [polynomial check](short-cycles.md#2-why-one-check-covers-all-repetitions) verifies this at all padding lengths. In every phase there is an unequal opposite pair among the first three pairs **within** each number. This proves avoidance from time zero and the unbounded sequence of lengths skips no size.

## 2. Why the pair never meets

Suppose they meet at times $i$ and $j$. Their future growth schedules must agree. Since the schedule has least period four, $i-j$ is divisible by four. Each four steps add exactly one digit. The starting lengths agree, so equality of the two current lengths forces $i=j$. Compare the fixed ends at that phase. Counting pairs from the outside starting at one, the first difference **between** the two numbers is always in the pair in the last column. In base 2889 even the first 139 pairs agree.

The shorter starts were obtained by rotating a center search to phase 3 or 7 and removing two complementary digits around the center. The resulting eight-phase identities are checked afresh. This removal need not work for an arbitrary phase.

## 3. Many orbits at one length

After five steps in base 1045 or one in base 2889, both trajectories have short centers in the sense of the [switch construction](switch-codes.md). The [verifier](../scripts/eight_examples.py) checks the local identities there. Independent binary choices in each family preserve all the fixed ends. At any fixed code weight the two families start at the same length, so Section 2 separates them as well. For every $D\ge D_0$, the following lower bound counts disjoint trajectories with a $D$-digit representative.

```math
2 F_m\!\left(\left\lfloor (D-D_0)/2\right\rfloor\right),\qquad
F_m(k)=F_m(k-1)+F_m(k-m)\quad(k>0).
```

Here $F_m(0)=1$ and $F_m(k)=0$ for $k<0$. At odd surplus length, follow every trajectory until its next growth.

| Base | $D_0$ | $m$ | At 3,000 digits | At 4,000 digits |
|---:|---:|---:|---:|---:|
| 1045 | 2,648 | 65 | 2,482 | 38,941,675,584,392 |
| 2889 | 860 | 371 | 109,972 | 38,034,892 |

## 4. Verification

[Lean](../formal/EightExamples.lean) proves strict avoidance for the four explicit starts. The [two-kernel replay](../results/eight_examples_lean.json) checks both the base and the starting integer in each export. The separation depths and the switch inputs are separate integer checks. Run the first command for these checks alone.

```sh
python3 -B -I scripts/eight_examples.py
xmake -b paired_short
python3 -B -I scripts/eight_examples.py --search --lean
```
