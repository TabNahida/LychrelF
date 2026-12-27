# Counting moving-cut seeds, intermediate values and disjoint trajectories

**English** · [简体中文](cut-counts.zh-CN.md) · [Topic index](topics.md)

In every base $2^r$ with $r\ge1$ the [moving-cut construction](power-cuts.md) gives exactly the same counts. The table concerns **this family** of strict Lychrel numbers. Other families can overlap with it. A class means one trajectory up to eventual intersection, even at different times.

| Initial digits | Seeds | Distinct values after one round | Classes |
|---:|---:|---:|---:|
| 14 | 5 | 5 | 2 |
| 21 | 43 | 28 | 10 |
| 45 | 31,868 | 14,456 | 2,555 |
| 64 | 4,827,206 | 2,280,313 | 192,539 |
| 100 | 96,188,856,959 | 26,895,879,921 | 693,388,850 |
| 200 | 84,330,301,135,609,838,843,599 | 5,494,641,520,591,821,001,217 | 5,247,838,801,737,110,643 |

At 1,000 digits there are more than $2.94\times10^{118}$ seeds and $5.64\times10^{97}$ classes. Selecting one seed from each class gives pairwise disjoint forward trajectories. See [exact integers](../results/power_cuts.json).

## 1. Classes

By the [meeting theorem](cut-meetings.md), the class is determined by $w_2,\ldots,w_s$. Each part is at least seven and their sum is at most $D-7$. Every such ordered list occurs. Assign the remaining width to $w_1$. Start at $h_0=1$ and choose $h_i$ successively in $\lbrace 0,1\rbrace$ so that

```math
g_{i-1}=(w_i-6-h_{i-1}-h_i)/2
```

is integral. The numerator is then nonnegative, even at $w_i=7$. Reflect heights and gaps across the center and use the chunk formula. For $D\ge7$ the exact count is therefore

```math
 C_D=\sum_{j=0}^{\lfloor(D-7)/7\rfloor}\binom{D-7-6j}{j},
 \qquad\sum_D C_D x^D=\frac{x^7}{1-x-x^7}.
```

Equivalently $C_7=\cdots=C_{13}=1$ and $C_D=C_{D-1}+C_{D-7}$ from 14 onwards. The multiplier per added digit tends to the root of $z^7=z^6+1$ above 1, about 1.255423. The [earlier closed-walk construction](paired-orbits.md) has a larger asymptotic lower bound for even widths. Here all widths, membership and the exact first meeting time have simple descriptions.

## 2. Distinct values at any step

After $t$ additions put $q=\lfloor t/(r+1)\rfloor$. The [exact delay formula](cut-meetings.md) gives one representative for each remaining value. Keep only the initial heights

```math
 h_i\in\lbrace 0,1\rbrace\quad\lor\quad h_i\ge q+2.
```

To see this, reduce every height at most $q+1$ to its parity. Add half the decrease to each adjacent gap, keeping all $w_i$ fixed. The reduced seed has the same image at step $t$. If two reduced seeds were different and had the same image, a first unequal height would have maximum at least $q+2$, contradicting the delay formula. At $q=0$ nothing is excluded. At $q\ge D-8$ exactly one seed remains per class.

Let $S_q(x)$ count these representatives by initial width. In the first half of the strip the total width is

```math
 D=1+6s+h_s+2\sum_{i=1}^{s-1}h_i+2\sum_{i=0}^{s-1}g_i .
```

Thus a positive internal height contributes the series $H$, a positive central height contributes $J$, and a freely chosen gap with its base cost contributes $V$, where

```math
 H=x^2+\frac{x^{2q+4}}{1-x^2},\qquad
 J=x+\frac{x^{q+2}}{1-x},\qquad
 V=\frac{x^6}{1-x^2}.
```

Let $F_0,F_1$ count nonempty continuations after a zero or a positive height. Two consecutive zero heights force an extra unit of gap, hence the factor $x^2$. Either finish at the next height or continue. This yields

```math
\begin{aligned}
 F_0&=V\big(x^2(1+F_0)+J+H F_1\big),\\
 F_1&=V\big(1+F_0+J+H F_1\big),\\
 S_q(x)&=x F_1
 =\frac{x V(1+(1+x^6)J)}{(1+x^6)(1-VH)-V}.
\end{aligned}
```

In particular the generating function for **all seeds** is

```math
 S_0(x)=\frac{x^7(1+x)(1+x^7)}{1-2x^2+x^4-2x^8+x^{10}-x^{14}}.
```

## 3. Verification and scope

[CutCount.lean](../formal/CutCount.lean) gives a bijection with labels, the recurrence and the exact class counts at 200 and 1,000 digits. [CutImages.lean](../formal/CutImages.lean) proves the unique representative theorem and sharp deadline. The generating functions follow by the counting argument above. See the [two-kernel report](../results/power_cuts_lean.json).

[C++](../scripts/power_cuts.cpp) enumerates all 9,029,948 even-length chunk vectors through width 45 in each of bases 2, 4, 8 and 16. Of these, 121,960 meet the stated conditions. Direct addition and deduplication at every step agree with [independent coefficients](../scripts/power_cuts.py). A further 30,672 vectors match the one-round cut rule but fail the pair-width test. A single matching round does not certify membership. No converse outside the family is claimed.

```sh
xmake -b power_cuts
python3 scripts/power_cuts.py --native build/native/power_cuts --lean
python3 -m unittest tests.test_power_cuts
```
