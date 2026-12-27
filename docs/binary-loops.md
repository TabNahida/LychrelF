# How many binary patterns repeat at every depth?

**English** · [简体中文](binary-loops.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Look at the binary sum of a positive integer and its digit reversal. Read the two sides inward, aligning positions by the input and skipping any new leading carry. Require the low side to alternate. Which repeated high words work for arbitrarily many pairs?

For least periods **2 and 9**, the answer is **108**. For example, pair `01` with `000101011`. Both repeat to any requested depth. The starting integer may change with the depth. This concerns the digits of a single addition. To prove a Lychrel example, the output must also fit the later phases and the center of an orbit.

## What is counted

Fix the low phase `01`. Let $F(v)$ count high words written out to length $v$ that can repeat to every depth. A word of least period $d$ contributes once at each multiple of $d$. Write $P(v)$ for the count of least period exactly $v$. Complementing both sides gives the other low phase. Thus the ordered count $N(v)$ includes both starting bits, with no multiplicity for carries, locations or inputs.

```math
P(v)=F(v)-\sum_{d\mid v,\ d<v}P(d),\qquad N(v)=2P(v).
```

| $v$ | $F(v)$ | $P(v)$ | $N(v)$ |
| ---: | ---: | ---: | ---: |
| 2 | 2 | 2 | 4 |
| 3 | 6 | 6 | 12 |
| 4 | 6 | 4 | 8 |
| 5 | 0 | 0 | 0 |
| 6 | 14 | 6 | 12 |
| 8 | 38 | 32 | 64 |
| 9 | 60 | 54 | 108 |
| 12 | 294 | 276 | 552 |
| 15 | 456 | 450 | 900 |
| 21 | 3,408 | 3,402 | 6,804 |
| 24 | 102,830 | 102,504 | 205,008 |
| 100 | 792,070,838,217,791,378,126 | 792,070,838,189,648,887,200 | 1,584,141,676,379,297,774,400 |

## Two formulas cover every length

For **odd** $v$, the count vanishes unless 3 divides $v$. This recovers the alternating case of the [coprime exception](binary-strips.md). When $v=3m$ is odd, use

```math
D_0=D_1=2,\qquad D_{m+2}=2D_{m+1}+2D_m,\qquad F(3m)=3D_m.
```

For **even** $v=2n$ with $n$ positive, use

```math
\begin{aligned}
A_0&=2,\quad A_1=3,\quad A_{n+2}=3A_{n+1}-A_n,\\
B_0&=3,\quad B_1=B_2=2,\quad B_{n+3}=2B_{n+2}-B_{n+1}+B_n,\\
F(2n)&=A_n+1-B_n.
\end{aligned}
```

## Why the parity matters

Let the current carries be $c,d$ on the low and high sides and encode them by $p=2c+d$. If the next carries are $a,e$ and the input pair sums to $q$, the two output digits $x,y$ must satisfy

```math
q+c=x+2a,\qquad q+e=y+2d,\qquad 0\le q\le2.
```

Each input state and output pair therefore has at most one successor. Denote this partial transition by $g(x,y,p)$. The [placement theorem](binary-patterns.md) turns any finite walk into digits of an ordinary sum without changing either phase.

**Odd length.** Reading one high word exchanges the low phases. Follow the two phases together. On the high digit $y$, the pair $(p,r)$ goes to $(g(1,y,r),g(0,y,p))$ when both moves exist. This gives a 16-vertex graph with adjacency matrix $G$.

The [four-block argument](binary-marks.md) forces the carries back after two laps whenever every depth is possible. A closed walk of odd length also determines its initial state uniquely. To check the latter, color every ordered pair of distinct vertices by one bit. Whenever both vertices can follow the same digit, they stay distinct and the color flips. Two different closed walks with the same odd word would have to change color and return to the initial color. [BitPhased.lean](../formal/BitPhased.lean) gives and checks this coloring.

Consequently $F(v)$ is the trace of $G^v$ for odd $v$. The identity below and the first ten traces give the stated formula.

```math
G^{11}=2G^8+2G^5.
```

**Even length.** A word can now have three valid starting states. For example, both `01` and `10` do. Instead, track the partial map of **all four** initial states. Each high word yields one map. Reading pairs of digits gives 38 reachable maps, including the identity. For any of these maps $f$, if $f^3(p)$ is defined then $f^3(p)=p$. Hence three laps decide repeatability.

Let $M$ count the two-digit transitions and let $z$ mark the maps admitting a third lap. With $Q$ below, the checked identity $M Q(M)z=0$ propagates to every positive power. The first six values $2,6,14,38,107,294$ then establish the even formula. [BitRows.lean](../formal/BitRows.lean) checks the short columns directly against the transitions.

```math
Q(t)=(t^2-3t+1)(t^3-2t^2+t-1)(t-1).
```

## Reproduce or select one example

[BitOrders.lean](../formal/BitOrders.lean) proves the least-period count including both phases. [Independent checks](../results/binary_loops.json) include a C++ scan of all 33,554,430 high words of lengths 1 through 24, a Python check of all 300 initial counts and 271 actual integer sums.

```sh
xmake -b binary_loops
python3 scripts/binary_loops.py --search --lean
```

The index is zero-based in lexicographic order, low side first. This constructs the first period-nine pattern to 200 pairs in a 408-bit input.

```python
from scripts.binary_loops import Index
from scripts.binary_patterns import integer

ix = Index(9)
x, y, p = ix.select(0)
assert ix.rank(x, y) == 0
word, output = integer(x, y, p, 200)
assert len(word) == 408
```
