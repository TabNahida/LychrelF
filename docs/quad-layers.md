# The first three quaternary layers take at most 9, 11 and 14 rounds

**English** · [简体中文](quad-layers.zh-CN.md) · [Topic index](topics.md)

In base four, suppose the width changes of a positive integer of at least four digits repeat `001` forever. A round consists of three additions, starting in this phase. A **layer** is a pair of literal digits `3…0` inside the frame `10…00`. Having at least $k$ layers at round $t$ means that for some word $C$ we have the following expansion. The powers inside the word indicate repetition.

```math
T_4^{3t}(x)=\big(10\,3^k\,C\,0^k\,00\big)_4.
```

Once a layer appears it stays. The table gives the **latest possible first appearance** of each layer, with the shortest starts attaining it. The three rows maximize the delays separately. In particular, once the first layer has taken nine rounds, the second has at most two more rounds to appear.

| Layer | Latest round | Additions | Minimum digits | Classes | Starts at minimum | All merge by addition |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 9 | 27 | 32 | 2 | 575,424 | 2 |
| 2 | 11 | 33 | 38 | 38 | 41,713,056 | 7 |
| 3 | 14 | 42 | 48 | 10 | 405,876,096 | 4 |

The [first-layer proof](quad-delay.md) explains the schedule and the first row. The least starts for rows two and three are below in base four, one per line. Their first three arrival times are $(8,11,11)$ and $(8,10,14)$. Every start in the table is a strict Lychrel number and satisfies the positive-step definition as well.

```text
10301012002000020023123313230233233300
103010120020000300000300103200103301131233233300
```

The [seven-layer extension](quad-sweeps.md) also proves sharp deadlines of 16, 18, 20 and 22 rounds and improves the estimate at larger depths.

## 1. Bounds that work at every depth

Let $M(k)$ be the maximum, over all starts in this phase, of the first round with at least $k$ layers. For $k=3a+r$ with $0\le r<3$, put $(e_0,e_1,e_2)=(0,9,11)$. Then

```math
2k+8\ \le\ M(k)\ \le\ 14a+e_r\qquad(k\ge 3).
```

For example, after 140 rounds at least 30 layers have settled. One might try to apply the nine-round estimate to each layer separately. The stronger estimate uses information that persists when the outside is removed.

Write $G$ for the partial map on the middle of `10…00` induced by one round. Let $H_k$ say that the first $k$ opposite sums of the middle are all three, using disjoint pairs. It need not imply $k$ literal layers immediately. The [peeling lemmas](../formal/QuadPeel.lean) give three facts.

1. Each $H_k$ persists. Stripping its $k$ pairs from every subsequent middle leaves another infinite run of $G$.
2. If $H_{k-1}$ holds one round earlier and $H_k$ holds now, the $k$ layers are literal now.
3. If every infinite run has $H_j$ by round $u$ and $H_k$ by round $v$, every run has $H_{j+k}$ by round $u+v$.

Prove $H_2$ by round 11 and $H_3$ by round 14 as below. Apply the third fact to triples of layers and the remainder. The resulting deadlines increase strictly, so the second fact gives [literal layers](../formal/QuadArrival.lean).

## 2. Excluding late arrivals

Let $R(0),R(1),R(2),R(3)$ be $0,9,11,14$. Work in increasing order. Suppose $H_n$ fails at round $R(n)$. For $1\le j\le n$, no round $i$ satisfying the following inequality can have $H_j$. Otherwise strip $j$ pairs at $i$ and use the earlier bound for $n-j$.

```math
i+R(n-j)\le R(n).
```

For $n=3$ this forbids $H_1$ through round 3, $H_2$ through round 5 and $H_3$ through round 14. A run also cannot show the four sums `6435` after stripping any initial threes. These constraints give a language $A_i$ of allowed prefixes at each round.

The [generator](../scripts/quad_layers.py) propagates possible prefixes forward and constructs small separating trees backward. A tree reads opposite sums and distinguishes empty and single-digit endings. At a depth cutoff the continuation is unrestricted. For $s$ rounds the trees $C_i$ certify

```math
C_s=\text{all},\qquad A_i\cap G^{-1}(C_{i+1})\subseteq C_i,\qquad C_0=\varnothing .
```

Any real run would belong to $C_0$. This is impossible. The [second-layer proof](../formal/QuadSecond.lean) uses 14 transitions and 335 trees including the two constants. The [third-layer proof](../formal/QuadThird.lean) uses 19 and 415. Lean checks every inclusion from the column equations, including the extra rounds after the deadline.

## 3. One orbit witnesses infinitely many lower bounds

The second displayed word has decimal value **23605523388080941025623210992**. It passes the [six-addition test](slow-returns.md) from round 13. Thus for every $t\ge13$ its middle $C_t$ satisfies

```math
C_{t+2}=3\,C_t\,0 .
```

It has two layers at round 13 and three at round 14. The [exact arrival theorem](../formal/QuadFloor.lean) proves by induction that this one integer has at least $k$ layers at round $t$ exactly when $t\ge 2k+8$, for every $k\ge3$. This proves the lower bound without assuming any eventual behavior for other orbits.

## 4. How the shortest starts were counted

The [finite census](../scripts/quad_layers.cpp) treats every width from four to 38 or 48 separately. A signature records the sums and the central digit if present. The scan intersects forward and backward constraints through round 23. It keeps both sides of each possible transition and allows arbitrary tails below its depth cutoff. Every infinite run of maximal delay therefore survives the filter.

At round one a signature determines the entire integer from round two on. Check each survivor by arithmetic, invert one round to recover every initial signature, and multiply the factors $\min(s+1,7-s)$ over its pair sums $s$. The two native settings check 48,473,534 and 119,282,082 round-one signatures across both problems. A separate Python calculation groups widths together and checks 132,464 and 16,968,646 candidates respectively. All three computations agree on the [48 initial classes](../results/quad_layers.txt) and [their counts](../results/quad_layers.json).

The [kernel replay](../results/quad_layers_lean.json) covers the universal bounds and witnesses. The shortest widths, multiplicities and merger times additionally rely on the finite census.

```sh
xmake -b quad_layers
python3 scripts/quad_layers.py --search --independent --lean
python3 -m unittest tests.test_quad_layers
```
