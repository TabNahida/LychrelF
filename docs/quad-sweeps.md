# Sharp quaternary arrival times through seven layers

**English** · [简体中文](quad-sweeps.zh-CN.md) · [Topic index](topics.md)

Take a base-four integer of at least four digits. Suppose the changes in its digit count follow `001` forever, starting with the two additions that preserve the width. Each round has three additions. In this phase the number has the frame `10…00` at the start of every round and is [strictly Lychrel](slow-graph.md).

Let $M(k)$ be the latest first round in which at least $k$ pairs of `3…0` are visible inside that frame. For some possibly empty word $C$ the digits must read

```math
T_4^{3t}(x)=\big(10\,3^k\,C\,0^k\,00\big)_4 .
```

The powers in a word count repetitions. The same 48-digit start attains all five entries from layer three through layer seven.

| Layer $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Latest round $M(k)$ | 9 | 11 | 14 | 16 | 18 | 20 | 22 |
| Additions | 27 | 33 | 42 | 48 | 54 | 60 | 66 |

```text
103010120020000300000300103200103301131233233300
```

The [first three layers](quad-layers.md) give the shortest examples for rows one through three and prove that for the displayed start, layer $k$ first appears at $2k+8$ for **every** $k\ge3$. The new part is that no other start can take longer through layer seven.

## 1. An estimate at arbitrary depth

Once the first seven pairs have opposite sum three, we can remove them from all subsequent rounds. The remaining middle evolves by the same rule. Thus every 22 rounds secure seven more pairs. Write $k=7a+r$ with $0\le r<7$, and set $(e_0,\ldots,e_6)=(0,9,11,14,16,18,20)$. Then

```math
2k+8 \le M(k) \le 22a+e_r \qquad (k\ge3).
```

The upper bounds increase strictly with $k$. By the round assigned to $k$, the first $k-1$ pairs already had sum three a round earlier. The [peeling lemma](../formal/QuadPeel.lean) therefore gives the literal digits. For instance, 140 rounds guarantee **42 layers**. At depth eight this argument still leaves a gap between 24 and 31 rounds.

## 2. Why a finite check covers every width

Let $G$ be the one-round map on the middle. Let $H_j$ mean that its first $j$ disjoint opposite pairs have sum three. Suppose $H_n$ is still absent at the proposed deadline $R(n)$. At round $i$ we can exclude $H_j$ whenever $1\le j\le n$ and $i+R(n-j)\le R(n)$, with $R(0)=0$. Otherwise remove those $j$ pairs and use the already proved bound for $n-j$.

Use the smallest such $j$ at each round. On an infinite run we can also forbid the [impossible sum prefix](quad-delay.md) `6435` after stripping any $h<j$ initial threes. Call the resulting set $A_i$. After the deadline use no exclusions. The proof checks sets $C_i$ with

```math
C_s=\text{all},\qquad A_i\cap G^{-1}(C_{i+1})\subseteq C_i,\qquad C_0=\varnothing .
```

This would place the original middle in the empty set. The extra seven rounds test whether a late prefix can continue. Each tree branches on the next sum and allows exact endings at an empty middle or a single digit. A cutoff allows every uninspected suffix.

| Layer | Transitions $s$ | Greatest depth | Trees including constants |
|---:|---:|---:|---:|
| [4](../formal/QuadFour.lean) | 23 | 10 | 533 |
| [5](../formal/QuadFive.lean) | 25 | 12 | 807 |
| [6](../formal/QuadSix.lean) | 27 | 15 | 1,375 |
| [7](../formal/QuadSeven.lean) | 29 | 18 | 2,170 |

## 3. Reproduction

The [C++ search](../scripts/quad_sweeps.cpp) alternates forward and backward restrictions, then keeps the branching depths needed to reach a contradiction. The [Python checker](../scripts/quad_sweeps.py) uses only the partitions, recomputes the allowed cells and rebuilds the proof. [Lean](../formal/QuadWindow.lean) checks the inclusions without assuming that the search was exhaustive. The [certificate sizes](../results/quad_sweeps.json) and [kernel report](../results/quad_sweeps_lean.json) are recorded separately.

```sh
xmake -b quad_sweeps
python3 scripts/quad_sweeps.py --search
python3 scripts/quad_sweeps.py --lean
```
