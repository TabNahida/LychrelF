# Why four pairs improve growth in bases just below a power of two

**English** · [简体中文](four-pairs.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Let $L\ge6$, $b=2^L-3$ and let $\ell_t$ count the digits in base $b$ after $t$ ordinary reverse-and-add steps. Continue through any palindromes. For every positive integer,

```math
\boxed{\displaystyle\liminf_{t\to\infty}\frac{\ell_t}{t}\ge\frac{6}{6L-1}>\frac1L.}
```

This excludes any indefinitely repeatable growth pattern adding exactly one digit per $L$ steps on average. It strengthens the [two-pair estimate](dyadic-rates.md) on one of its exceptional families. In fact, in the [free-carry model](growth-means.md), **four pairs are necessary and sufficient** for a strict improvement over $1/L$. We do not know whether the new bound is optimal for integer trajectories.

| Base | Best lower bound from three pairs | Proved using four pairs |
|---:|---:|---:|
| 61 | $1/6$ | $6/35$ |
| 125 | $1/7$ | $6/41$ |
| 253 | $1/8$ | $6/47$ |
| 509 | $1/9$ | $6/53$ |

## 1. A bound at every time

For a starting integer $n$ with at least eight digits,

```math
6t\le(6L-1)(\ell_t-\ell_0)+6L+5.
```

For all positive inputs, including numbers with fewer than eight digits,

```math
6t\le(6L-1)\ell_t+6L+5+6\max(0,b^7-n).
```

The last term bounds the time needed to reach eight digits by strict increase. If a construction repeats with $p$ steps and $g$ new digits per repetition, then $6p\le(6L-1)g$. This condition on growth is independent of the number of expanding regions. It does not decide whether a particular orbit meets a palindrome.

## 2. The local obstruction

Write $(s,q,u,v)$ for the four sums of opposite digits, from the outside in. Let $c(s)$ be 1 for $s\ge2$ and 0 otherwise. A gap consists of $t$ steps without growth followed by one increase. If $s'$ is the new outer sum, the first pair alone gives

```math
t+1+c(s)\le L+c(s').
```

Call a gap **tight** if equality holds. At most **five consecutive gaps** can be tight. Six successive gaps therefore gain at least one step in the sum of these inequalities. The $c$ terms cancel between gaps. For the last unfinished gap of $t$ steps, $t+c(s)\le L$. Grouping the increases in sixes, with at most five left over, gives the finite bound above.

The [proof of the five-gap threshold](five-gaps.md) also constructs five tight gaps in the graph. The first gap returns the outer three sums to their starting values. A three-pair graph can keep taking this cycle because it can choose the incoming carry freely. The fourth pair must actually supply those carries, which prevents indefinite repetition.

## 3. Reproduction

[Lean](../formal/FourDigits.lean) connects the column argument to ordinary positive integers. The [sharpness proof](../formal/FourPeak.lean) concerns paths in the local graph. The [dual replay](../results/four_pairs_lean.json) checks both results. Independently, Python adds the outer blocks directly. The optional C++ search computes the [three-pair extrema](../results/four_pairs.json) for bases 61 and 125 and Python checks all edges, potentials and cycles.

```sh
python3 scripts/four_pairs.py
xmake -b growth_means
python3 scripts/four_pairs.py --search --lean
```
