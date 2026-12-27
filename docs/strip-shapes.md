# All pairs attaining the period limit

**English** · [简体中文](strip-shapes.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Fix coprime least periods $3\le u<v$ on the low and high sides after a single reverse addition. Among pairs attaining the [maximum length](strip-limits.md), there is **one pattern up to a common digit shift and simultaneous complementation**. Both carry sequences are forced.

We count ordered pairs of periodic words, including their starting phases. We count neither input integers nor arbitrary digits outside the matched interval. Each pattern is realizable by a positive integer. Reversing the matched interval and swapping sides gives the same count for the opposite order of the periods.

| Case | Maximum pairs | Ordered patterns |
| --- | ---: | ---: |
| $b=3$ or $uv$ even | $uv+u+v-3$ | $2(b-2)$ |
| $b\ge4$ and $uv$ odd | $uv+2(u+v)-3$ | $2(b-3)$ |

For example, in base ten periods 3 and 4 admit 16 patterns at 16 pairs. Periods 3 and 5 admit 14 patterns at 28 pairs. One of the latter is `211` opposite `11122`. Add the same integer from 0 through 6 to every digit. The seven results and their complements in 9 are the full list. [Inspect both lists](../results/strip_shapes.json).

## 1. The one missing equality

Use the [carry notation](strip-parity.md) with $w=uv$. Both words $X,Y$ take the same two consecutive values. In a window comprising positions 0 through $u+v-2$, all but one of the equalities between the two words are forced. For the longer ceiling, first read only the odd positions $1,3,5,\ldots$ of both words.

**Longer ceiling.** A difference between $c_0$ and $c_w$ would force agreement on $u+v-1$ successive even samples. The [periodicity lemma](../formal/RibbonWindow.lean) then makes a word constant. So $d_0$ and $d_w$ differ, and the first $u+v-2$ odd samples agree. The one missing index in the sampled window is $u+v-2$.

**Shorter ceiling.** Both carries change under translation by $w$. For even $w$ this follows by splitting the total by parity. For odd $w$ in base three it is the [boundary argument](strip-edge.md). Thus $X_i=Y_i$ for $0\le i<u+v-3$. With $j=u+v-3$, summing the first $u$ windows of length $v$ gives

```math
\sum_{i=0}^{w-1}(X_i-Y_i)=2(X_j-Y_j)+(X_{j+1}-Y_{j+1}).
```

The left side is even since both bits changed. The last term has magnitude at most one, so it vanishes. Only $j$ is missing. In either case the missing equality must fail, again by periodicity. See [StripPatch](../formal/StripPatch.lean) and [StripPattern](../formal/StripPattern.lean).

## 2. Comparing two solutions

At the missing index the two digits differ by one. Take two solutions. If the signs agree, subtract one solution from the other on each side. If they differ, add the two solutions. The resulting low and high sequences now agree for all $u+v-1$ entries. Both are constant with the same value, by coprimality and periodicity. In the long case odd sampling visits every residue. This proves the [shape assertion](../formal/StripShape.lean).

Even omitting the sum inequalities, the carries are unique. Two different possible starting carry states for the same pair would force equality on a whole parity by $d_i=c_{i+1}$ and $Y_i-X_i=d_{i+1}-c_i$. There are enough samples for the same periodicity contradiction. The [formal proof](../formal/StripTrack.lean) includes the last boundary state.

## 3. Which shifts work?

In a band $\lbrace k,k+1\rbrace$ with $1\le k\le b-3$, the sum bounds hold automatically for either orientation. A pattern touching 0 can be transferred to base three without changing the carries. This rules out that band for the longer ceiling. At the shorter ceiling a base-three construction gives a pattern touching 0, after complementation if needed.

Suppose two opposite orientations both used $\lbrace0,1\rbrace$. Their carry sequences would be complementary by uniqueness. Choose a rise from 0 to 1 on each side. Independent phases give $X_{t+1}=Y_t=0$ and $X_{t+2}=Y_{t+1}=1$ for some $t<w$. The mismatch at $t+1$ forces $c_{t+1}=0$ and $c_{t+3}=1$. Since $Y_t=0$, nonnegativity of the high sum forces $c_{t+2}=0$. But in the other orientation the low digit at $t+2$ is zero with entering carry one and outgoing carry zero. This would give a negative input sum.

Hence only one orientation touches 0. Complementation gives the same conclusion at $b-1$. Counting both orientations on each interior band and adding the two edge patterns only in the short case gives the table. [StripList](../formal/StripList.lean) proves a bijection using an offset and one Boolean flag.

## Independent checks

The [native census](../results/strip_limits.json) found 630 maximizers among 467,075,808 primitive pairs with boundary states reaching the first high period across 121 parameter choices here. Python reconstructed all 630 and their reversed counterparts as 1,260 integer additions. The [kernel replay](../results/strip_shapes_lean.json) checks the general classification.

```sh
xmake -b strip_limits
python3 scripts/strip_shapes.py --search --lean
python3 -m unittest tests.test_strip_shapes
```
