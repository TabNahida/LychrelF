# Nine rounds for the first stable quaternary layer

**English** · [简体中文](quad-delay.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** In base four, start at width $D\ge 4$. Suppose the width changes repeat `001` forever, so a round consists of two additions with no increase and one with an increase. After $j$ rounds, put $k=\lfloor j/9\rfloor$. Some word $C$ gives the following literal digits.

```math
T_4^{3j}(x)=\big(10\,3^k\,C\,0^k\,00\big)_4.
```

The exponents in this word denote repetitions. **Nine is the best possible wait for the first layer.** Among starts in this phase, reaching the first layer as late as round nine takes at least **32 digits**. Exactly **575,424** starts of that width do it. These are strict Lychrel numbers, so they qualify also under the positive-step convention.

By the [growth dichotomy](binary-rate.md), every positive orbit with $3D(t)-t$ bounded above eventually has such a phase. Here $D(t)$ denotes the width after $t$ additions. The conclusion controls digits at growing depth. It leaves open whether every orbit in this phase eventually passes the [six-step affine test](slow-returns.md).

The [next two layers](quad-layers.md) appear by rounds **11 and 14**. Grouping layers in threes guarantees three more every 14 rounds.

## 1. The middle after three additions

At a round boundary the [phase theorem](../formal/SlowRegime.lean) forces `10 C 00`. Retain the width $m$ of $C$, including leading zeros. With $B=4^m$ and fixed-width reversal $R_m$, a row $(a,f)$ takes $w$ to the following value if it lies in $[0,B)$.

```math
w+R_m(w)+f-aB.
```

Apply $(1,0),(1,0),(0,1)$ in order and prefix the final middle with `3`. Call this map $G$. If the three successive row values are $u,v,w$, the integer goes through `11 u 01`, `22 v 12` and `10 3w 00`. The [arithmetic proof](../formal/QuadLink.lean) uses ordinary unpadded reversal on the full integer. The auxiliary [quaternary Q](quaternary-period-collapse.md) has a different rule.

Read the sums of opposite **disjoint** pairs in the middle, outside first. If the first sum is three then it remains three, the next middle starts with `3` and ends with `0`, and the remaining word follows $G$ again. Thus after a layer arrives, the same argument can be repeated inside it.

## 2. A misleading local cycle

The four sums `6435` can appear to recur. The [finite checks](../formal/QuadTable.lean) prove two implications for any infinite run of $G$. A run starting with `6435` must show it again at the next round. A run that avoids `6435` cannot also avoid first sum three at all times $0,\ldots,9$. The checks use the next few rounds too, so the infinite-run hypothesis matters.

Here is how a check works. For one pair of sum $s$, choose the high incoming carry $i$ and require $s+i=4a+H$. At the other end write $s+f=4F+L$. The next row sees $H+L$. Pass $(i,F)$ inward. The final row buffers $H$ for the next pair and uses the previous buffered digit together with $L$ to form the output sum. The [tree checker](../formal/QuadTree.lean) tries all carries. At depth zero it allows an unknown continuation. At an empty or one-digit center it tests the exact terminal rule. The search supplies only finite trees. Lean proves from the column equations that no actual transition was lost.

If `6435` persists, deleting these four pairs at every time leaves an infinite run of $J$, whose rows are $(0,1),(1,0),(1,0)$ and whose prefix is `0`. This is impossible. Choose the shortest middle admitting such a run. Its first sum must be one, two or three. Three strips immediately, and one leads to a three that strips after one step. Both would give a shorter middle. Hence the shortest starts with two. Its next sum must be one since zero dies and three again shortens it.

Now `2 → 1 → 3` adds two digits. Stripping the three restores the original minimum length, so the inside must start with two. Yet the gate inside `1 → 3` has rows $(0,0),(1,0),(1,0)$ and prefix `0`. It can never emit two. This [shortest-word contradiction](../formal/QuadInside.lean) eliminates the putative cycle. The [nine-round proof](../formal/QuadTrap.lean) now applies recursively.

## 3. Sharpness and the shortest starts

For delay nine the [necessary prefix](../formal/QuadFilter.lean) of opposite sums is `634245` or `634246`. Thus $m\ge 12$. Fix the remaining sums and, at odd width, the central digit. One ordinary addition coalesces the whole class. The least representative puts $\max(0,s-3)$ on the left of each pair of sum $s$. That pair has $\min(s+1,7-s)$ choices.

The [C++ scan](../scripts/quad_delay.cpp) covers all **21,137,602** remaining classes through $m=28$, representing **1,855,425,871,764** integers. Require 22 defined rounds of $G$ with no layer at round eight. By persistence, this is necessary for an infinite run of delay nine. Exactly the following classes survive. [Python](../scripts/quad_delay.py) independently checks ordinary reverse-and-add on the same representatives.

| Opposite sums of the middle | Least integer in base four | Decimal value | Starts |
|---|---|---:|---:|
| `63424522136432` | `10301012000031002333312233233300` | 5496081291824266224 | 559,872 |
| `63424522156016` | `10301012000230033103312233233300` | 5496083435348491248 | 15,552 |

Both classes reach the decimal integer **11864891970935974230** at addition two. They first acquire a layer at addition 27, when six layers appear together. At addition 60 the resulting $D$-digit number $y$ first satisfies the following test at a round boundary.

```math
T_4^6(y)=4y+60\cdot 4^{D-2}.
```

This certifies infinite continuation. The [formal example](../formal/QuadSharp.lean) proves the schedule, delay and strict avoidance for the least start. The [minimum width and exact count](../results/quad_delay.json) additionally depend on finite enumeration outside the kernels.

Checking width alone for 22 rounds would also admit **5496089208029838320**. Its 66th iterate ends in `30`. After 69 additions it has 56 digits, one too many.

## 4. Reproduce

```sh
xmake -b quad_delay
python3 scripts/quad_delay.py --search --verify all --lean
python3 -m unittest tests.test_quad_delay
```

The [replay record](../results/quad_delay_lean.json) covers the Lean assertions. For a shorter independent pass, `--verify refined` uses up to nine sums before the direct arithmetic check. Running with no arguments regenerates the 406 trees in memory, compares them with the Lean source and checks the recorded classes and their orbits.
