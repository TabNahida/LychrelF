# Six rows for all ternary alternating matches

**English** · [简体中文](ternary-strips.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Suppose a ternary reverse addition has matched output strips of least periods 2 and odd $v\ge3$. At [maximum length](strip-two.md), the **two low digits and just the first high digit determine both entire strips**. There are six ordered patterns if $v\equiv1\pmod 8$ and two otherwise. This completes the [count in every base from three up](strip-alternating.md).

## 1. The complete list

Use the row with $v=8k+\lvert S\rvert$ for $k\ge0$. Read the low side from the outside in, repeating $X$. Read the high side in the same inward direction, repeating $B^k S$. Powers mean concatenation. Also take the simultaneous complement in 2 of every listed pattern. The final column gives the low incoming and high outgoing carries $(c_0,d_0)$ before complementation.

| $v$ | $X$ | $B$ | $S$ | $(c_0,d_0)$ |
| --- | --- | --- | --- | --- |
| $8k+3$ | `12` | `02202211` | `022` | $(1,0)$ |
| $8k+5$ | `12` | `02211022` | `02211` | $(1,1)$ |
| $8k+7$ | `01` | `01120020` | `0112002` | $(0,0)$ |
| $8k+9$ | `01` | `00112002` | `001120020` | $(0,1)$ |
| $8k+9$ | `12` | `22110220` | `221102201` | $(0,1)$ |
| $8k+9$ | `12` | `11022022` | `110220221` | $(1,1)$ |

For $v=9$, the three ascending pairs have labels `010`, `122` and `121`. The complements add `212`, `100` and `101`. Each matches $2v+1=19$ positions per side. For $v=11$, the first row gives `12` opposite `02202211022`, reaching $2v+3=25$ positions. See [six complete integer additions](../results/ternary_strips.json).

## 2. Why the list repeats

Let $r=1$ for $v\equiv1\pmod8$ and $r=3$ otherwise. The maximum length is $2v+r$. At each high digit, check the same letter in two full copies of the high word and the first $r$ positions of a third copy. The second copy sees the low digits in the opposite phase. At the end, its starting state must equal the end of the first copy. The third copy must start at the end of the second.

With the third copy inactive, the remaining state space has $4^2=16$ elements. For each choice of distinct low digits and each start and finish, [the number of walks of length 12 equals that of length 4](../formal/AltWalks.lean). Removing eight letters preserves phase. Induction gives the same walk counts at lengths $n+8$ and $n$ whenever $n\ge r+4$. Keep the first digit as well by peeling off one letter before applying the count.

[Checking odd lengths from 3 through 15](../formal/AltCodes.lean) now determines every label list. Each label occurs only once. A second check shows that each block $B$ returns both full copies to their starting states, with the short third copy satisfied. Thus [the literal words above](../formal/AltExplicit.lean) exhaust the list at every length. The [least-period argument](../formal/FareyJoin.lean) rules out a shorter high period. The conclusions apply to one addition. They do not assert indefinite avoidance of palindromes.

## 3. Verification

The [Python check](../scripts/ternary_strips.py) uses the original carry bits, enumerates all paths through odd period 41 and checks 84 integer additions through period 1,001. The [combined Lean statement](../formal/AltTernary.lean) and [replay report](../results/ternary_strips_lean.json) include the other bases.

```sh
xmake -b strip_limits
python3 scripts/ternary_strips.py --search --lean
```
