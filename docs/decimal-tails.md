# Longer palindrome-free intervals from eight-step decimal ends

**English** · [简体中文](decimal-tails.zh-CN.md) · [Topic index](topics.md)

At 400 digits, more than $1.36\times10^{171}$ inputs avoid palindromes through step **914**, including the initial term. Over $4.23\times10^{170}$ of them have a guarantee through step **1,022**. A different test covers every 400-digit input whose original 200 opposite sums repeat after eight steps. It gives **920**.

For selected words a [228-step transfer for 32 pairs](decimal-wave.md) protects another family of 400-digit starts through step **1,378**.

## Three conditions on the ends

Read $d$ disjoint pairs from the two ends of the input. The middle can be empty. The [eight-step exterior graph](decimal-streams.md) follows one pair at a time, reading inwards. Each edge specifies a sum for each phase of the eight-step pattern. Allow any starting phase. Use the alternating growth schedule, beginning either with a gain or without one.

| Condition | First applicable $d$ | Last guaranteed step at $d=200$ |
|---|---:|---:|
| The initial sums follow a path with arbitrarily long continuations | 50 | 914 |
| The sums actually repeat after eight steps | 77 | 920 |
| The initial sums admit arbitrarily long continuations towards the 1,056-vertex component | 180 | 1,022 |

In rows one and three only the initial sums matter. The actual integer need never repeat its ends. The counts at $d=200$ come from grouping all paths with the same sum prefix into a single set of possible endpoints. The third row leaves 68,317 sum words in one phase and 68,518 in the other. Split sum $q$ in $\min(q+1,19-q)$ ways, excluding a leading zero at the first pair. Adding a middle of length $r$ multiplies both input counts by $10^r$.

For the first two rows write $j=d\bmod 5$ and index from zero. Define

```math
\begin{aligned}
E(d)&=22\lfloor d/5\rfloor+(34,40,42,48,54)_j,\\
F(d)&=22\lfloor d/5\rfloor+(32,40,42,42,50)_j.
\end{aligned}
```

The bounds are $E(d)$ and $8+F(d)$. A true return gives a finite path. The other growth schedules cannot cover more than 12 pairs. Apply the finite-path bound twice, first at the start and then to the identical sums eight steps later. For the third row use $312\lfloor d/61\rfloor+u_{d\bmod 61}$, with the 61 offsets in the last entry of the [computed table](../results/decimal_tails.json). In particular $u_{17}=86$.

## Keep four pairs after the last certain sum

The earlier argument stops reading a pair as soon as the deeper carry can affect it. Here the uncertain sums still constrain later carries. Keep a set of all possible lists of up to four sums after the certain prefix. Initially there is one empty list. For every list try both high carries from further inside. This covers every possible middle, including the point where the two streams meet.

At each step the low digits are fixed up to the cut. Compute the high carry out of every list. If it is the same for all choices, the certain sums give the predicted digits. The predicted continuation is among the choices by the column equations on the path. If both carries remain possible, trace the uncertainty outwards through consecutive nines. A smaller sum resets the carry to zero and a larger sum resets it to one.

Suppose the first such reset, counting outwards, has index $a$ measured from the outside starting at zero. If there are $m$ certain pairs and the step gains $e$ digits, the new certain length is $\min(m,a+e)$. The reset fixes its outgoing carry, while its own high digit can vary. A gain shifts that digit one position inwards. Recompute the uncertain lists in full before truncating them. It is essential to keep each list together with its carry until a run of nines ends.

At every positive step with a surviving pair, the two outside digits are either $(1,7)$ or $(9,8)$. An odd opposite sum among the first twelve pairs also rules out an initial palindrome. All guarantees include step zero.

## A finite check for unbounded depths

Read a path backwards, starting from the last known pair. At a fixed cut, advance time until that pair has to be discarded. Move over one edge towards the outside. A run of nines may require several edges for the same time step. Tag each edge with the number of steps completed. The sum of the tags minus one protects all steps before the outside pair is lost.

| Graph | States | Transitions | First depth with a repeated set of minimizing states | Period |
|---|---:|---:|---:|---:|
| Extendible | 116,212 | 123,992 | 65 | 5 |
| Finite | 1,027,432 | 1,098,984 | 102 | 5 |
| Large component | 63,732 | 67,256 | 230 | 61 |

For period $p$ and increment $g$, attach a lower bound $L(v,r)$ to the cost at state $v$ after $d$ edges, less $g\lfloor d/p\rfloor$, with $r=d\bmod p$. Start with exact minimum costs at the stated threshold. The verifier checks the initial values, the terminal bounds and the following inequality on every edge of weight $w$ from a finite entry.

```math
L(v,r)+w\ \ge\ L(v',(r+1)\bmod p)+g\lfloor(r+1)/p\rfloor .
```

Following only edges with equality gives the repeated sets in the table. Thus these formulas are exact minima for this four-pair test. They give no claim of a palindrome on the following step. The [C++ verifier](../scripts/decimal_tails.cpp) also returns one minimizing path at depth 200 for each row. [Python](../scripts/decimal_tails.py) processes complete decimal integers at each time step to check all three paths independently.

```sh
xmake -b decimal_tails
python3 -B -I scripts/decimal_tails.py
python3 -m unittest tests.test_decimal_tails
```
