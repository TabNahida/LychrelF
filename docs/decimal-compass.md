# Reading nine decimal growth patterns from three sums

**English** · [简体中文](decimal-compass.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Keep adding a positive integer to the decimal reversal of its digits, including after a palindrome. Record a 1 when the width increases and a 0 otherwise. A single term with **18 earlier and 62 later additions** identifies both the block and its phase if the record follows one of the nine blocks below. **Three opposite digit sums suffice. Even the first and last two digits can be ambiguous.**

## 1. What can be recovered

Let $x_t$ be the term after $t$ additions. Read the growth bit at the transition from $x_t$ to $x_{t+1}$. Read each block cyclically from any position. The first label in its range corresponds to the first bit printed. The last column is the maximum number of opposite pairs used **in the proof**.

| Growth block | Labels | Pairs in proof |
|---|---:|---:|
| `01` | 0–1 | 3 |
| `0001` | 2–5 | 3 |
| `0000111` | 6–12 | 3 |
| `000100011` | 13–21 | 4 |
| `001010101` | 22–30 | 4 |
| `00001110001` | 31–41 | 5 |
| `00010010111` | 42–52 | 3 |
| `000100100011` | 53–64 | 3 |
| `00100101010101` | 65–78 | 3 |

At each index $j$ from zero inwards, add the two digits counted from opposite ends to get $q_j$. Count a shared digit twice. Beyond the width use zero. Look up $(q_0,q_1,q_2)$ in the [360-entry table](../results/decimal_compass.json). Each entry lists the label followed by the three sums. The labels on this page are local to this table.

* **Open interval.** For $n$ additions following any one row, the answer is correct at every $18\le t\le n-62$. One label determines the growth bits throughout the interval, including its two ends, by reading the row forwards and backwards.
* **Return.** Suppose $n>0$ takes the row back to its initial phase and $q_j(x_0)=q_j(x_n)$ for $0\le j<5$. Then the same lookup works at **every** $0\le t\le n$, including for short returns.

[Lean proves both assertions](../formal/CompassPath.lean) for the nine rows. The separate [period census](decimal-periods.md) shows that an interval of at least 492 additions with least growth period at most 15 has to follow one of them. That last implication uses larger computations outside Lean. We do not claim the margins are optimal, that every table entry occurs, or that any integer follows one row forever.

## 2. Why two sums fail

The two following runs have 80 additions each. At the only term with both required margins, the leading digits are `10` and the trailing digits are `50` in both cases. The third sum distinguishes the rows.

| Input | Repeated bits from the start | $x_{18}$ | Three sums | Label |
|---|---|---|---|---:|
| `56919999352210400` | `0100` | `1046674074222471366650` | $(1,5,10)$ | 2 |
| `129099971130700` | `00001110001` | `1050779806757597978050` | $(1,5,5)$ | 38 |

[Lean checks the integers and all 160 growth bits](../formal/CompassExamples.lean). The ambiguity also persists arbitrarily far from either boundary if the starts may vary. In the [12-step and 11-step constructions](../formal/ReturnFrames.lean), use the initial rows `p12_0` and `p11_0`. Their growth blocks are `000100010001` and `00010000111`. Both recover `10` and `50` at their round boundaries. Choose sufficiently many rounds and compare at any interior multiple of 132. This extension uses the [construction argument](end-recurrence.md).

## 3. A score that can pause only at 18

For a phase $i$ and a positive input $x$ the certificate assigns a score $F(i,x)$ between 0 and 80. Let $T$ be reverse-and-add and $i'$ the next phase in the same row. If the width change is as prescribed, [the local proof](../formal/CompassRank.lean) gives

```math
F(i,x)<F(i',T(x))\quad\text{or}\quad F(i,x)=F(i',T(x))=18 .
```

A score of 18 guarantees that the triple decodes to $i$. After 18 additions the score cannot be below 18. With 62 additions still to come it cannot exceed 18, since it would have to reach at least 81. On a return, five equal sums give equal scores at the endpoints. A nondecreasing score must then stay at 18 throughout.

To construct the scores, extend each prefix by a sum from 0 to 18. [The carry rules](../formal/DawnGate.lean) give edges between the extended prefixes. Temporarily prune vertices lacking an incoming or outgoing edge until stable. Extend the survivors deeper, stopping at the depths in the table. **The deleted cases are retained in the proof** as constant scores. A surviving child represents an interval of scores. For every edge touching a deleted case, require the maximum at the source to be strictly below the minimum at the destination. Also require child intervals to lie in the parent intervals. The [generator](../scripts/decimal_compass.py) solves these inequalities on a directed acyclic graph.

The [Lean checker](../formal/CompassCheck.lean) verifies all 815 records, including the mapping of every terminal score of 18 to its phase. No assumption on the pruning order or the solver enters the proof. Python also checks the inequalities using ordinary decimal carries. The [earlier three-pattern test](decimal-phase.md) uses only three pairs at the endpoints of returns and gives additional information for alternating growth.

[Rank data](../formal/CompassTable.lean) · [Kernel replays](../results/decimal_compass_lean.json) · [Tests](../tests/test_decimal_compass.py)

```sh
python3 -B -m unittest tests.test_decimal_compass
python3 -I -B scripts/decimal_compass.py
python3 -I -B scripts/decimal_compass.py --lean
```
