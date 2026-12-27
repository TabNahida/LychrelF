# All decimal inputs that ever reach ten times their value

**English** · [简体中文](decimal-tenfold.zh-CN.md) · [Topic index](topics.md)

Let $T$ add a positive integer to its decimal reversal, without padding. There are only two ways to visit $10x$ starting at $x$. The visit must be at step one or two, and in each case a short rule gives **all** the starting values.

| Step | $H$ | $L$ | Smallest start | First sum |
|---|---|---|---:|---:|
| 1 | `10` | `89` | 1089 | 10890 |
| 2 | `1135045` | `8864954` | 11350458864954 | 57297344270265 |

The one-step row is the classical reverse multiple problem with multiplier 9. [N. J. A. Sloane, *2178 and All That*, section 3](https://arxiv.org/pdf/1307.0453) gives the Fibonacci count via Young graphs. Here the question includes every possible number of additions, in particular the seven-digit blocks in the second row.

Take one or more packets. A packet is $H$, then a run of nines, then $L$. Separate consecutive packets by runs of zeros. **All** the run lengths, interleaving nines with zeros, must read the same in both directions. Each can be zero. Here exponents on digits denote repetition.

```math
H9^{k_1}L\,0^{h_1}H9^{k_2}L\cdots 0^{h_{s-1}}H9^{k_s}L ,
\qquad (k_1,h_1,k_2,\ldots,h_{s-1},k_s)=(k_s,h_{s-1},k_{s-1},\ldots,h_1,k_1).
```

The first sum in the two-step case keeps every run length and replaces the two fixed strings by `5729734` and `4270265`. For instance the length list $(1,0,1)$ means two adjacent identical packets with one inserted nine in each.

## Why no other delay works

The last addition must overflow. Its units digit is zero, so the two outer digits add to ten and the result gains a digit. Every earlier addition preserves width. The [outer-column identity](shift-rigidity.md) for a delay $j$ and units digit $d$ gives

```math
10=2^{j-1}(1+d)+A,\qquad 0\le A<2^{j-1}.
```

Thus $j$ is at most four. For each delay the column test reads one digit at each end, eventually traversing the full width. A state holds the current high digit, the preceding low digit, and the carry across each of the two cuts on each addition. The initial high digit is 1 and the preceding low digit is 0. Before the last addition the external carries are zero. On that addition only the high end has an overflow.

Try each new low digit and each possible list of inward high carries. A pair sum plus its incoming carry, divided by ten with remainder, determines the outgoing carry and the new digit. Check all stored carries. On the last addition the low output has to equal the previous low input, and the high output is the next high input. At termination require the mirror of the initial state.

For steps three and four even the first four transitions are impossible, allowing earlier termination. For the two surviving steps, discard transitions that can neither finish nor continue for four further columns. Reading the surviving labels forces $H$, any number of nines, $L$, then either an end or a possibly empty run of zeros and a new packet. The other stream reads the reverse of $L$ and then the reverse of $H$ with the **same** run lengths. Uniqueness of the parse forces the symmetry. [TenfoldGraph](../formal/TenfoldGraph.lean), [TenfoldSyntax](../formal/TenfoldSyntax.lean) and [TenfoldWords](../formal/TenfoldWords.lean) verify these finite tests and the induction over an arbitrary path.

Conversely, match each packet with the reverse of its mirror partner. They have equal lengths. The one-packet identities follow by writing the run of nines as $10^k-1$. Summing the identities at their decimal offsets handles carries even when the gap is empty. [TenfoldCalc](../formal/TenfoldCalc.lean) proves both directions on ordinary integers.

## Exact counts

Let $a$ be the common length of $H,L$, hence 2 or 7. At width $D$, put $n=\lfloor D/2\rfloor-a$. Choose the list $u$ before the middle run. Each entry costs its value plus $a$. The budget is $n$. Reflection fixes the other side, and the middle run uses twice the remaining budget plus the parity of $D$. Counting by the number of entries gives

```math
B_a(n)=\sum_{i=0}^{\lfloor n/a\rfloor}\binom{n-(a-1)i}{i},
\qquad B_a(n)=B_a(n-1)+B_a(n-a)\quad(n\ge a).
```

Set $B_a(n)=0$ for negative budgets and 1 for $0\le n<a$. At 200 digits there are 218,922,995,834,555,169,026 one-step and 693,388,850 two-step inputs. Adding seven to each entry of $u$ in the second case gives the internal labels of the [moving-cut trajectory classes](cut-counts.md) at half the width, rounded down. At 400 digits both counts are 5,247,838,801,737,110,643. The bijection concerns the labels alone.

[TenfoldHalf](../formal/TenfoldHalf.lean) and [TenfoldCount](../formal/TenfoldCount.lean) give the bijection with the budget lists and prove the recurrence and census. See the [joint verification report](../results/tenfold_lean.json), [tensor ranks](tenfold-rank.md) and [finite palindrome bounds](tenfold-steps.md). No decimal orbit is certified infinite by this test.
