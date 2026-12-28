# Three digit sums identify the decimal growth phase

**English** · [简体中文](decimal-phase.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Three sums suffice to read the phase of a return on any of the three growth patterns below. Two can fail even when the actual digits return. For alternating growth, the sums follow an eight-step cycle. Its steps all produce nonpalindromes.

## 1. Reading the phase

Continue decimal reverse-and-add $T$ through palindromes. At each step record a bit, 1 if the width increases and 0 otherwise. A phase specifies both a row and a position in the following table. Read cyclically to the right. The first sum is the leading digit plus the units digit.

| Pattern | Phase labels | First sum at each phase |
|---|---|---|
| `01` | 0–1 | 8, 17 |
| `0001` | 2–5 | 1, 2, 5, 10 |
| `00001110001` | 6–16 | 1, 2, 4, 9, 18, 9, 10, 1, 2, 5, 10 |

Let $Q(x)$ be the ordered triple of opposite digit sums, starting at the outermost pair and moving inwards. Count a shared digit twice and use zeros beyond either end. The [lookup table](../results/decimal_phase.json) lists 173 candidate triples, with the phase label first in each entry. No triple has two labels. The following conditions guarantee that the entry exists.

* **A return of any duration.** For a positive start, let the growth bits be a cyclic rotation of any positive power of a listed pattern. If $Q(T^p x)=Q(x)$ at the end of those $p$ steps, then the triple identifies the phase at every time from 0 to $p$, inclusive.

* **A stretch without a return assumption.** For a positive start, take any $p\ge65$ consecutive steps that follow one row of the table from any phase. The triple identifies the phase at every time $32\le t\le p-32$. These margins suffice. They may be larger than necessary.

In particular, two qualifying returns sharing even one time must read the same phase there. This includes consecutive intervals that meet only at a common endpoint. The statement concerns the growth pattern and its position. It does not determine how many turns were made.

## 2. Why two sums can fail

Start with `1006650`. After 11 steps the result is `10476996750`, and a further 12 give `10474201014750`. At all three times the number begins with `10` and ends in `50`. Yet the first interval starts at phase 13 and the second at phase 2.

```text
00010000111 | 000100010001
```

The two outer sums are $(1,5)$. The [second example](../results/decimal_phase.json) switches in the other direction with $(1,6)$. The two-sum test also leaves $(10,4)$ and $(10,5)$ ambiguous in its finite graph.

## 3. The alternating case

When gains and nongains alternate, there is just one cycle of triples, up to its starting point.

```math
\begin{aligned}
(8,12,9)&\to(17,5,0)\to(8,13,5)\to(17,6,11)\\
&\to(8,14,8)\to(17,8,17)\to(8,16,16)\\
&\to(17,13,14)\to(8,12,9).
\end{aligned}
```

Every alternating return under Section 1 takes a multiple of **eight** steps. No positive step up to and including the return can produce a palindrome. On a transition from 8 to 17, the output ends in 8 and starts with 9. From 17 to 8 it ends in 7 and starts with 1. For a stretch with no return assumption the same transition rule holds for $32\le t<p-32$, comparing times $t$ and $t+1$.

## 4. Proof by three finite checks

Take a vertex to be a phase and the first $k$ sums. A sum is in the range 0 to 18, with a positive first sum. To advance one step, allow a single unknown carry from the inside, either 0 or 1. On the high side read the sums from inside to outside with that carry. On the low side read them from outside to inside with carry zero. In both directions a column with sum $q$ and carry $h$ produces the following values.

```math
(q+h)\bmod 10,\qquad \left\lfloor\frac{q+h}{10}\right\rfloor .
```

The last high carry is the growth bit. If it is 1, prepend 1 and drop the innermost output digit on that side. Add the resulting digits in opposite pairs. Keep an edge if the bit agrees with the phase, and advance the phase one place. [The column proof](../formal/DecimalPhaseColumns.lean) includes short inputs and overlaps.

Begin with one sum. Delete vertices with no incoming or no outgoing edge in the current graph, simultaneously, until nothing changes. Extend each remaining vertex by one more sum and repeat. A closed walk survives every deletion. An open walk loses at most one step at either end in each round.

| Sums | Initial vertices | Distinct edges | Rounds | Retained |
|---:|---:|---:|---:|---:|
| 1 | 306 | 247 | 8 | 19 |
| 2 | 361 | 358 | 12 | 51 |
| 3 | 969 | 1,144 | 12 | 173 |

Each layer has a rank certificate. The survivors score 15. In a layer of $k$ deletion rounds, a vertex deleted in round $j$ starting at 1 scores $15-k+j-1$ if it lacks an incoming edge, and $15+k-j+1$ otherwise. Along any edge the score strictly increases unless both endpoints score 15 and meet the next test. This yields the margin $8+12+12=32$. The entries are necessary local conditions. An individual triple need not occur on a genuine return.

[Lean checks each edge](../formal/DecimalPhaseChecks.lean), [propagates the scores](../formal/DecimalPhasePath.lean) and [proves phase uniqueness and the alternating rule](../formal/DecimalPhaseLoop.lean). It also checks the [first switch example](../formal/DecimalPhase.lean). Both kernels accept the [export](../results/decimal_phase_lean.json) and reject a changed proof. A [separate test](../tests/test_decimal_phase.py) uses fixed-width integer blocks to check the full three-sum graph in a single pass through the three coordinates.

## 5. Consequences for long matches

The [exhaustion through 52 steps](decimal-exterior.md) shows that a return of 21,145 opposite sums or more in that range must use one of these three patterns for a whole number of turns. A chain of such returns cannot change patterns. Depths and spacings may vary. In particular, a spacing of 8 followed by 11 is impossible. An 8 followed by 24 forces alternating growth in both intervals.

For the eleven-step pattern, let $d\ge21145$ be the least comparison depth and let $R$ count complete turns of 11 across the chain. By the [projection bounds](decimal-circuits.md), discarding 248 pairs suffices at all four possible spacings 11, 22, 33 and 44. Thus at every 11 steps the outer $d-248$ sums agree. For disjoint ends at the start with width $n\ge 2d$, the [lifetime bound](decimal-lifetime.md) gives

```math
4R\le n-2d+498,\qquad R\ge3\ \Longrightarrow\ 4R\le n-2d+493.
```

Consequently, an infinite chain of deep returns at these spacings could use only the alternating pattern or the four-step pattern. The reasoning also covers an initial overlap for this last conclusion, since the width increases on each turn and one can restart with fixed depth 21,145 at a later stage. These consequences use the cited finite searches as well as the phase proof. No such infinite chain is established.

The [four-sum classification](decimal-identify.md) covers all spacings through 53 from a depth of 2,655 pairs. It includes four additional growth patterns. Three sums may then be ambiguous even when the spacing is known to be 53.

## 6. Reproduction

```sh
python3 -B -I scripts/decimal_phase.py
python3 -B -I scripts/decimal_phase.py --lean
python3 -B -m unittest tests.test_decimal_phase
```
