# Why repeating decimal ends do not give a growing return through 47 steps

**English** · [简体中文](decimal-circuits.zh-CN.md) · [Topic index](topics.md)

**Result with exhaustive computations.** In base ten there is no return of the form below with $1\le p\le47$. Here $T$ is ordinary reverse-and-add, the $X_i$ are arbitrary fixed digit strings, each $U_i$ is nonempty, $m,h\ge1$, and the identity need only hold for sufficiently large $k$. Palindromes are allowed.

```math
W(k)=X_0 U_1^k X_1\cdots U_m^k X_m,\qquad T^pW(k)=W(k+h).
```

The [previous bound](decimal-ends.md) was 33. A second conclusion concerns actual integers. If the first $d\ge21145$ opposite digit sums agree at times zero and $p\le47$ with $p>0$, then on **at least the outer $d-17716$ pairs** the sums already recur at a spacing of 8, 11 or 12 throughout this interval. The individual digits recur at that spacing from step one. If the original match was digit by digit, the digits recur from step zero too.

Both statements concern finite descriptions of the orbit. They leave the fate of 196 open.

## Repetition in time

Read a 1 whenever the width grows by one digit. Let $g$ be the number of ones. The [sharp depth bound](decimal-depth.md) leaves just twelve schedules up to time rotation. Every one is a power of one of these strings, indexed by its length $s$. The base string itself may be a repetition.

`8 = 01010101` · `11 = 00001110001` · `12 = 000100010001`

A cut stores the carries and any high digit still needed after a gain. A vertex is live if it begins an arbitrarily long path toward the center. On each live cut the whole vector of time coordinates is a repetition of the first $s$ coordinates. Projection preserves **all live successors**, checked in the original coordinates. This is stronger than finding the same number of vertices.

The last column is a sufficient number of inner pairs to discard from a finite match. It need not be optimal. The two preceding counts use rotations with and without digit complement respectively.

| $p$ | $g$ | $s$ | With complement | Rotations only | Pairs to discard |
|---:|---:|---:|---:|---:|---:|
| 8 | 4 | 8 | 239 | 466 | 21 |
| 11 | 4 | 11 | 29 | 29 | 38 |
| 12 | 3 | 12 | 64 | 64 | 42 |
| 16 | 8 | 8 | 239 | 466 | 528 |
| 22 | 8 | 11 | 29 | 29 | 68 |
| 24 | 6 | 12 | 64 | 64 | 1369 |
| 24 | 12 | 8 | 239 | 466 | 3309 |
| 32 | 16 | 8 | 239 | 466 | 17716 |
| 33 | 12 | 11 | 29 | 29 | 170 |
| 36 | 9 | 12 | 64 | 64 | 109 |
| 40 | 20 | 8 | 239 | 466 | 1670 |
| 44 | 16 | 11 | 29 | 29 | 248 |

The [two native traversals](../scripts/decimal_circuits.cpp) solve the local equations in opposite directions. They visit 8,344,224,008 and 22,155,522,747 candidate edges respectively. Both start at the actual exterior, applying symmetries only to interior cuts. A path back to an active ancestor can continue indefinitely, as can a path to a completed live vertex. All other completed vertices have finite depth, one plus their maximum child depth, with leaves at depth one. Reusing a finite depth requires an exact key match. Eviction only adds work.

Once a path leaves the live set it cannot reenter. The larger depth among finite paths in one traversal bounds the number of retained vertices after this departure. Use the better of the two valid bounds and add one, since the last actual pair might fail the one-layer lookahead. This gives the table.

## Why the digits also agree

Fix two adjacent cuts. In the [column equations](decimal-depth.md) their offsets are fixed. Compare two cyclic solutions at the same phase. A positive input sum difference $\delta$ gives output digit differences $\delta/10^e$ and $\delta$, where $e$ is the growth bit. Both are integers. Hence the sum difference strictly increases, contradicting a full circuit. The same argument works with high and low interchanged. Consequently the time shift by $s$ preserves the sums and both output digits. [Lean](../formal/CutTime.lean) proves this step for arbitrary positive integer divisors when one is one.

## Short closed walks and growing blocks

Pass to an arithmetic progression to absorb $h$ into the words. The gain in one return is now $g=\sum_i|U_i|$. As in the [exterior argument](word-exterior.md), periodic outside streams force a closed walk in the direction from the ends toward the center. Its primitive length is at most

```math
B(g)=\max\bigl(\lbrace g\rbrace\cup
\lbrace\mathrm{lcm}(a,z):a,z\ge1,\ a+z\le g\rbrace\bigr).
```

Enumerate actual closed walks on the projected graph, without identifying states along a walk. Repeated interior vertices are allowed. Each native traversal independently starts at every target of an edge to an active ancestor, then follows unquotiented edges. Every quotient circuit contains such an edge by first-completion order. Rotating time or complementing every digit transports a raw circuit to that representative. Both lists agree after normalizing origins and complements.

The [record](../results/decimal_circuits.json) includes the actual cut labels. Listed up to the largest required $B(g)$ in each group, the periods below are the periods of **both** digit streams in every phase.

| Time spacing | Maximum gain | Walk bound | Periods |
|---:|---:|---:|---|
| 8 | 20 | 99 | 20, 48, 61, 64, 69, 92, 97 |
| 11 | 16 | 63 | 1 |
| 12 | 9 | 20 | 1, 9 |

Two distinct outer blocks would need a combined width at least twice the period. A single block would require the period to divide the gain and one side to be a rotation of the reversal of the other. The only nonconstant cases still needing the reversal test are period 20 at step 40 and period 9 at step 36. Both fail at every phase.

## Can a separator change the picture?

The stationary cases have opposite sum nine. At spacing eleven the carry pattern is `00111010011`, and at spacing twelve it is `001010110101`. The [earlier proof](decimal-ends.md) covers all cases through 33. The new stationary cases have 36 and 44 steps respectively for the twelve- and eleven-step patterns.

Use the [separator argument](word-exterior.md) at each possible boundary slope $1\le j<g/2$. Move the first $j$ gains to the low side and start from the stationary cut. Remove just its self-loop at the root. The [C++ traversal](../scripts/decimal_seams.cpp) and [Python enumeration](../scripts/decimal_circuits.py) agree at every level. The four trees at step 36 have 36, 267, 3,755 and 28,857 vertices. The seven at step 44 have 50, 763, 6,305, 55,313, 193,830, 557,453 and 2,102,068. All departures die within seven edges.

Thus neither outer digit stream can change before a bounded central margin. At step 36 the gain is odd, so one repeated block crosses the middle and would have to be constant with two different values. At step 44 the [center obstruction](temporal-center.md) applies to the four copies of the eleven-step pattern, for both starting parities. This exhausts the schedules.

## Reproduction

The first command checks the projected walks, all eleven trees and the [Lean proof](../results/decimal_circuits_lean.json) of uniqueness. The large graph exhaustion is computational. Rebuild and run the remaining commands for a full traversal. The optional cache is local. For the two long 32-step runs the environment variable `LYCHRELF_CHECKPOINTS` may point to a private directory with ample free space. A stopped run gives no exclusion.

```sh
python3 scripts/decimal_circuits.py --lean
xmake -b decimal_circuits
xmake -b audit_decimal_circuits
xmake -b decimal_narrow
xmake -b audit_decimal_narrow
xmake -b decimal_seams
python3 scripts/decimal_circuits.py --search --cache build/decimal-circuits-cache
```
