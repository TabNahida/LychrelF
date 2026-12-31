# Periodic decimal growth through period 53

**English** · [简体中文](decimal-periods.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Suppose a decimal reverse-and-add orbit eventually repeats its width changes. The digits themselves can vary from turn to turn. Which growth patterns still allow palindromes arbitrarily late?

**For least periods through 13, only three patterns and one phase of each remain possible for arbitrarily late palindromes.** A period of 2, 7 or 12 would already give a decimal Lychrel number on the tail. In particular, this rules out recurring palindromes on the seven-step pattern `0000111`. We have no proof that any positive integer sustains even one of the listed patterns forever.

## 1. Short periods on finite intervals

Start at a positive integer, add its digit reversal without leading zeroes and continue through palindromes. Record 1 for a gain of one digit and 0 otherwise. The [least period](decimal-short-period.md) may end in a partial copy. Print the lexicographically first cyclic rotation of a block. Phase 0 is the first bit printed. The phase of a visit is the phase of the addition that **produces** that palindrome.

If the least period is at most 13, **163 consecutive additions** restrict the record to these eight possibilities. At **355 additions**, the last column applies to the **119th output**, with 118 earlier and 236 later additions in the same interval. Slide this window to test any output with these margins. A dash excludes a palindrome there.

| Period | Growth block | Possible phase for a visit |
|---:|:---|---:|
| 2 | `01` | — |
| 4 | `0001` | 2 |
| 7 | `0000111` | — |
| 9 | `000100011` | 4 |
| 9 | `001010101` | — |
| 11 | `00001110001` | 3 |
| 11 | `00010010111` | — |
| 12 | `000100100011` | — |

Allow periods through 15 and use 492 additions. Only `00100101010101` of length 14 is added to the list of growth blocks. The 355-step visit test above concerns periods through 13. None of these window lengths is claimed to be optimal.

For `0001` the visit times obey a second restriction. Allow 479 earlier and 620 later additions in the same run for each tested output. Any two such palindromes are **at least 24 additions apart, at a multiple of 12**. The [joint visit test](decimal-recurrence.md) raises the lower bound to 156 with 195 earlier and 189 later steps.

## 2. The full list and how to read it

There are 346,703,854,338,999 primitive binary blocks of length at most 53 up to rotation. For any **26,114 consecutive additions** of least period at most 53, only [750 blocks](../results/decimal_periods.txt) survive the tests below. The least period cannot be 1, 3, 5, 6, 8, 10, 13 or 15. Among the 99 remaining blocks of length 53, 42 have no marked phase in this calculation.

Each line gives the block, the number of pairs checked, a decimal mask, and two margins $L,R$. A palindrome with at least $L$ earlier and $R$ later additions in the run requires bit $i$ of the mask at its phase $i$, counting bits from the right starting at zero. The two margins are at most 7,985 and 9,101. All remaining bits correspond to additions without a width gain.

**316 masks are zero.** Suppose such a block repeats from the addition with input $x_s$ forever. Then all outputs from $x_{s+L+1}$ on avoid palindromes. Thus $x_{s+L}$ is Lychrel under the [positive-step convention](positive-steps.md), and $x_{s+L+1}$ also qualifies if time zero is tested. The independent seven-step exclusion above and the [945-step test for the earlier 53-step example](decimal-exclusion.md) cover two further blocks with nonzero masks. A nonzero bit is only a necessary condition.

## 3. Why the search covers arbitrary widths

Use the sums of opposite digits from the ends inward. Both digit streams continue past the centre, then [become zero beyond the full width](decimal-padding.md). Every actual step determines an edge between prefixes. A marked edge has equal high and low output digits at every pair read so far.

**First four pairs.** Read growth labels on sets of four-pair states. Starting with all admissible states, successive images under one whole block can only shrink. An empty image excludes the repetition. A fixed nonempty image can represent paths whose states differ on every turn of the block. The two programs enumerate primitive rotations in opposite reading directions. They agree on 91,231 candidates. The forward test first removes states with no sufficiently long past. Allowing for this and for rotation, its first-stage exclusions need at most 218 steps. The reverse test needs 203.

**Further pairs.** Give each phase its own set of vertices, one per whole prefix. To add a pair, try all sums from 0 to 18 at each vertex. Delete extensions without a predecessor or without a successor, repeating each pass until stable. In one implementation the equations for a new pair are

```math
q+10a=dh+b,\qquad q+c=l+10e,\qquad r=h+l .
```

Here $d=1$ on a flat step and $d=10$ on a gain. The input and output sums are $q,r$, the output digits $h,l$, the high offsets satisfy $-1\le a,b<d$, and $c,e$ are low carries. The other implementation uses ordinary carries and keeps the high digit delayed by a gain. Both enforce the [two forced carries after a 9](decimal-short-period.md). A proposed layer over 7,200,000 vertices stops the extension and leaves the previous layer intact. There is also a 64-pair cutoff. Neither cutoff excludes a candidate.

**Charging time for deletions.** Initially no context is needed. Within a predecessor pass, each phase starts at extra cost zero. Whenever its mask shrinks, raise its cost to at least one plus the cost of the preceding phase. This is sufficient because an actual prefix has a predecessor one step earlier. Add the maximum extra cost to the left margin. Use the opposite direction for the successor pass and the right margin. The forced-carry check uses one more earlier step. An empty phase excludes a run of length $L+R+p$ since all $p$ phases occur in its interior. The programs use different orders, so the report keeps conservative bounds from both.

## 4. Independent checks and limitations

For the short list, [Python](../scripts/decimal_periods.py) checks all primitive blocks through 15 with the nine-bit decoder and finite four-pair walks. Two independent programs use [open windows](../results/decimal_periods_windows.json) to eliminate eight further blocks and 125 of the 128 phases examined through period 13. For `0000111` at phase 3 the marked case becomes empty at the 31st pair. Shortening an interval after a layer only forgets conditions.

For `0001` at 13 pairs the graph has 1,803,951 vertices. Search from every marked edge to every later marked edge, keeping the vertex and distance modulo 12. Breadth-first search gives minimum distance 24 and only residue 0. The other program traverses the edges backwards. These are finite graph calculations. Lean checks the underlying [digit rules](../formal/MarkCell.lean) and [forced carry](../formal/ShortCarry.lean). The large graphs, their margins and their path counts have not been replayed in Lean.

[Signed offsets](../scripts/decimal_periods.cpp) · [ordinary carries](../scripts/audit_decimal_periods.cpp) · [counts by period](../results/decimal_periods.json)

```sh
xmake -b decimal_exclusion
xmake -b decimal_periods
xmake -b audit_decimal_periods
python3 -I -B scripts/decimal_periods.py
python3 -I -B scripts/decimal_periods.py --windows
python3 -I -B scripts/decimal_periods.py --search --threads 4
```

The first command after the builds checks the saved data and the small four-pair enumeration. The second also checks the windows and spacing. The last recomputes the complete census.
