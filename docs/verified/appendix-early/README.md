# Forced schedules at the early decimal records

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

Let `P` be the first output of a positive input, or the input itself
when time 0 counts. In the following schedules `P` is numbered 1.
The [record times](../appendix-peaks/README.md) are minima over all
positive starting terms. A record means attaining such a minimum.

| Record | Required visits through the deadline | Steps gaining a digit |
|---|---|---|
| Sixth | 1, 3, 5, 6, 7, 8 | 4 |
| Ninth | 1, 2, 3, 4, 6, 9, 10, 11, 12 | 5, 7, 9 |
| Tenth | Previous row and 16 | 5, 7, 9, 13, 15 |
| Eleventh | Previous row and 18 | 5, 7, 9, 13, 15, 17 |

For an inclusive input the step into `P` is virtual. Actual time is
one less than the number displayed. In particular the tenth and
eleventh records have **exactly the same set of starting terms**,
as proved by `FourPhase.Early.lockstep` in
[EarlyEleven.lean](EarlyEleven.lean).

## Certifying the schedules

Use the first three opposite digit sums and one unknown incoming
carry at the high end. A local mark `M` detects agreement of the
three compared pairs and `D` denotes growth. There are 6,498 states
and 12,996 transitions. Pack the two schedules into 26 checks, the
first 18 for the ninth through eleventh records and the final 8 for
the sixth. Write `m_i,d_i` for the requested bits. For each edge
`v → w` at slot `i` the potential satisfies

```math
p_i(v)+40m_i\ge p_{i+1}(w)+40M+[M\ne m_i]+[D\ne d_i].
```

At slots 0, 18 and 26 the potential is 512. At 12 and 16 it is at
least 512. A record has at least the required number of marks because
every visit is marked. Summing leaves no budget for any misplaced
event or false mark. The proof handles an initial palindrome by a
virtual no-carry transition.

## From times to positions

Four opening visits force a palindromic word `P` with digits 0 and 1.
The three doublings after `P` are carry-free. A visit at step 6
forbids adjacent ones. Tracking the next three additions forces
separation of the ones by at least four positions, and this separation
suffices for the ninth record. More explicitly, for the digit stream
`f` of `P` let `A` add the previous digit to the current one. At
step 7 the pair sums are `5 A²f`. With `A²f = 2d+a`, `a` binary,
the next sums are `10a` plus the previous and next values of `d`.
This gives the four-position condition at the ninth step.
See [EarlyBurst.lean](EarlyBurst.lean) and [EarlyNine.lean](EarlyNine.lean).

For the tenth record a distance of five between ones is forbidden.
The transition calculation in [EarlyBand.lean](EarlyBand.lean)
turns just this distance into adjacent sixes, preventing the required
carry-free hit at step 16. With that obstruction absent the step-16
palindrome uses only 0, 1, 2 and 6, with outside digit 6. Two more
steps give the eleventh visit. The [summary table](../appendix-middle/README.md)
expresses all these conditions directly on `P`.

## Replay from this directory

~~~sh
python3 -I -B verify_schedules.py --saved
python3 -I -B verify_schedules.py
python3 -I -B verify_early.py --saved
python3 -I -B verify_early.py
~~~

The native generator is [schedules.cpp](schedules.cpp). Python checks
the two clocks, all edges and the emitted Lean table independently.
The last two commands check the export and its reconstruction.
