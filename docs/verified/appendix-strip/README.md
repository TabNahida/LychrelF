# A spatial proof of the 10001 pattern

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

The [time certificate](../appendix-exact/README.md) reduces equality at
the twelfth decimal record to a palindrome `P` and a plan of 52 further
additions. Call this condition `Winner P`. The plan prescribes growth
exactly and requires the scheduled visits. Extra visits need not be
excluded in the spatial test.

[StripFinal.lean](StripFinal.lean) proves `FourPhase.Strip.spatial`,
the unconditional equivalence of `Winner P` with `Placed P` for all
positive `P`. The latter means that `P` is a palindrome, made of one
or more copies of `10001` with **19 or at least 21 zeros** between
consecutive copies. [StripWords.lean](StripWords.lean) defines the
placement recursively, including the infinite zero padding after the
last block. The separate theorem `Strip.equality` still takes a valid
time certificate as a hypothesis. [ExactRecords.lean](../appendix-exact/ExactRecords.lean)
discharges it in `FourPhase.Prefix.Exacts.classification`.

## Necessity

The initial four visits force all digits of `P` to be 0 or 1. Read
the padded stream from the low end. Since `P` is a palindrome the input
pair sums are twice these bits. The [column machine](../appendix-middle/README.md)
stores the two carries and one delayed high digit at each of the 52
steps. At the true outer boundary it starts in mode A. Two more
boundaries B and Z suffice for all accepted paths. Their exact encodings
are in [StripProgram.lean](StripProgram.lean). The rules inspect one
extra bit after the consumed string.

| From | Consumed digits | Next bit | To |
|---|---|---:|---|
| A or B | `10001` then 19 zeros | 1 | B |
| A or B | `10001` then 21 zeros | 1 | A |
| A or B | `10001` then 21 zeros | 0 | Z |
| Z | one zero | 1 | A |
| Z | one zero | 0 | Z |

[intervals.cpp](intervals.cpp) produces prefix partitions for these
three boundaries. Allow either incoming carry at the unknown high end.
Bound each quantity by an interval, use the entire digit range if
reduction modulo 10 crosses a boundary, and intersect outputs on a
required visit. An empty interval proves impossibility. A forced cut
requires every boundary component to be pinned. An undecided prefix
splits into both possible continuations. [StripProbe.lean](StripProbe.lean)
proves soundness for all complete paths, including ones of unbounded
width. The independent Python check uses explicit digit sets.

| Mode | Maximum depth | Leaves | Impossible | Forced |
|---|---:|---:|---:|---:|
| A | 50 | 503 | 491 | 12 |
| B | 50 | 503 | 491 | 12 |
| Z | 26 | 93 | 83 | 10 |

The three partitions cover all continuations of their prescribed
initial bits. Thus every possible path must obey these rules.

## Sufficiency

There are eight directed transitions after separating A and B.
[StripPaths.lean](StripPaths.lean) verifies concrete paths for each.
They can be joined along a placement, continuing with zeros after
the last block. Conversely, repeated positive-length cuts on an
eventually zero stream produce a finite list of blocks. The two
directions of this argument use the exact machine, independently
of the interval approximation.

## Replay from this directory

~~~sh
python3 -I -B verify_intervals.py --saved
python3 -I -B verify_intervals.py
python3 -I -B verify_strip.py --saved
python3 -I -B verify_strip.py
~~~

See [strips.json](strips.json) for the interval tests. The earlier
[exhaustive carry-set calculation](../appendix-equality/README.md)
is an independent derivation of the same classification.
