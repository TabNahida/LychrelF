# Which inputs attain the first twelve decimal records?

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

Start with a positive integer `n`. Repeatedly add its decimal reversal
without stopping at palindromes. For the positive-time column set
$P=n+\mathrm{rev}_{10}(n)$. For the inclusive column set $P=n$.
In **every row** require $P$ to be a palindrome. Inspect its canonical
decimal expansion, without padding. The table lists necessary and
sufficient conditions for the indicated visit to occur at the earliest
possible time. Those times are proved in [PeakRecords.lean](../appendix-peaks/PeakRecords.lean).

Write `(d,k)` if all nonzero digits are `d` and any two are at least
`k` positions apart. Position distance counts the difference of
indices. For example `10001` has distance 4, with three zeros between
the ones. A single nonzero digit satisfies every spacing requirement.

| Visit | Positive time | Inclusive time | Additional condition on P |
|---|---:|---:|---|
| 1 | 1 | 0 | None |
| 2 | 2 | 1 | Every digit at most 4 |
| 3 | 3 | 2 | Every digit at most 2 |
| 4 | 4 | 3 | Every digit at most 1 |
| 5 | 6 | 5 | `(5,2)` or `(1,2)` |
| 6 | 8 | 7 | Copies of `151` with at least one zero between consecutive copies |
| 7 | 10 | 9 | `(4,4)` or `(2,3)` or `(1,3)` |
| 8 | 11 | 10 | `(2,4)` or `(1,3)` |
| 9 | 12 | 11 | `(1,4)` |
| 10 | 16 | 15 | `(1,4)` and no two ones at distance 5 |
| 11 | 18 | 17 | `(1,4)` and no two ones at distance 5 |
| 12 | 53 | 52 | Copies of `10001` with 19 or at least 21 zeros between consecutive copies |

A row expressed in copies allows a single copy and forbids any other
digits. The palindrome condition applies to the **whole** string.
For instance the consecutive gaps must form a palindrome too. Each row
classifies its own record. There is no requirement to attain the earlier
records at their individual deadlines.

## Proof map

* [MidRun.lean](MidRun.lean) treats uninterrupted visits. Starting
  from a palindrome, `r` further consecutive palindromes occur exactly
  when each digit multiplied by `2^r` is below 10.
* [MidRecords.lean](MidRecords.lean) treats visits five through eight.
  [MidSummary.lean](MidSummary.lean) joins this with the
  [proof for nine through eleven](../appendix-early/README.md). Its
  `FourPhase.Middle.first_eleven` and `all_positive` cover the first
  eleven rows for both conventions.
* [ExactRecords.lean](../appendix-exact/ExactRecords.lean) proves the
  final row using [a separate spatial classification](../appendix-strip/README.md).

## The finite machines for rows five through eight

The first three sums of opposite digits give 6,498 states with two
possible outgoing edges each. [bounds.cpp](bounds.cpp) computes upper
bounds for horizons 1 through 10 by maximizing the current match bit
plus the previous horizon's value at the destination. [MidCheck.lean](MidCheck.lean)
checks the recurrence. [MidTime.lean](MidTime.lean) prunes a path only
if the remaining upper bound cannot supply the missing visits. Each
record requires a palindromic `P` and one of the schedules
`v5,v6,v7,v8` in [MidBasics.lean](MidBasics.lean).

Now read the digits of `P`, padded with zeros, from one end. A boundary
stores `c+2h+4y` in base 64 for each step. The bits `c,h` are the low
incoming and high outgoing carries. The digit `y` is the previous high
output when growth shifts that stream by one place. On each column
[MidMachine.lean](MidMachine.lean) tries both high incoming carries,
checks the required events and propagates the pair sums through all
steps. The path starts at the outside boundary and eventually reaches
the zero boundary. Low carries are unique going forwards, high carries
going backwards from the zero tail. [MidRead.lean](MidRead.lean) and
[MidWrite.lean](MidWrite.lean) prove both implications.

[charts.cpp](charts.cpp) gives eight finite graphs. In the order of
[charts.json](charts.json), the numbers of reachable states are
`4,4,8,32,32,32,32,32` and the numbers able to finish are
`3,3,5,5,6,6,5,6`. The certificates check all transitions, the
impossibility of a dead state becoming live, the map to the smaller
block language and the lifting of allowed paths. The resulting block
conditions are converted to digit spacings in [MidSpacing.lean](MidSpacing.lean).

## Replay from this directory

~~~sh
python3 -I -B verify_bounds.py --saved
python3 -I -B verify_charts.py --saved
python3 -I -B verify_bounds.py
python3 -I -B verify_charts.py
python3 -I -B verify_middle.py --saved
python3 -I -B verify_middle.py
~~~

The two data checks also regenerate the native results when run without
`--saved`. The last two commands verify the 38 named results of this
chapter. Replay the [twelfth record](../appendix-exact/README.md)
separately for the final row.
