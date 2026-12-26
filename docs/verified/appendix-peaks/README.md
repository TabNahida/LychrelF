# Earliest possible times of the first twelve decimal visits

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

For each positive input apply decimal reverse and add without stopping.
A visit is a palindromic term. Each column below optimizes over all
positive integers, independently of the other columns.

| Visit number | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Starting at time 1 | 1 | 2 | 3 | 4 | 6 | 8 | 10 | 11 | 12 | 16 | 18 | 53 |
| Including time 0 | 0 | 1 | 2 | 3 | 5 | 7 | 9 | 10 | 11 | 15 | 17 | 52 |

For the first row 10000 works in every column except the sixth. There
use 1000150. Their first outputs 10001 and 1510151 witness the second
row. The two rows have the same minima even if the initial width is
fixed to **any prescribed width of at least 31 digits**. This follows
by the [width construction](../appendix-lift/README.md).

Every consecutive 52 outputs contain at most eleven visits. The
next output can raise this to twelve. The exact Lean statements are
`FourPhase.Prefix.Peaks.earliest`, `prescribed`, `every_segment` and
`record_53` in [PeakRecords.lean](PeakRecords.lean). See
[the classification table](../appendix-middle/README.md) for all
attaining inputs and [the last column](../appendix-exact/README.md)
for the complete twelfth-visit proof.

## Why the lower bounds are universal

Use the two-carry [prefix model](../appendix-density/README.md).
Each leaf now has twelve integer prices `P_j`. Interpret `53 − P_j`
as a lower bound on the steps needed for `j` additional visits. Set
`P_0 = 53`. When a transition from `q` to `z` has prefix match bit
`M`, every coordinate `1 ≤ j ≤ 12` must satisfy

```math
P_{j-M}(z)\le P_j(q)+1.
```

A false positive mark safely reduces the number of required visits.
One can therefore induct on the number of steps, replacing `j` by
`j−M` even when no actual visit occurred. For a partial destination prefix use the maximum
price in each coordinate over its completions. Sum the inequalities
until the required count has been reached. Subtracting the root prices
from 53 gives exactly the first row above. The inclusive case also
allows the initial term to be counted by a virtual transition.
The concrete witnesses are evaluated in [PeakTimes.lean](PeakTimes.lean).

The tree in `prices.txt` has 2,550,402 leaves of depth at
most 18, with 5,100,804 carry transitions. The C++ programs construct
and merge the tree. Python checks the prefix partition, the whole-block
integer transitions and the emitted Lean data. [PeakBytes.lean](PeakBytes.lean)
justifies the packed comparisons used in Lean. The kernel checks all
18 choices of the leading sum separately.

## Replay from this directory

~~~sh
python3 -I -B verify_prices.py --saved
python3 -I -B verify_prices.py --parallel
python3 -I -B verify_peaks.py --saved
python3 -I -B build_table.py stage --jobs 4
python3 -I -B verify_peaks.py --work stage --use-table
~~~

The second command adds native regeneration. The third checks the
saved terms. The last two rebuild the table and theorems using a fresh
stage directory. Allow several hours for the larger proofs. The
[price report](prices.json) and [proof report](formal_audit.json)
cover different checks.
