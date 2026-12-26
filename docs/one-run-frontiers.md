# Arbitrary-width exclusions in base six and base ten

**English** · [简体中文](one-run-frontiers.zh-CN.md) · [Topic index](topics.md)

**Update.** The [extended search](verified/appendix-frontier/README.md)
raises the necessary period to **56 in base six** and **52 in decimal**.
This note proves the earlier bound and documents its finite checks.

**Earlier result.** A fixed-boundary return around one growing constant
digit run requires period **at least 48 in both base six and base
ten**. Each period counts individual applications
of ordinary reverse-and-add. The proof covers eventual returns
after an arbitrary finite entrance. No bound is placed on either
fixed end. A different digit at each phase is permitted. At period
48 this stage left growth 20 in base six and 12 in decimal undecided.

In particular the [width-limited period-24 result](exterior-block-period-twenty-four.md)
in base six now has an arbitrary-width extension. Larger periods
are not decided by these calculations. Multiple growing runs,
nonconstant repeated blocks and general orbits such as the decimal
trajectory of 196 need separate arguments.

## 1. The cases that need a graph

Write p for the period and g for total digit-length growth.
The [endpoint inequalities](universal-exterior-growth.md) give
p/3<=g<=p/2 for base six and p/4<=g<=p/2 for decimal.
The [bulk dynamics](one-run-boundary-dynamics.md) exclude the two
extreme digits and require doubling modulo b-1 to return the
starting digit d in p steps. The [digit-sum test](one-run-reverse-automaton.md)
requires gcd(b-1,2^p-1) to divide gd.

* In base six, 4 divides p and 5 divides g. The [earlier
  proof](exterior-block-period-twenty.md) covers periods through
  twenty. The remaining pairs are (24,10), (28,10), (32,15),
  (36,15), (40,15), (40,20), (44,15), (44,20).
* In decimal p is even. If 6 does not divide p, only d=3,6
  qualify. Otherwise 3 divides g and again only those two digits
  qualify unless 9 divides g, when every d from 1 to 8 qualifies.
  When only 3 and 6 qualify the [alternating obstruction](one-run-alternating-obstruction.md)
  excludes equality 2g=p. We kept the equality cases through p=30
  as controls. We omit exactly those at p=32,34,38,40,42,44,46,48 by that
  argument. At p=36,g=18 all eight digits are tested.

The [producer](../scripts/certify_one_run_frontiers.py) uses the
divisibility tests directly, and the [auditor](../scripts/verify_one_run_frontiers.py)
enumerates the resulting progressions separately. Their lists of
131 pairs with starting digits agree. These include the three
completed decimal cases (48,15), (48,18) and (48,21).

## 2. Endpoint schedules

In temporal order a bit 1 means an overflow. Rotate each cyclic
schedule to start immediately after a 1. At the outermost layer
the sum q of the first and last digits obeys the exact rules

    0   q -> 2q+H       H=0 or 1, q+H<b
    1   q -> 1+q%b      q>=b-1.

Here H is the bit carried into the leading digit. The second rule
includes the exceptional overflow at q=b-1. The first q is between
1 and b. A closed walk of sums also recovers the endpoint digits,
since a step determines both the next low and high digit. The
first sum and the final leading one determine the first pair.

The [forward program](../scripts/one_run_frontiers.cpp) computes
a Boolean table of returns to each possible first q indexed by
remaining length, remaining overflows and current sum. It uses
this table to enumerate all closed schedules. It keeps the greatest
numeric rotation, first temporal bit least significant. This rotation
ends in a 1. Every retained schedule is checked again at the root
using the full column equations. The [independent program](../scripts/audit_one_run_frontiers.cpp)
instead walks the actual endpoint digits, building the first cut
during the walk, and keeps the least numeric rotation among those
ending in a 1. Patterns always mean necklaces, including proper
powers. Even when a pattern repeats, its cuts need not repeat
in the shorter period.

Starting from q>=1, every nonoverflow at least doubles q and
requires q<b. Thus between successive overflows there are at
most three ordinary rows for six and four for ten. This supplies
the small alphabet of temporal segments used next.

## 3. From an endpoint to every finite width

Use [deferred cuts](base13-one-run.md#3-an-exact-smaller-graph-for-arbitrary-boundary-widths).
At an ordinary phase store the low and high exterior carry bits.
At an overflow store the low carry and the high offset z, encoded
as z+1 in [0,b]. A complete cut takes 2p+2g bits in base six and
2p+3g in decimal. Widths above 128 bits use a 256-bit integer.
All computed keys are exact. The exterior is a separate root.

A segment consists of zero or more ordinary steps followed by
one overflow. For each segment length, segment code and input
pair sum, precompute every possible output sum and new segment
code. The forward table calls the column equations in temporal
order. For a complete cut and each possible first sum, propagate
sets of viable sums **backwards** around the time cycle. Then
emit the new cuts forwards, choosing only transitions that reach
the required final sum. The auditor builds tables by solving for
each preceding sum from its successor. It propagates sets forwards
then emits the cuts in reverse temporal order. In both cases the
emitted transition is a complete closed temporal walk at one
radial layer.

An additional exact pruning rule makes the largest cases tractable.
While emitting a prospective cut, track the set of possible sums
for one **more** radial layer through the already emitted segments.
Start with every sum. If this set is empty no transition out of
the prospective cut is possible. The auditor runs this test on
suffixes by inverse images. Neither implementation needs this
pruning at the initial exterior step.

Every accepting stable cut has a constant-digit self-loop, using
the stable carries of doubling mod b-1. It cannot be lost to this
test, even when it is the last layer of a proposed family. The
forward engine tests all cuts that have a surviving successor.
The auditor tests each retained cut before expansion. Both include
all recurrent middle alignments, even ones disallowed by digit sum
in cases where other digits passed that filter. Only rotations
that preserve the selected schedule identify cuts. Such rotations
preserve transitions and the full target set. The implementations
take opposite extrema of these rotations.

A search finishes only when no pending cut remains. Duplicate
suppression compares the entire key. On large graphs the programs
use bounded direct-mapped tables with different hashes and sizes,
handling zero separately. A collision can force a revisit. It
cannot suppress a distinct cut. If a cache forgets a cycle the
search may run longer, so only a completed exhaustion certifies
absence. Frontier or memory limits abort with no verdict. The
counters below include repeated work, including dead entries.
The deepest productive layer is a diagnostic, not a width cutoff.

## 4. Results and checks

| Base and period | Cases | Schedules | Forward entries | Productive entries | Independent entries |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 6 through 44 | 8 | 1,708,491 | 215,259,222 | 38,705,664 | 158,722,295 |
| 10 through 46 | 120 | 41,145,363 | 10,675,218,357 | 1,308,493,084 | 8,535,184,672 |
| 10 at 48, partial | 3 | 21,976,584 | 29,909,545 | 472,924 | 27,499,817 |

There was no terminal cut. The forward run in base six at (24,10)
checked 639 schedules and reached productive depth 5,963. Decimal
(34,14) checked 36,365 schedules and reached depth 21,143. The
single schedule `0010101001010001010101001001010101` accounted for
9,424,868,240 forward entries. This is why short depth searches
alone would give little evidence in that case.

At (48,12) in decimal only the schedule consisting of twelve copies
of 0001 remains. Indeed, four ordinary steps in a row force the next
overflow sum to be at least 16. The new sum is then at least 7,
so at most one ordinary step can follow before the next overflow.
Grouping each such long gap with its short successor gives an average
strictly below three if any occurs. Thus all gaps have three ordinary
steps, each starting at sum one, with sum ten just before overflow.
The middle digit is 3 or 6. The audit frontier exceeded 20 million
entries here. At (48,20) in base six both programs exceeded their
resource limits. Neither case has a verdict. The base-six result
does not constrain the [two growing runs](base6-orbits.md) surrounding
a finite center.

The [primary report](../results/one_run_frontiers.json) includes
every case, all large schedules and a hash of the source. The
[audit report](../results/one_run_frontiers_audit.json) binds both
the primary report and the independent source. The schedule counts
agree case by case. The [local comparison](../tests/check_one_run_tables.cpp)
also checks the multisets of all 194,800 transitions in 16,368
ordinary segment tables, including their Boolean set images.

For a fast control and full reproduction, respectively, use

```sh
python3 -B -m unittest tests.test_short_periods.FrontierTests
python3 -B scripts/certify_one_run_frontiers.py --threads 4
python3 -B scripts/verify_one_run_frontiers.py --threads 4
```

The two full runs require C++20, GCC with OpenMP and Clang with
unsigned extended-width integers. The wide cases are run without
OpenMP. Several gigabytes of memory and substantial CPU time may
be needed. Earlier unpruned attempts that reached a resource limit
are excluded from both reports.
