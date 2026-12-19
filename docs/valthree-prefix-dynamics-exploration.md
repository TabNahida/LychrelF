# Partial stationary prefixes can grow and then erode

## Finding

The seven-base graph census found that every surviving local kernel
mismatched the stationary word S within its first five pairs at the two
permitted entry horizons. A time-uniform version of that observation is
false, already in base 515. This continuation gives exact counterexamples
to the time-uniform version and tests the original horizon observation
on deliberately selected larger bases. It finds no horizon counterexample;
the original horizon question remains unresolved.

In base `b=515`, the stationary block has `L=120` pairs. Its first six
radial sums are `[512,519,504,534,474,594]`. Start Q from the literal
retained-width-four kernel

```
K4(225) = 2*225*516^2 + 2*515^2 + 3 = 120345653.
```

This trajectory is defined through both candidate horizons 239 and 240.
Its exterior matching-prefix length changes as follows:

| Time | Number of initial pairs equal to S |
| ---: | ---: |
| 0 | 0 |
| 35 | 1 |
| 67 | 2 |
| 103 | 3 |
| 122 | 4 |
| 154 through 159 | 5 |
| 160 | 4 |
| 179 | 3 |
| 193 | 2 |
| 218 | 1 |
| 239 and 240 | 0 |

At time 154, the sixth pair is621 rather than594. At the loss at time 160,
the fifth pair becomes473 rather than474. The subsequent newly exposed
errors are likewise one unit. Thus these are five correct pairs of a
partial stationary prefix, not a complete S occurrence or stationary
block entry.

A second width-four source,

```
K4(147) = 78809717,
```

has five matching pairs at time162, four at 163, and two at the entry
horizons. It gives a separate exact instance of the same phenomenon.
Both complete event lists, all definedness checks, and final-word
checksums have been reproduced using independent big-integer reversal
and addition.

## Why early screening is insufficient

The exploration first screens all kernels for only 128 maps, then extends
at most eight strongest final-prefix survivors per width, plus three
specified controls in base 515. The larger bases deliberately include:

- Identity arithmetic multipliers: base 3843 (`L=1092`) and base 13971
  (`L=4410`).
- Short roots relative to the base: 17267 (`L=996`),17987 (`L=1090`),
  and29075 (`L=1240`).
- A long-root control: base 29475 (`L=13356`).

Together with base 515 this screens 112,119 kernels through the short
horizon and extends 114 selected trajectories. It is not a complete
return-graph computation in any new base.

One selected base 29075 trajectory, the width-three kernel `K3(1575)`,
first reaches one matching pair at time 102, two at 854, and three only
at 2428. Therefore early prefix length does not provide a permanent bound
on later prefix length. In base 515, K3(333) also loses and regains a third
pair before first attaining four at 197. Monotonicity and early
stabilization are both invalid proof shortcuts.

## A separate selection without early-prefix bias

To avoid relying on the short screening heuristic, a second experiment
selects 128 width-three and 128 width-four parameters uniformly without
replacement in each of five bases, using Python's fixed random seed
20261026. Every selected trajectory is run until its first undefined map
or through both graph horizons. This is 1,280 selected vertices, not a
complete census.

| Base | L | Selected vertices | Survive both horizons | Largest horizon prefix |
| ---: | ---: | ---: | ---: | ---: |
| 3843 | 1092 | 256 | 34 | 3 |
| 4307 | 1044 | 256 | 180 | 2 |
| 4595 | 1080 | 256 | 145 | 2 |
| 5651 | 1834 | 256 | 161 | 2 |
| 7587 | 1656 | 256 | 142 | 2 |

No selected trajectory matches five pairs at either prescribed horizon.
These negative samples neither prove a uniform bound nor establish
empty graphs in these bases. The short-screen selection likewise has no
five-pair horizon survivor.

The two stages perform 16,903,390,920 digit-addition columns in total,
including their short-screen work. Search scope was fixed and bounded;
it is intentionally not expanded to all kernels in these larger bases.

## Structural interpretation and next target

Every recorded decrease exposes one fewer matching pair and a one-unit
error. The already established
[stationary-buffer theorem](auxiliary-stationary-rays.md#8-a-robust-one-pair-loss-buffer)
explains why a known prefix cannot lose more than one pair in a map.
That theorem is an imported result, not a new claim of this exploration.
The signs and exact error magnitudes in the records are finite diagnostics.

The more useful next target is a phase-sensitive obstruction: explain
why a transient five-pair alignment may occur but be absent specifically
at times `2L+3-d` and `2L+4-d`. A proof based only on maximum alignment
at arbitrary times cannot establish the observed horizon bound. An
alternative is to derive a recurrence for the first unmatched pair and
the inward carries that governs the observed slow growth and erosion.
Such a recurrence must include those carries; the prefix length by
itself is not a deterministic state.

No full S entry, indefinitely defined auxiliary orbit, or ordinary
Lychrel construction is supplied here.

## Reproduction

The [C++ explorer](../scripts/explore_valthree_prefix_screen.cpp) performs
literal retained-width additions and records every change in matching
prefix length. The [Python driver](../scripts/explore_valthree_prefix_dynamics.py)
reproduces both selections, validates the saved record inventory, and
independently reconstructs four complete trajectories using integer
arithmetic, including both five-pair counterexamples and the delayed
base 29075 growth case.

The saved [screen records](../results/valthree_prefix_screen_records.txt),
[uniform-selection records](../results/valthree_prefix_horizon_samples.txt),
and [summary report](../results/valthree_prefix_dynamics_exploration.json)
retain event times, first mismatching pair values, undefined-map times,
both horizon lengths, final word checksums, exact work counts, and
SHA256 source bindings.

```
python3 -B scripts/explore_valthree_prefix_dynamics.py
python3 -B scripts/explore_valthree_prefix_dynamics.py --review-only
```

All files in this package are new. The preceding census and all inherited
research artifacts are preserved.
