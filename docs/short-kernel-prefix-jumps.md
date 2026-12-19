# Actual short kernels can gain two stationary pairs in one map

The time-uniform one-pair growth hypothesis is false even for the literal
short kernels in single-critical valuation-three bases. Two new exact
ancestry witnesses are:

| Base | Initial kernel | Source time and width | Exact prefix change | Prescribed graph horizons |
|---:|---|---|---|---|
| 147 | K4(105) = 4,621,453, retained width 4 | time 286, width 290 | 1 to 3 at time 287 | 83, 84 |
| 515 | K3(105) = 108,361, retained width 3 | time 263, width 266 | 1 to 3 at time 264 | 240, 241 |

Both jumps occur after the prescribed horizons. They do not cross the
critical repair cuts, which are 10 and 14 respectively, and they do not
produce a complete stationary block. Consequently they leave the previous
return-graph results intact.

## The common local mechanism

Let E be the number of initial radial pairs exactly equal to the periodic
stationary word S. Let M count initial pairs equal to S modulo
`m = (b-1)/2`. Both sources have E = 1 and M = 3. Their first three pairs
are

| Base | Actual source pairs | Stationary pairs | Summary of the remaining tail after those three pairs |
|---:|---|---|---|
| 147 | [144, 224, 136] | [144, 151, 136] | 100100 |
| 515 | [512, 776, 504] | [512, 519, 504] | 100100 |

In each case the normalized source is

```text
[b-3, b+4+m, b-11].
```

The exact spatial interface emits

```text
[b-3, b+4, b-11].
```

The first defect, at cut one, is the positive half-base repair value
from the [exact repair theorem](stationary-defect-repair-gate.md). The
following source pair is already correct and remains correct in the
output. Thus repairing a single existing defect produces a two-pair
increase in the exterior matching length.

The summary after the first defective pair is 011011 in both witnesses;
the stronger displayed summary 100100 is taken after all three supplied
pairs. These are different cuts. The full source and output words and
their ancestry are verified independently with retained-width integer
reversal and addition. The evidence establishes the same local mechanism
in two actual short-kernel orbits. A uniform local carry-family proof
belongs to the accompanying theoretical continuation; finite ancestry
in every base is not asserted here.

These witnesses also disprove the time-uniform candidate

```text
M <= E+1
```

for actual short kernels. The two qualifying counterexamples have
`M-E = 2`. Merely replacing arbitrary Q images by descendants of K3/K4
does not restore that proposed invariant.

## Why the earlier records missed the jumps

The frozen prefix exploration contains 839 growth events: 279 in its
114 selected trajectories and 560 in its 1,280 uniform selections. Every
one has size one. Reading those saved event lists requires no trajectory
recomputation. The new counterexamples lie beyond the earlier graph
horizons, so they are consistent with all of those finite records.

The bounded new experiment retains every parameter of each selected small
base. Each trajectory stops at its first undefined map or at the stated
cap. The choices are deliberate: bases 147 and 515 are the first two
qualifying single-critical valuation-three controls, while 5, 19, and 51
test the small-base, no-critical-phase, and two-critical-phase boundaries.
The latter three are scope controls and are not counted as qualifying
single-critical examples.

| Base | Root length L | Map cap | All initial kernels | Survive to cap | Maximum E | One-pair growth events | Two-pair growth events |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 8 | 64 | 3 | 0 | 2 | 0 | 1 |
| 19 | 3 | 24 | 17 | 7 | 1 | 4 | 0 |
| 51 | 36 | 144 | 49 | 5 | 2 | 43 | 0 |
| 147 | 42 | 336 | 145 | 35 | 3 | 103 | 1 |
| 515 | 120 | 480 | 513 | 45 | 5 | 1,177 | 1 |

The parameter sets use the frozen kernel formulas:

```text
K3(T) = 2T(b+1)+1,                        T=1,3,...,b-2;
K4(T) = 2T(b+1)^2+(2-delta)b^2+3+delta,  T=1,3,...,b-4;
delta = 1 if T>(b-1)/2, and 0 otherwise.
```

Every leading zero is retained. The base-five size-two jump is the
initial map of K4(1), from E = 0 to E = 2. It reaches the first critical
cut without crossing it. No critical-cut crossing occurs anywhere in
these bounded runs.

The computation observes 92,460 states from 727 initial kernels and
performs 26,900,107 Q addition columns. It also evaluates the exact
single-defect repair criterion at 92,365 source states with an existing
defective pair, using 13,172,219 additional tail first-carry columns.
Every check agrees with whether the next exact prefix grows. All 1,270
observed prefix losses have size one, consistent with the proved buffer
theorem. No new larger-base sweep or inherited producer is run.

## The horizon qualifier still matters

There is exactly one state with M-E greater than one in the entire
bounded run for base 147, and exactly one for base 515. They are the two
sources displayed above. Hence the complete small-base runs establish
the following finite diagnostic:

> For all 145 base-147 kernels and all 513 base-515 kernels, every state
> reached through that kernel's prescribed later graph horizon has
> M-E at most one.

If a trajectory becomes undefined earlier, all its existing states are
included. The later horizons depend on initial width: 84 and 85 in base
147, and 240 and 241 in base 515, for widths four and three respectively.
The counterexample table states the horizons for its particular kernels.

This distinction makes a horizon-sensitive modular condition a more
plausible research target than a time-uniform condition. It is not a
proof for other bases, and it is not by itself an obstruction to reaching
the critical cut. The original horizon nonentry problem remains open in
the general family.

## Birth and duration diagnostics

The base-147 jump creates a three-pair interval at times 287 through 290,
lasting four states. The prefix then drops to two pairs at time 291,
one at 299, and zero at 321.

The base-515 jump creates a three-pair interval at times 264 through 270,
lasting seven states. It drops to two pairs at 271, one at 284, and zero
at 308. This trajectory eventually has its first undefined map at 432.

The complete base-515 run finds four five-pair episodes:

| Width-four parameter | Times with at least five matching pairs | Duration in states |
|---:|---|---:|
| 225 | 154 through 159 | 6 |
| 147 | 162 | 1 |
| 437 | 267 through 271 | 5 |
| 437 | 295 | 1 |

The last two are new post-horizon episodes of K4(437). Its two fifth-pair
births have full integer-verified source/output witnesses in the report.
There is no six-pair episode in this bounded run.

For context, the completed episode durations in base 515 are:

| Matching level | All episodes | End with an observed prefix loss | Minimum duration | Median duration | Maximum duration |
|---:|---:|---:|---:|---:|---:|
| 1 | 724 | 686 | 1 | 32 | 407 |
| 2 | 291 | 276 | 1 | 23 | 374 |
| 3 | 125 | 122 | 1 | 19 | 200 |
| 4 | 36 | 35 | 1 | 12 | 64 |
| 5 | 4 | 4 | 1 | 3 | 6 |

An episode at level j means E is at least j, so episodes at different
levels can overlap. Initial matching pairs count as present from time
zero. Episodes still present when the run reaches its cap or its next
map becomes undefined are excluded from the completed-duration statistics;
their stop reason is retained by the underlying trace results. These are
finite descriptive statistics. The decreasing maxima across levels do
not establish a lifetime bound or an invariant.

## Reproduction and retained evidence

The new files are:

- [C++ explorer](../scripts/explore_short_kernel_birth_jumps.cpp), with
  exact and modular prefix observations and the repair-gate check;
- [Python driver and independent reviewer](../scripts/explore_short_kernel_birth_jumps.py);
- [Complete bounded records](../results/short_kernel_birth_jumps_small_records.txt);
- [JSON report](../results/short_kernel_birth_jumps.json).

Run the new bounded experiment and checks with:

```sh
python3 -B scripts/explore_short_kernel_birth_jumps.py
```

To read the saved records and repeat only the independent integer checks:

```sh
python3 -B scripts/explore_short_kernel_birth_jumps.py --review-only
```

Ten complete trajectories are independently replayed from their literal
kernel values, covering every saved modular-gap or multi-pair-jump source
and all three parameters with five-pair episodes. Every event time,
failure time, final checksum, and addition-column count agrees. The
exceptional current/output words are retained in full. The independent
traces account for 870,893 Q addition columns, separate from the main
explorer totals. Source hashes bind both new implementations, the saved
records, the read-only frozen event files, and the imported exact repair
theorem.

All files in this package are new. No prior census, proof, checkpoint,
README, or experiment log is changed. No arbitrary-termination theorem,
unbounded-prefix construction, or ordinary Lychrel-number construction
is claimed.
