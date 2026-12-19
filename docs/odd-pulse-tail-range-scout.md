# A broad finite search for pulse-tail obstructions

## Scope and result

This is an exploratory census of the exact local pulse-tail machine, with
independent raw replay of selected controls. The complete census has one
producer. It does not prove uniform tail extinction, the third normalized
reset, a fourth-entry exclusion, or any ordinary Lychrel assertion.

The parameters are every base

    b=55,63,71,...,99999999,

so b=2m+1, m=3 modulo four, and v2(b+5)=2. There are 12,499,994
parameters. The scan deliberately includes bases that are not
stationary-positive, and positive bases with no critical sites in their
root orbit. Starting the local critical-A seed at those parameters does
not claim that the seed is root-reachable.

The producer processed 359,356,505 columns. Its terminal statuses were:

| Status | Parameters |
| --- | ---: |
| Empty outer frontier | 12,499,972 |
| Next stationary reference target is an endpoint | 13 |
| Next stationary reference target is outside the four ordinary classes | 9 |
| Column cap reached | 0 |

The explicit cap was 10,000 processed columns per parameter. No full
root word is constructed during the census. Its longest observed tail
emptied at relative phase 124, at base 96,090,407. This finite maximum
is not a universal bound or an asymptotic estimate. Base 96,090,407
is not stationary-positive, so that record is not an extremal control
inside the intended two-critical class.

## Local state, reference and stopping rules

The initial boundary is relative phase two after a critical-A site. The
seed and exact deletion of the inner row are proved in
[the pulse-memory package](odd-pulse-memory.md). In the present notation:

    N=2b+7=4m+9,
    w_2=N-3,
    inner first carries=(0,0),
    projected outer rows=(1,0,e,(m-1)/2), e in {0,1}.

The stationary coordinate evolves by w'=-2w modulo N. The ordinary
reference first carries and normalized coordinate (c,d,r) are recovered
from w by these disjoint intervals:

| Coordinate range | (c,d,r) |
| --- | --- |
| 1 <= w <= m+1 | (1,0,w-2) |
| m+3 <= w <= 2m+3 | (1,1,w-3) |
| 2m+6 <= w <= 3m+6 | (0,0,w-2m-6) |
| 3m+8 <= w <= 4m+8 | (0,1,w-2m-7) |

A missing interval ends the local model with `reference_gap`. A target
r outside the strict interior 0<r<2m ends it with
`reference_endpoint`. These are model stopping conditions, not claims
that an ordinary reverse-and-add orbit terminates. No tail column is
processed after either stop. The recorded terminal phase is the
unprocessed target phase; an empty status records the processed phase
at which the frontier becomes empty.

For an interior target r', update the retained inner first carries by
A=d_* and D=(r'-a) modulo two, then permit either output

    C=(r'-a-D)/2+b*d_*,       y in {C,C+m}

for the outer inverse row. All normalized outer rows (a,d,e,rho) are
retained. Each transition enumerates the entire legal source fiber,
including the exceptional law rho'=tau_b(y-rho), where tau_b exchanges
-1 and b. It checks the raw first digits, second digits, pending digit,
and input-symbol bounds. This C++ implementation does not assume
absence of exceptional endpoints.

A further check is made at every nonempty boundary t: compute the
reference two phases ahead using 4w modulo N. If its first carries
are equal and its normalized coordinate is m, record t as a surviving
`first_target_boundary`. For a qualifying root with two critical sites,
this is precisely the obstruction of interest at J=i2-i1-2. For arbitrary
parameters it may refer to a critical site in a different reference
orbit. The check is deliberately made before processing another column;
becoming empty at J therefore counts as extinction at J, not survival.

## Four outer boundary values and the finite obstruction set

The census distinguishes ordinary outer boundary values 0 and b-1
from exceptional values -1 and b. It records the first contact with
any of the four, and separately the first exceptional contact. The
first-contact bit mask is:

    -1 -> 1,    0 -> 2,    b-1 -> 4,    b -> 8.

Before the first contact, the largest observed frontier has 16
projected rows. This observation is compatible with the scalar-memory
reduction, but the finite scan alone does not prove that bound.

There are 85 controls that touch an outer boundary. Their first values
are -1 in 13 controls, 0 in 20, b-1 in 21, and b in 31. Exactly 44
controls ever reach an exceptional value. There are 32 controls with a
nonempty frontier two phases before a subsequent critical site. Two
of those 32 have exceptional endpoints, and three have any outer
boundary contact. All 13 reference-endpoint stops are among the 32
survivors. None of the nine reference-gap stops touches an outer
boundary or is a target-boundary survivor.

The union of boundary contacts, target-boundary survivors, and
reference endpoint/gap stops consists of 123 distinct bases. The
producer saves every one, plus its 20 successive terminal-phase
records. Some controls belong to several categories; the category
counts must not be added as if they were disjoint.

Two failed stronger claims are useful:

* At base 55 the local tail reaches exceptional rho=b at relative
  phase six, survives a target boundary at phase ten, and empties at
  phase eleven. Thus boundary absence is false without the qualifying
  root-orbit condition.
* At base 223 the local tail survives the target boundary at phase
  thirteen and reaches a new reference endpoint at phase sixteen.
  Thus extinction before every next reference endpoint is also false
  without that condition.

Both bases are stationary-positive but have zero critical sites in
their actual root orbit. Stationary positivity alone is insufficient.
A stronger failed extension occurs at base 30,973,311: it is positive
with one critical root site (phase 653,415 in period 7,698,548), while
the local critical-A tail reaches exceptional -1 at phase 27 and
empties at phase 61. Thus positive critical-root membership without
the two-critical hypothesis does not justify endpoint absence.

## Independent checks and classification scope

The checker compiles the producer and requests full layer traces for
all 123 saved special controls, all successive delay records, and the
previously certified base-887 baseline. Their union is 141 bases.

For each trace it starts with the full eight-state two-row raw seed.
It determines reference successors from the stationary pending-digit
recurrence

    p'=b*(1+d)-2p-1+c-2D,

using the ordinary class bounds to select D. It then applies the
independent sum/difference raw-column implementation to both rows.
At every processed phase, the complete projected outer frontier must
match the C++ trace. This comparison checks all carry alternatives,
not just a single witness or a layer count. It separately verifies
reference coordinates, retained inner carries, boundary values and
phases, target-boundary detection, and terminal status.

All 141 selected controls passed complete raw replay, covering
133,572 raw-stack occurrences. Among the 123 special controls, the
independent root classifications are 92 positive bases with zero
critical sites, three positive bases with one critical site, and 28
nonpositive bases. There are no positive two-critical obstructions
among those saved controls. All 32 target-boundary survivors have
zero critical root sites. Nine focused tests passed, including
ordinary versus exceptional boundary controls and corrupt-trace
rejection.

Root classification is a separate calculation. Starting at (c,d,p)
=(0,0,1), the checker uses the same stationary pending recurrence until
it returns to that root or has no ordinary successor. A positive cycle
is classified by its complete set of phases with c=d and p=m. The
checker retains no full root word. This calculation does not use the
producer's modular-coordinate enumeration.

Only the possible obstruction controls need classification to assess
the finite scout: a parameter whose local frontier has already emptied
without touching a boundary or surviving J cannot be an obstruction
of these types. Classifying the 123 controls is not a census of all
positive or all two-critical bases in the whole range. The independent
checker also does not replay the other 12,499,853 parameter tails.
The machine-readable report states the exact classifications and
keeps `full_range_independently_replayed` and
`uniform_extinction_asserted` false.

The selected independent replays verify the implementation and the
individual controls. They do not turn the complete one-producer range
scan into a uniform theorem. A proof must still explain why qualifying
root membership rules out the observed exceptional mechanisms for
all bases.

## Arithmetic limits and reproduction

The C++ program rejects parameters outside [55,100000000]; trace mode
also requires b=7 modulo eight. It uses signed 64-bit integers. In this
range N<=200000007, 4w<800000028, legal rho is in [-1,b], and column
expressions are bounded by a small multiple of b. Even the worst-case
aggregate cap of 12,499,994 times 10,000 fits comfortably in 64 bits.
Thus neither coordinate products nor arithmetic counters approach the
signed 64-bit limit. No fixed-width claim is made for arbitrary bases.

```sh
g++ -O3 -std=c++17 scripts/scout_odd_pulse_tail_range.cpp -o /tmp/odd-pulse-range
/tmp/odd-pulse-range 100000000 > results/odd_pulse_tail_range_scout.json
python3 -B scripts/validate_odd_pulse_tail_range_controls.py
python3 -B -m unittest tests.test_odd_pulse_tail_range_controls -v
```

The compact census stores the complete terminal-phase histogram and
all special controls; it does not store millions of complete traces.
`--trace BASE` regenerates the complete local frontier sequence for a
selected parameter. The validation report hashes its source files,
census input, and frozen raw-arithmetic prerequisite. These hashes
record provenance, not a proof of the broad census or a formal proof
of the underlying mathematical reductions.
