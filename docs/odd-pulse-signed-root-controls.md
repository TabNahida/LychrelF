# Targeted controls at the mandatory signed-root visit

## Purpose and scope

The [signed-root visit lemma](odd-pulse-root-visit-occupancy.md) proves
that the canonical critical-A reference visits exactly one of the Q root
R=5/2 or its complement -R at a relative phase v with

    3 <= v <= P-3,  P=L/2,  J=P-2.

This experiment asks what that mandatory visit contributes to a possible
extinction proof. It uses the 19 older qualifying controls and 26 archived
prime-power controls, with base 887 in both sets: 44 distinct bases.
There is no new range scan and no enumeration of enormous root words.

The actual archived pulse tail is already empty before the signed visit
in every one of these 44 controls. Later memory values are therefore
computed only as a formal reference cocycle. Restarting a raw row near
the visit is a new hypothetical local problem; it does not make that row
reachable from the original critical pulse seed.

The experiments also restart all legal outer rows near the five
odd-phase visits among the small controls. These are complete bounded
raw-window calculations, with exceptional edges retained. They do not
prove that a uniform window works for every base.

## 1. Locating the visit without a large orbit

For the small controls the archived root period L and critical-A index
j_A determine the two signed visits relative to the canonical A site:

    v_positive=(-j_A) modulo L,
    v_negative=(P-j_A) modulo L.

Choose the unique representative in (0,P). If the archived first critical
site was D, j_A is the other critical index; this is necessary because the
local pulse model has already complemented the first site to A.

For the prime-power family, the frozen prime-power logarithm lifting
computes j_A and L without materializing a root word. Every resulting
visit is independently checked by the direct modular identity

    3*(-2)^v = -10*sign modulo N,

where sign is +1 for R and -1 for its complement. The script verifies
3<=v<=P-3 and compares v with the archived extinction phase.

All 26 selected family visits are even. Except for k=1, their phases
are enormous compared with the recorded extinction times. For example,
k=5 has a negative-root visit at phase 480480925263498, whereas its
actual local tail emptied at phase 83. The script does not try to sum
the formal digit cocycle over that astronomical prefix. Its memory at
that visit is explicitly left uncomputed.

## 2. The 19 small controls

For the small bases only, the script advances the stationary reference
from relative phase two to J, using the independent pending recurrence

    p'=b*(1+d)-2p-1+c-2D,

with the unique successor allowed by the stationary class bounds.
Simultaneously it continues the formal no-switch memory

    s_2=1,
    s'=-s+2*(1-2d)           at even phase,
    s'=-s+2*(c+D-1)          at odd phase.

The corresponding formal residue is

    q=((2r+m+s)/2) modulo m.

This recurrence is a necessary identity for an actual path without
exceptional switches while such a path exists. Here it is continued
past the known empty layer as formal reference arithmetic only.
The report makes no assertion that a path with this memory survives.

| Base | Signed visit v | Sign | Actual extinction | Formal s at v |
| ---: | ---: | :---: | ---: | ---: |
| 887 | 90 | - | 29 | 9 |
| 1455 | 176 | - | 18 | -3 |
| 1983 | 158 | - | 18 | 17 |
| 2295 | 746 | + | 13 | 87 |
| 2447 | 354 | - | 12 | -15 |
| 2703 | 556 | + | 12 | 35 |
| 2823 | 292 | - | 12 | -3 |
| 3327 | 661 | + | 13 | -1 |
| 3495 | 174 | + | 13 | -49 |
| 4191 | 609 | - | 14 | 73 |
| 4247 | 354 | - | 14 | -23 |
| 4727 | 268 | - | 16 | -35 |
| 4911 | 381 | - | 33 | -39 |
| 5463 | 984 | + | 17 | 67 |
| 5847 | 735 | + | 25 | 67 |
| 5927 | 662 | - | 18 | -127 |
| 6015 | 294 | + | 21 | -17 |
| 7743 | 1030 | + | 20 | -89 |
| 10047 | 29 | + | 14 | -9 |

The closest visit is still fifteen phases after extinction, at base
10047. Thus these actual trajectories supply no surviving root-visit
frontier whose occupancy could be inspected directly. Any attempt to
infer that occupancy from the formal cocycle alone would silently
replace a necessary condition with an existence assertion.

## 3. Formal-residue restarts

For each small control and radius h in

    0,1,2,4,8,16,32,64,

set start=max(2,v-h) and stop=min(J,v+h+1). At start take every legal
raw row with normalized value q or q+m, where q is the formal residue
there. When q=0 only the strictly interior value m is retained. All
first carries, low second carries, and legal high-carry fibers are
included. These are hypothetical full incoming occupancies, not
reconstructed actual pulse prefixes.

The independent sum/difference raw-column solver processes every column
under the proved alphabet {C,C+m}. After an outer boundary it continues
the complete raw relation, rather than a scalar approximation. The report
stores every layer count, first ordinary or exceptional contact, terminal
phase, and final-frontier digest.

The one-column root window (h=0) survives in every control. Starting one
phase earlier (h=1) kills all fourteen even-visit controls by v+1. The
five odd-visit controls all survive radii one, two, and four. Bases 3327,
4191, and 5847 also survive radius eight. All nineteen formal-residue
restarts are empty within the radius-sixteen windows.

These facts are conditional local calculations. The larger window changes
its incoming phase and recomputes the formal source residue; it is not
merely a longer continuation of the smaller-window frontier. No universal
radius-sixteen theorem or historical reachability is inferred.

## 4. Why the even visit gives a two-column test

The one-column root table alone omits useful predecessor information.
At an even positive-root visit the preceding reference is C with r=m-1,
and the two smaller constants are exactly

    C_(v-1)=0,  C_v=3m-1.

For incoming F at v-1 with nonzero residue q>=3, the exact atlas labels
are a then d: the first column leaves L with residue m-q, and the next
column kills it. Since F contains both singleton occupancies, the same
conclusion holds for any subset of F and any raw carries represented by
those normalized values.

There are two genuine exceptional cases. If q=1, the first column has
difference -1 and reaches rho=b. If q=2, the first column gives residue
m-2 and the root column reaches exceptional rho=-1. These branches must
not be erased. Complementation gives constants 3m,1 and labels d,a;
the exceptional incoming residues become m-1 and m-2 respectively.

For all fourteen even small controls the formal restart residue lies in
the killing range. The script separately propagates both exceptional
residues with the complete raw relation. The q=2 branch, or its complement,
becomes empty by v+2 in these controls; the q=1 branch can last longer.
For example at base 887 the complemented edge residue m-1=442 remains
nonempty through phase 99 and first empties at phase 100, exactly J.
This shows why a proof cannot replace the
raw exceptional cases by the generic two-column extinction table.

No correlation between the actual incoming residue and these exceptional
values has been proved here. The current all-path memory bound allows
previous switches, and the formal no-switch value is not a substitute
for that pathwise analysis.

## 5. Unrestricted incoming raw rows at odd visits

The five odd visits require a larger local calculation. At v-1 the
script starts every legal raw row `(a,d,e,f,p)`, with four carry bits and
0<=p<b. There are exactly 16b such rows. They are partitioned by their
initial normalized value into:

* the strict interior values 1 through 2m-1;
* the four boundary values -1,0,2m,b.

Each component is propagated independently until it is empty or reaches
min(J,v+64), a cap of 65 processed columns from v-1. Their later frontiers
can overlap. The report therefore stores component counts separately
and does not add them as if they remained disjoint. The complete union
is empty exactly when both propagated components are empty.

All five complete unions become empty before the cap and before J:

| Base | Visit v | Initial rows at v-1 | Union extinction phase | Processed columns |
| ---: | ---: | ---: | ---: | ---: |
| 3327 | 661 | 53,232 | 692 | 32 |
| 4191 | 609 | 67,056 | 635 | 27 |
| 4911 | 381 | 78,576 | 398 | 18 |
| 5847 | 735 | 93,552 | 763 | 29 |
| 10047 | 29 | 160,752 | 61 | 33 |

At base 10047 the interior component still has sixteen legal rows at
phase 60, after 32 columns from its hypothetical source at phase 28;
it empties at phase 61. Thus these unrestricted incoming rows cannot
be uniformly dismissed by a one-column or very short root test. This
surviving local component is not a surviving actual pulse: the archived
critical-seed tail had already emptied at phase 14.

The two source components together have 7,246,534 raw-row occurrences
across these five controls, counting components separately if they
later overlap. This is not a count of distinct paths or union states.

This calculation asks whether an arbitrary legal incoming outer row can
survive the chosen local word. It is stronger than restricting the source
to the formal residue, and it includes every source boundary state. It
still does not assert that any of these rows comes from the critical seed.
The saved result records the two component terminal phases and the exact
union extinction phase, when established before the cap. No finite cap
is reported as extinction.

## 6. Verification and limitations

The new report binds its producer, frozen small and family trace inputs,
prime-power arithmetic, independent raw-column solver, and scope notes.
All saved signed locations satisfy their modular root identity. Every
raw-window layer is generated by the independent solver; no normalized
quotient is continued beyond its stated scope. The 19 small formal
reference traces have canonical digests, and the enormous family
reference prefixes are explicitly not enumerated.

```sh
python3 -B scripts/analyze_odd_pulse_signed_root_controls.py
```

The script supports `--output PATH` for a separate replay. The selected
unrestricted raw windows can take longer than the arithmetic location
checks; their parameter list and 65-column cap are fixed and explicit.
No older suite, complete 100-million-base range scan, or full large-family
root word is rerun by this command.

The main diagnostic is the separation of three questions: the guaranteed
location of the signed visit; a formal memory value there; and existence
of a raw path from the original pulse seed. The first is available
uniformly, the second was computed only for bounded small controls, and
the third is absent at every selected visit because the actual tail has
already died. A root-window proof must control hypothetical survivors
with the correct complete raw constraints.
