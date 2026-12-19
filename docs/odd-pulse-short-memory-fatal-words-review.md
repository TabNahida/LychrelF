# Independent review of short-memory fatal words and the four-column region

## Verdict and review scope

The [short-memory package](odd-pulse-short-memory-fatal-words.md) passes
independent mathematical and targeted implementation review. No blocking
finding was identified. Its clearance induction, explicit four-column
extension, time-dependent memory budget, interval size bound, and
conditional encounter statement have the stated scopes. None supplies
a proof that every qualifying short orbit actually encounters a fatal
word, and the source correctly leaves that global step open.

This reviewer did not author the reviewed package. The reviewer read
the proof, its companion, the saved report, and the relevant frozen
memory, reference-decoding, and raw-column identities. The following
read-only controls were performed:

* All twelve source hashes in the saved report matched the current files.
* `limiting_controls()` regenerated the 64 exact open cylinders and
  matched the saved result, including the 24 fatal cylinders.
* `size_and_obstruction_controls()` matched its saved five interval-size
  cases and five time-budget cases.
* All four saved raw witness edges were checked directly from their
  digit sum and difference equations and digit bounds, without
  regenerating a frontier search.
* The saved sixteen clearance windows, comprising eighty reference
  states, were checked again for the exact rational margins, reference
  perturbations, matching cells, and transferred clearance inequalities.

The full raw extension and clearance sweeps were not rerun. Their saved
counts remain source-bound evidence from the author's companion; this
review does not represent those counts as a fresh independent replay.
No historical suite, broad base scan, original file, or saved report was
modified. Only this new review document is written.

## 1. The clearance induction retains every boundary possibility

At an incoming phase j, the exact normalized value divided by m is

    rho/m=u_j+h/2+s/(2m),  h odd.

The boundary values -1,0,2m,2m+1 differ from the limiting boundaries
0 and 2 by at most 1/m. Therefore the strict guard
`dist(u_j,(1/2)Z)>(S+2j+2)/(2m)` exceeds both the allowed memory
perturbation and the boundary allowance. A height outside the stated
G-cell cannot become legal; an allowed value cannot land at any of
the four boundaries. This checks the induction's initial step without
assuming a full carry fiber or any particular earlier history.

For an edge, the temporary zero-switch quantities satisfy

    s*=-s+2epsilon,  h*=2K+2beta-h,
    (y-rho)/m=u_(j+1)+(s_star+m*h_star)/(2m),

where s_star=s* and h_star=h*. Since `|s*|<=S+2j+2`, a boundary
pre-exchange difference would put u_(j+1) within
`(S+2j+4)/(2m)` of a half-integer. The guard at j+1 is exactly
strong enough to exclude that possibility. Any legal difference is
then strictly interior, the endpoint exchange is trivial, and the
exact normalized law forces z=0. This proves both the increment-two
memory bound and the subset transition.

The proof eliminates a necessary overapproximation. It does not need
every retained formal height edge to have a raw lift. The use of the
actual phase parity in K is understood throughout; the later explicit
fatal-region calculation specializes to an even start.

## 2. The reference-transfer error is accounted for at every column

For an ordinary reference away from the half-grid, d equals floor(u).
The excluded point u=1 is the only possible interface ambiguity in
that identification. The frozen decoder confirms the four ordinary
carry classes on either side. The recurrence's error coefficient
`-c-D+2d` has absolute value at most two. Starting from v_0=u_0,
the induction therefore gives

    E_(j+1)<=2E_j+2/m,
    E_j<=2(2^j-1)/m.

The source's stronger limiting guard subtracts exactly this error
and leaves the strict guard used in Section 1. Hence the argument
does not silently extrapolate a fixed geometric margin to long
words. Its exponential error allowance is explicit.

The 64 intervals of length 1/32 partition all open depth-four
cylinders. Exact affine endpoint propagation, rather than a midpoint
test alone, verifies their cell itineraries. The fatal indices merge
to the eight displayed ranges, with total length 24/32=3/4 in the
u-domain of length two. Internal dyadic boundaries still require
the separate clearance premise, as the source states. The example
`1 -> 1 -> 1 -> 0 -> 2` has occupancies
`{-1,1} -> {1} -> {-1} -> {3} -> empty`; it genuinely needs its
fourth column under this full-occupancy limiting calculation.

## 3. The direct fourth-column extension has no discarded escape

For the extension strip, independent substitution into the stationary
recurrence gives the three A references

    r1=2m-2r-c,  r2=4r+2c-2m,  r3=6m-8r-4c.

The strip endpoints and m>=9S+24 put r1,r2 strictly between m/2
and m and put r3 strictly between zero and m. For example their
respective convenient extreme bounds are

    (9m+S-4)/16 <= r1 <= (5m+S+8)/8,
    (3m-S-8)/4 <= r2 <= (7m-S+4)/8,
    (m+S-4)/4 <= r3 <= (m+S+8)/2.

The current first pair is (c,0), so the successor first low carry
is zero at each of these steps. Thus the listed A,A,A itinerary
and the four output formulae follow, subject to the stated usable
interior-reference premise.

The source-height exclusion is also uniform. For h>=3, subtracting
2m+1 from the smallest possible rho gives at least
`(3m-9S-24)/16>0`. For h<=-3, the largest rho is at most
`(-25m+15S-12)/32<-1`. The two remaining source values are
strictly interior. The displayed alpha and beta bounds then retain
only alpha after the first column and beta after the second.

The third column requires the seed congruence. Its gamma is even
because m=s=3 modulo four, and its lower bound is at least m+2.
Thus gamma+m is illegal, and gamma cannot equal the exceptional
value 2m+1. If gamma exceeds 2m it is at least 2m+2 and is illegal.
If gamma=2m it is an ordinary boundary and is retained. The fourth
column's larger difference satisfies

    (32r+16c+s-23m-8)/2 <= -2,

including that ordinary-boundary case. The smaller difference is
even lower. Consequently the proof never assumes that a boundary
row has free carries and never erases an exceptional exchange by
mistake. Complementation preserves the required oriented modulo-four
class and supplies the D/B version.

The saved wrong-congruence witness was verified literally. Its
normalized values are 518,506,105,-1,233 and its outputs are
1024,611,992,232. For each edge the recorded input, both reconstructed
digits, pending digit, and low digit satisfy their bounds and exact
equations. At the third edge the difference 887 exchanges to -1.
The initial memory -19 is one modulo four, so this witness correctly
demonstrates why an absolute memory bound alone is insufficient;
it is not a seed-reachable counterexample.

## 4. Time budgets, interval measure, and conditional counting

The cited all-history theorem gives

    F(t)=2t-3+4 floor((t-2)/3).

This is increasing for integer t>=2. At t=P-8, with P>=10,
its value is at least one and is strictly less than
`(10/3)P=5L/3`. Every four-column window beginning at t<=P-8
ends at or before P-4, strictly before `J-1=P-3`. The proposed
size shortcut is valid:

    N>=60L+105 implies m>=(15L)+24>9S_L+24.

The interval width in r is exactly `(9m-3S)/32`. Each inclusive
integer interval has at least its real width minus one integer
points, and the four components are disjoint. This proves

    |F4| >= (9m-3S)/8-4 = (9N-12S-209)/32.

The C interval lies below m+2; its neighboring antipodal component
starts above m+3 because the r upper endpoint is less than m. The
other gaps follow by reflection. Thus disjointness does not depend
on a sampled base. Four applications of interval inclusion-exclusion,
together with the frozen prime-factor estimate, give the stated unit
density error 4/sqrt(N).

Finally, antipodal symmetry makes the F4 indicator periodic with
half the K period. The first P/2 even-phase reference points therefore
contain exactly half the full-period hit count. Restricting starts
to P-8 removes P-6,P-4,P-2,P; the critical point at P and the
frozen A(-2) complement at P-2 lie outside F4. Hence only two hits
can be lost, giving the source's strict sufficient inequality
`(L/4)*U4/phi(N)>2B_I+2`. This is conditional counting, not a
proof that its inequality holds for every short orbit.

The modulus-17 comparison is correct: 3/17 lies strictly between
7/64 and 23/128, with positive margins 73/1088 and 7/2176.
Its reflected point is caught too. This concerns the larger limiting
region and does not invalidate the earlier avoidance result for the
smaller region.

## 5. Exact reviewed bindings

| Source | SHA-256 |
| --- | --- |
| docs/odd-pulse-short-memory-fatal-words.md | 2b1916e552035908ab0bbab419c498709e164ac4c28122031d7ce9722fb7650c |
| scripts/validate_odd_pulse_short_memory_fatal_words.py | 11e46d7c78ca759ee32987c2dbc837ef90b01a54fb5d5d4dc61040481fc86b96 |
| results/odd_pulse_short_memory_fatal_words.json | 699691cee8fa4d1ae71b61653e3cef117844335199bd5523c4c6b5c38e394904 |
| results/conductor_pulse_checkpoint_verification.json | 69ebc8ef9fbbc81bdea6cc2e8d95a8b7d7d2835eb2a73ff9a286c8b88e5c3bc6 |

All twelve inherited/source bindings carried by the reviewed report
were checked. The report retained the hash above after the read-only
controls. The remaining global encounter step is a mathematical gap
explicitly outside this package's proved conclusions.
