# Memory through endpoints and the arithmetic of pulse extinction

**English** · [简体中文](odd-pulse-memory-research-continuation.zh-CN.md) · [Topic index](topics.md)

## Abstract

This continuation extends the odd-base pulse analysis beyond its first
normalized boundary. Every legal path has an exact integer annotation
whose magnitude grows at most linearly with elapsed phase. The resulting
state bound is independent of the base. Before a boundary, a complete
three-state occupancy table classifies all extinction mechanisms. Explicit
qualifying controls show that the previously studied three-column A/D
criterion is not encountered by every nonempty tail. A separate elementary
CRT certificate shows that actual root membership cannot be replaced by
positivity and two critical points on some other carry cycle. Finally, the
remaining arithmetic is expressed as a signed base-four digit sum on an
orbit required to contain one of two small numerators. None of these
results establishes uniform extinction or an ordinary Lychrel number.

## 1. Setting and exact scopes

Keep the retained-width auxiliary map and isolated first-site pulse from
[the preceding scalar-memory paper](odd-pulse-scalar-research-paper.md).
The target bases are `b=2m+1>=51`, stationary-positive with exactly two
critical sites in the actual Q root orbit and `v2(b+5)=2`. Complement the
first critical site to A and number relative phases from that site.
At phase two the normalized outer seed is `(1,0,e,(m-1)/2)`.

The reference has first carries `(c,d)`, normalized value r, and successor
`(d,D,r')`. If i1<i2 are the absolute critical indices and L is the root
period, write `J=i2-i1-2=L/2-2` for the relative endpoint; its absolute
index is i2-2. The inner row can be deleted through this J, leaving the
outer row two possible outputs `C+beta*m`, beta in {0,1}. This exact
reduction is imported from the frozen pulse-memory theorem. Its seed is
a sound incoming superset; arbitrary root-to-seed equality is not assumed.

The relevant reductions have different scopes:

| Description | Exact meaning | Domain |
| --- | --- | --- |
| Scalar first-hit recurrence | Existence equivalence with legal raw paths | Through first outer boundary hit |
| Three-state occupancy atlas | Complete scalar transition table | Before that boundary |
| Lifted integer memory | Necessary identity on every actual raw path | Through endpoint events while reference deletion applies |
| Base-four cocycle | Necessary switch-free memory, and a formal reference digit sum | Through ordinary outer boundaries; formal full-cycle symmetry separately |

## 2. The new all-path memory bound

The stationary identities give `S=r+r'` and

    C-S=mK+epsilon,
    (K,epsilon)=(1-3d,1-2d)             at even phase,
    (K,epsilon)=(d-1,c+D-1)             at odd phase.

For an outer row let rho be its normalized pending value and let
`z=E-f` be its second-carry switch. The raw equation is

    rho+rho'=C+beta*m+(2m+2)z.

Annotate each actual path by odd integers s,h satisfying

    2rho=2r+s+h*m,  (s_2,h_2)=(1,-3).

Direct substitution proves the exact updates

    s'=-s+2epsilon+4z,
    h'=2K+2beta-h+4z.

Since |epsilon| and |z| are at most one, every path obeys

    |s_t|<=6t-11.

All paths at one phase share the same residue of s modulo four. Thus
there are at most `3t-5` possible memories. For each s the legal normalized
values, spaced by m in `[-1,2m+1]`, number at most three. Allowing all
first-carry pairs and low second carries yields the uniform bound

    number of normalized rows <= min(8(b+2),24(3t-5)).

This statement includes exceptional endpoints. It neither assumes nor
restores full independent carry fibers after a boundary. Without switches,
s is deterministic and the stronger bound is `|s_t|<=2t-3`.

As a consequence, an even-phase A reference satisfying

    21m/32<=r<=43m/64,  16(6t-11)<=m

forces extinction three columns later, even if earlier paths crossed
endpoints. The D version uses `2m-r`. The interval forces h to be -1 or 1
for every legal row and puts each s within the old sufficient criterion.
The [full proof](odd-pulse-lifted-memory.md) retains all rounding bounds.
A timely visit to this interval remains unproved.

## 3. All boundary-free extinction mechanisms

Before a boundary the scalar residue q is nonzero. Write the occupancies
as `L={q}`, `U={q+m}`, and `F={q,q+m}`. The smaller output C belongs only
to `[0,m-1]` or `[2m+1,3m]`. The four first-boundary thresholds are
`q-1,q,q+2m,q+2m+1`. Away from them define

    a: C<=q-2 in the low band,
    b: C>=q+1 in the low band,
    c: C<=q+2m-1 in the high band,
    d: C>=q+2m+2 in the high band.

The exact transition table is

| Occupancy | a | b | c | d |
| --- | --- | --- | --- | --- |
| F | L | F | F | U |
| L | L | F | U | empty |
| U | empty | L | F | U |

It follows by reducing each candidate level to `k+beta-h`, with
`k=-1,0,1,2` respectively. A first excursion from F to empty, avoiding
F and empty internally, has exactly `2^(n-1)` possible words of length
n>=2. This is an enumeration at any fixed length, not a bounded list
of all possible fatal words.

The distinction matters in actual qualifying controls. Base 1455 dies
at phase 18 via `dda`, without ever meeting the exact three-A/D criterion
while its tail is nonempty. The prime-family member k=5 dies at phase
83 via `acda` with the same absence. Across 44 distinct archived qualifying
controls the three-A/D condition appears in only six. Thus necessary
pre-extinction encounter with that single criterion is false. The
[atlas proof](odd-pulse-extinction-atlas.md) includes both complete raw
replays and the exact checks of all eligible phases.

## 4. Root arithmetic is an essential hypothesis

An explicit separate stationary cycle occurs at

    b=412316860271,
    N=2b+7=824633720549=821*1004425969.

For g=-2 the exact local orders are 820 and 35872356, giving a global
order 7353832980 and half power -1. Two parity characters force any
putative exponent for `g^e=3` to be simultaneously odd and even.
A power on the second CRT modulus excludes both 5 and $3/5$ from $H=\langle g\rangle$.

These short certificates prove that the actual Q root is positive with
zero critical sites, while a distinct legal cycle contains both critical
coordinates and avoids traps. On that distinct cycle the local pulse
reaches exceptional rho=b at phase 37. Positivity and two critical sites
on a different cycle therefore cannot replace actual root membership.
The [elementary proof](odd-pulse-root-orbit-obstruction.md) requires no
billions-column enumeration and no assumed primality of the CRT moduli.
It does not refute the intended two-critical root conjecture.

## 5. A more precise remaining arithmetic question

At even phases, in the absence of exceptional switches, put `u=s-2d`.
Then

    u_(t+2)-u_t=4*(2d_t-1),
    w_(t+2)=4w_t modN,
    d_t=floor(4w_t/N) mod2.

The memory is a signed parity-digit sum of the base-four expansion of
w/N. Ordinary outer boundary contacts do not invalidate this necessary
identity. With exceptional switches, the all-path correction is
`4*(z_(t+1)-z_t)`.

In the qualifying class the order L is 4 modulo eight. The K=<4> orbit
has antipodal half-shift; its digit word obeys `a_(j+L/4)=3-a_j`. Its
formal full-period signed sum is zero. This symmetry is a property of
the reference word and is not a continuation theorem for the actual tail.

Actual root membership supplies the additional constraint

    3/5 in H  iff  the K orbit of 3 contains exactly one of 5 or 10.

That orbit also avoids H, since 5 is absent from H. Connecting this
small-numerator condition to the occupancy labels and accumulated digit
sum is a concrete remaining task. The
[cocycle note](odd-pulse-root-arithmetic-cocycle.md) also derives an exact
necessary congruence at a first exceptional target. Neither a generic
expanding-map heuristic nor full-period zero drift proves the needed
extinction implication.

The [signed-root visit lemma](odd-pulse-root-visit-occupancy.md) makes this
constraint more concrete. Exactly one visit to the root coordinate
R=5/2 or its complement -R occurs at a relative phase `3<=t<=J-1`.
They are separated by L/2; excluding the first and last two positions
requires only six modular comparisons, each forcing N to divide a
nonzero integer at most 43, whereas N>=117. The 5 versus 10 alternative
fixes the parity of this guaranteed visit.

At +R the smaller output C is 3m-1 at even phases and m-2 at odd phases;
at -R it is respectively 1 and 2m+2. The exact occupancy table then shows
that an odd-phase signed-root visit cannot empty a nonempty tail in one
column. An even-phase visit kills only L at +R or U at -R, subject to
explicit non-boundary residue ranges. The visit is therefore guaranteed
inside the useful interval, but its incoming occupancy and residue still
need to be correlated with the critical seed. The boundary-free table
also requires separate treatment of any earlier outer boundary contact.

## 6. Verification and current conclusion

A new tagged two-row replay checks all-path memory on 184 distinct
parameters, 19,267 columns, and 314,276 raw-stack occurrences, including
482 exceptional raw edges. The largest base has 1090 bits. The atlas
reclassifies 14,679 archived columns and independently replays its two
counterexamples. Arithmetic checks verify the root-obstruction powers,
5,300 ordinary digit/carry states, 26 antipodal cycles, and two raw
cocycle controls. The [proof audit](odd-pulse-lift-atlas-audit.md) records
the decisive algebraic and scope checks.

The combined focused regression passed 14 tests. The preceding checkpoint
and its 2,018 non-overview bindings are retained; its earlier test suites
are inherited by byte identity. The bounded exploratory threshold scouts
also have an [immutable provenance archive](../results/odd_pulse_threshold_scout_archive/README.md),
including the unresolved n=77 case. None of those searches was rerun during
integration. Recheck the new test and file snapshot with

```sh
python3 -B scripts/check_lift_atlas_checkpoint.py
```

The remaining uniform theorem has not been proved. The state-space
reduction is stronger, the necessary hypotheses are sharper, and the
arithmetic target is now expressed in one specific base-four orbit.
Those changes guide the next proof attempt without converting finite
experiments or auxiliary carry identities into a Lychrel existence claim.
