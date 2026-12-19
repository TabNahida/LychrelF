# Independent review of the valuation-three local and memory theorems

## 1. Verdict and evidence boundary

I reviewed [the local-window theorem](odd-valuation-three-local-windows.md)
and [the parity-free memory window](odd-valuation-three-memory-window.md),
their source equations, their independent validators, and the saved
certificates and reports. I found no unresolved mathematical gap in
their stated conclusions. The local theorem proves the first-site P2
and P3 exclusions and the exact P1 seed/reduction. The supplement proves
the lifted memory and a sufficient four-column extinction window.
Neither proves uniform P1 extinction or a uniform higher-valuation
entry bound.

The new review companion verifies all source bindings, the saved local
frontiers and terminal shapes, the P1 high-bit fibers, and the universal
P3 local witness. It independently checks the four-column inequalities
by minimizing each affine expression before substituting unbounded
nonnegative parameters. It does not replay the complete affine product
construction: that computation was already independently reconstructed
by the author's separate checker. A written review, source binding,
local identity audit, and complete reconstruction are distinct forms
of evidence and are identified as such here.

## 2. Reset and the scope of the first critical site

Valuation three gives m=8t+1. The hypothesis b>=51 implies t>=3.
The boundary at i-3 is A with pending value t-1>=2, or its D
complement. It is an interior noncritical equal-carry state. The
changed-mode landmarks would require `(m-9)/8=m-1`, or the equivalent
complementary equation; they have no admissible solution. The boundary
is not the exterior root either. The interval theorem places the
length-three pulse's earliest changed output at column i-3, so the
entire prefix before this boundary is still S for every interval
length considered.

The frozen noncritical invariant is a local source-and-target-range
statement. Applying it on this prefix does not require the rest of
the cycle to remain noncritical. No critical endpoint has yet occurred,
and optional-loop coordinates do not occur on a stationary root cycle.
Reading S keeps the first inverse row unchanged and makes it emit the
alphabet T. Any next row reading T cannot be in changed mode at the
equal-carry boundary, so it must have read S all along. Induction through
arbitrary stack depth therefore forces every row to reset. Each
nonoutermost row emitted S on the preceding edge, forcing its incoming
second low carry to be 1-c; its current high carry remains free.
This establishes exactly the stated containing set of 2^(d+1) stacks.
There is no assertion that all of those stacks are globally reachable.

Complementation is used after the actual prefix reset has been
established in the reference's original orientation. It maps the raw
local relation and the reset boundary to the critical-A calculation;
it does not require the complemented exterior boundary to be a Q root.

## 3. Finite representation of an unbounded calculation

The certificate contains complete affine layers on integer t>=3,
including finite exceptional domains. The producer and reconstruction
checker use different column eliminations. The checker obtains the
first digits from

    u+v=y-p-e+bE, u-v=a-D+b(d-A).

It intersects every digit inequality with an exact integer interval and
merges domains without filling gaps. A possible odd affine slope raises
an error before division by two; the absence of such an error in these
four products means no parity subclasses have been silently discarded.
The 28 complete layers contain 1276 state/domain records. This is an
unbounded parameter computation, not a census of selected bases.

The P2 penultimate frontier has first-row rho=2m-10 and second-row
rho=2m-6. The first row's next inputs are only 10 and m+10; the
second pending digit is at least 2m-7, which exceeds both because
m-17>0. The P3 penultimate frontier has first-row rho=2m-1 and
second-row rho=(3m+5)/2. Its first-row inputs are 2 and m+2, below
the second pending digit by at least (m-1)/2. These terminal gaps
exclude every raw next edge and use no central closure.

The listed postcritical reference states and their complements avoid
the root through the required boundary. Thus the empty products occur
within the complete root word. At two critical sites, a spacing at most
seven would require N to divide one of 1,5,7,17,31,65,127. The size
and residue N>=109, N=13 modulo 32 exclude every case. A later length-
three interval first modifies column i2-3>=i1+5; P2 is already empty
on reaching that boundary. This confirms the indexing in the two-site
corollary without assuming a reset after an earlier pulse.

## 4. P1 seeds, exact deletion, and the retained middle row

The depth-two P1 seed has two normalized states and all eight raw
high-bit lifts. Its inner normalized row is (0,0,1,2m-1), matching
the initial state needed for the frozen deletion calculation. Its outer
first carries are (0,0), and the new proof correctly retains this
difference from valuation two.

For an interior target r', set `D=(r'-a) modulo two`. The stated
first-digit formulas

    u=(r'+a-D)/2+m*f, v=(r'-a+D)/2+m*f

are integral. With `1<=r'<=2m-1`, both lie in [0,2m], for either
f. The input `(r'-a-D)/2+b*d+m*f` lies in [0,4m]. The second digits
and pending values are legal for every compatible high-bit choice.
Choosing the next high bit to match the next requested output therefore
lifts every outer-row tail back into a two-row tail. This proves equality
for the reset superset, while actual root histories remain a subset.

The depth-three seed has six normalized states and 48 raw lifts. The
middle row is fixed only at this boundary and has rho=(m-1)/2, not
the stationary reference value 2m-1. The manuscript appropriately
does not delete it. The sixteen-edge universal two-row P3 survivor
is also correctly restricted to a local spatial witness.

## 5. Memory derivation and the four-column inequality

At the new P1 seed,

    2rho=m-1=2(2m-1)+1-3m.

So the new outer first carries do not change the initialization
`s_2=1,h_2=-3`. Substituting the raw normalized law into
`2rho=2r+s+h*m` gives the displayed updates including every switch
correction 4z. The bounds `|s_j|<=6j-11` and, without switches,
`|s_j|<=2j-3` follow by induction. Subtracting twice the reference
high carry gives the even-phase increment
`8d_j-4+4(z_(j+1)-z_j)` and the claimed residue modulo four.
No valuation-two root-order or antipodal-period hypothesis is needed.

For the parity-free window, the stronger lower endpoint
`(11m+S+8)/16` forces `gamma<=2m-1`, eliminating the exceptional
exchange to -1 by an inequality. The previous larger window instead
needed a parity exclusion. I independently checked the reference
itinerary A,A,A, the exclusion of all source odd heights except +/-1,
the strict interior ranges for alpha, beta, and gamma, and the final
upper difference at most -2. These establish emptiness of a necessary
normalized superset, allowing all outer first carries. No sufficiency
claim for that normalized superset is required.

Each affine margin can be minimized at a radial endpoint, a memory
endpoint, and c=0 or 1. Substituting S=1+u and m=9S+24+v then gives
a function of u,v>=0 with nonnegative coefficients; every required
strict margin has a positive constant. The new audit records these
26 minimized certificates. This independently covers real S and
unbounded m and does not rely on the 456 finite raw controls.

Raw digit complementation sends the output alphabet to its reflected
alphabet because `C_complement=3m-C`; it also sends rho to 2m-rho
and (s,h) to (-s,-h). Hence the D/B version is valid as a local
statement without assuming -1 belongs to an actual root subgroup.
The modular bands, their conservative integer-size lower bound, and
`N>=216j-291` after setting S=6j-11 all follow by direct substitution.
An actual usable band visit is still a separate unproved premise.

## 6. Verification and remaining obligations

Run `python3 scripts/review_odd_valuation_three_local_memory.py`.
It writes a new review report and does not modify the reviewed package
or inherited files. It checks the saved certificate and validator
bindings before examining their data. No new historical producer,
whole-root census, or general test suite is run.

The remaining first-site length-one branch, and the second-site
behavior after uncontrolled earlier history, are not settled by these
results. In particular, a finite local survivor is not a Lychrel seed,
and a sufficient fatal interval does not prove every reference orbit
visits that interval within its usable tail. The reviewed documents
maintain these distinctions.
