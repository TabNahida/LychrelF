# Independent review of selective extinction and its finite-width consequences

## 1. Verdict, reviewed versions, and evidence boundary

I independently reviewed the complete argument in
[the mantissa extinction theorem](odd-valuation-three-mantissa-extinction.md)
and its presentation in
[the selective research continuation](odd-valuation-three-selective-research-continuation.md).
I found no unresolved mathematical gap or unsupported scope extension
in the stated selected-family theorem or in its composition with the
finite-center and stationary-padding results. No source correction was
required. This note records the previously missing end-to-end review;
it does not retrospectively change the review status recorded when the
frozen checkpoint was created.

| Reviewed file | SHA-256 |
| --- | --- |
| docs/odd-valuation-three-mantissa-extinction.md | f21bd12b539bbf2847e3a08d3e905ab53db2641f0969c02b0e322f78f7d5c75b |
| docs/odd-valuation-three-selective-research-continuation.md | a29f86cef01ef39e2eabd3656c5bfe3eae5fe50073b262d25ea340370adee974 |
| results/odd_valuation_three_mantissa_extinction_certificate.json | 88d159f37a927ac424c46b88bd9ebba4014ac9b0b2f61ee5209f063b0d4d6852 |
| results/odd_valuation_three_mantissa_extinction_validation.json | d5ae91af27af7d625639e19dc1737b5bb3c35cf91933366bd951dedfbdfc79f9 |

The new companion verifies these bindings and every preserved binding
in `results/valuation_three_selective_checkpoint_verification.json`,
SHA-256 `cfaaf0cdcba8379a0cb61c042daca461ca140caa9c01930fa8e00b751b83a94f`.
It checks 2281 direct non-overview bindings across 2273 distinct paths.
It independently checks rational endpoint inequalities, the size induction,
the saved selected integers, and agreement of the two saved control
streams. No old producer, validator, complete raw product, full root
enumeration, or selection census is rerun. In particular, comparing
saved frontier hashes is not described as a new raw replay.

## 2. Qualification and what the selection actually says

The prime-support theorem applies to

    N=7021*2401^k=7^(4k+1)*17*59, k>=0.

Its odd-base restriction holds because `(4k+1)+1` is even. The exact
valuation-three condition holds because `7^4=1 modulo 32` and
`7021=13 modulo 32`. The imported order, positivity, and critical-site
proof therefore gives exactly one critical A site and
`L=696*7^(4k)`. These facts concern actual stationary root references,
not arbitrary local carry sequences.

Put q=3*4^t. The selection interval is
`179/1024<=q/N<=181/1024`. It contains at most one t: two possible
values of q would have ratio at least four, whereas its allowed ratio
is only 181/179. Also t>=5, since q<=768 for t<=4, but
`1024*768<179*7021<=179*N`.

Let u=floor(log_4 N) and M=N/4^u. The selected ratio forces
`3072/181<=N/4^t<=3072/179`. This interval lies inside (16,64),
so u=t+2. Dividing by sixteen gives exactly
`192/181<=M<=192/179`. Conversely this mantissa condition with
t=u-2 gives the integer predicate. Thus the logarithmic reformulation
does not lose an integer exponent or assume a floating-point rounding
rule. The computation uses exact integers.

## 3. The early segment is both before the root and inside the reduction domain

At the critical site, the coordinate is `(3N-3)/4`; at the next phase
it is `(N+3)/2`. These differ from the root `(N+5)/2`: the first
difference is `(N-13)/4>0` and the second is -1. For h>=2, use the
unreduced integer `A_h=-3*(-2)^(h-2)`. Up to j=2t+2 its magnitude
is at most q. A root visit would imply `N | (2A_h-5)`. This odd
integer is nonzero, and

    |2A_h-5|<=2q+5<=362N/1024+5<N

for N>=7021. This excludes every earlier root, not just the five
coordinates in the selected window.

The actual representatives at j through j+4 are

    N-q, 2q, N-4q, 8q-N, 3N-16q.

Their ranges divided by N are respectively
`[843,845]`, `[358,362]`, `[300,308]`, `[408,424]`, and `[176,208]`,
all divided by 1024. They lie strictly between zero and one, so no
additional reduction is hidden. The first lies above the root and
the remaining four lie below it. Consequently the first root return
is strictly after j+4. The argument would not have been complete if
it had checked only the final window and ignored a possible earlier
return.

Root avoidance alone does not establish inner-row deletion. I checked
the separate ordinary-state and normalized-digit conditions. Before
j, even phases have `w=N-z`, `3<=z<=q`, in class B, and
`r=2m+2-z`. The largest r is exactly `2m-1`, at z=3. Odd phases
have `w=6*4^v`, between 6 and q/2, in class C, with `r=w-2`.
All these r lie in `[1,2m-1]`. In the window the classes are B,D,D,D,C.
The D coordinates lie in `[(N+3)/4,(N-3)/2]`, and their normalized
values are w-3; the final C value is w-2 and its coordinate lies below
`(N-5)/4`. All required digit inequalities have positive margins at
N=7021 and nonnegative slopes thereafter, except the deliberate equality
`r_2=2m-1`. The companion verifies these unbounded linear margins.

There is only one critical site. Combining the preceding facts with
the exact P1 seed/reduction theorem therefore supplies the entire
interior segment from phase two through j+4, including the initial
high-bit fibers. No first-carry or endpoint branch of an inverse path
is discarded in selecting the stationary reference branch.

## 4. The sufficient band keeps all earlier legal histories

The new seed has `2rho=m-1=2(2m-1)+1-3m`, so the memory initialization
is `s_2=1,h_2=-3`. The separately proved all-history bound gives
`|s_j|<=6j-11=12t+1=S`. This is allowed to grow without bound.
The older S<=80 arithmetic repair is not used.

At j the reference is B. Local digit complementation gives the C
coordinate q and negates the memory and height. This is a symmetry
of the local raw relation and its two-symbol alphabet; it does not
require the complemented coordinate to lie in the same global root
coset. The sufficient C-band is therefore applicable provided

    22N+8S+122<=128q<=23N-4S+1, N>=36S+105.

Selection gives margin at least 3N/8 above 22N and below 23N.
It also gives `N>16*4^t`. At t=5 the latter exponential exceeds
`432t+141`; if that bound holds at t, multiplying it by four exceeds
the bound for t+1 by `1296t-9>0`. Hence the size condition holds for
every admissible t. Substitution in the two margin requirements leaves

    (44S-661)/8>0, (76S+323)/8>0,

because S>=61. The proof uses the memory of every legal earlier
history, including exceptional switches; it does not infer switch-free
behavior from the selected finite controls.

The four-column theorem kills every remaining outer path by j+4.
Exact inner-row deletion identifies this outer language with the full
two-row tail from its reset superset. Actual full-root predecessors
are contained in that superset, and the killing window is inside the
remaining root word. Thus the conclusion is the complete necessary
exclusion `Pre^2(P1)=empty`, without a terminal-center restriction.

## 5. Infinitude uses an irrational positive orbit, not a finite list

Write alpha=log_4(7021) and theta=log_4(2401). If theta=r/s were
rational, positivity allows positive integers r,s, giving
`7^(4s)=2^(2r)`, which contradicts unique factorization. For any
epsilon>0, the pigeonhole principle gives a positive integer q0 for
which `0<||q0*theta||<epsilon`. Write this distance as delta. The
positive multiples `0,q0,2q0,...,floor(1/delta)*q0` advance by delta
in one of the two circle directions. Their cyclic gaps are at most
delta. This is the explicit epsilon-net behind the density assertion;
a negative step does not require negative time indices.

For any starting tail K, translate this net by `alpha+K*theta`.
Choosing delta smaller than the width of a prescribed open interval
puts a point of that tail inside the interval. Taking K arbitrarily
large proves infinitely many visits. Apply this to the nonempty open
interval between `log_4(192/181)` and `log_4(192/179)`.
Every visit satisfies the closed integer selection predicate. Endpoints
need not be attained, and no rate, density estimate, or uniform bound
on the next selected exponent is needed.

The eight saved selections through 1000 are numerical controls, not
the infinitude proof. The companion checks each saved selected integer
and its unique t without repeating the census that excludes all other
integers through 1000. The statement that k=167 is the first selected
exponent remains supported by the frozen exact census and its separately
implemented reconstruction.

## 6. The prefix conclusion is unrestricted

The existing first-site theorem gives `Pre^2(P2)=empty` and
`Pre^3(P3)=empty`. With the new P1 result, every nonstationary
penultimate option in a four-edge chain into S is impossible: P1 and
P2 already forbid two of their incoming edges, while P3 forbids all
three. The interval classification is applied to the last two edges
of that complete chain. Therefore its penultimate word must be S.

At widths at least 2L, actual maps supply all four necessary prefix
edges. A first entry later than three contradicts the preceding
unrestricted statement. For a departure followed by a first recovery,
the same contradiction holds after padding its initial S vertex with
necessary self-edges when needed. These self-edges are used in the
necessary relation, so no finite-center realization of the padding
is being asserted. An avoiding-only extinction claim would not suffice
for this reasoning; the complete predecessor statements do.

## 7. Actual finite centers exclude every smaller width

Put M=2L-1. A width-M source has a middle digit z. Replacing it by
the synthetic pair sum 2z and reflecting both inward carry pairs
gives a complete necessary edge into its first width-2L image. This
does not assert that the synthetic source is a legal finite center.
The conditional entry bound from that first image leaves entry times
one through four from the original source, and the reflected four-edge
chain excludes a first entry at time four.

For horizons one and two, the first image belongs to necessary Pre(S),
using S's self-edge when it already equals S. The universal short-
boundary lemma excludes an actual width-M predecessor of this set.
At horizon three the reflected chain is X*->Y->Z->S. The word Z
has two predecessors, so P1 and P2 are excluded. If this is first
entry, Z is not S either; it must be P3. Every complete necessary
path into P3 has terminal first-carry parity `a_L+d_L=3m=1 modulo two`.
But the actual source Y has exactly 2L digits, so its empty center
requires `a_L=d_L`. This is a contradiction for every carry choice.

Thus every possible first-entry horizon from width M is excluded.
Every smaller defined trajectory must pass through width M before
it can contain L radial pairs, since each Q step increases retained
width by exactly one. It too cannot enter S. The minimum initial
width is 2L, attained simply by a legal digit split of S at time zero.
No realization of a merely necessary inverse prefix is used to assert
this minimum. With two critical sites, two odd lengths can have even
total parity, so the single-critical restriction is essential here.

## 8. Stripping and strong induction use defined actual maps

Choose a defined iterate of depth d>=1 from initial width n. We now
know n>=2L. Let j<=3 be its first S entry, including j=0. The no-
recovery conclusion ensures that the first outside S block persists
from j to the chosen iterate. The exact stationary padding formula
then identifies its literal residual center with an actual Q trajectory:
if an inner first addition overflowed, the final pair of that S block
would change by one, contrary to persistence.

The residual initial width is `n'=n+j-2L<=n-(2L-3)<n`; positivity
holds since L>=696. If d>=2, its selected residual iterate has depth
at least d-1. Strong induction on n gives
`n'>=2L+(2L-3)(d-2)`, and hence

    n>=2L+(2L-3)(d-1).

For d=1 this is precisely the minimum-width theorem. The argument
allows time zero, empty residual centers, and trajectories that later
become undefined. It needs no termination hypothesis or arbitrary-center
lifetime bound. A repeatable compatible cycle of positive S-block
returns would yield unbounded depth from one fixed initial width,
contradicting this bound; mixed block counts are covered as well.

## 9. Paper audit and verification scope

The paper's selected-family assertions agree with the theorem above.
Its general-memory section retains the reviewed hypotheses of a first
critical unit reference and a nonrepeating segment shorter than L. It
distinguishes sublinear exceptional correction from the unbounded formal
memory and does not infer extinction. Its terminal section distinguishes
the actual complete base-3507 survivor, the frozen complete fourth-row
frontier, and the unbounded local path whose root reachability is unknown.
The numerical counts and capacity gaps match their bound source reports.
These sections do not enlarge the selected-family theorem to all bases.

The companion compares the saved normalized and raw-projected streams
at 15192 frontiers, checks the recorded total 30376 raw row-columns,
and verifies the exact arithmetic of the four saved controls. It does
not regenerate these frontiers. The frozen reconstruction supplies the
complete eight-stack raw starts, all legal inverse choices, and the
four mutation rejections. The new review supplies the independent
mathematical composition, not a third implementation of that replay.

Run `python3 -B scripts/review_odd_valuation_three_mantissa_composition.py`.
Only its new report is written. The reviewed documents, their reports,
and all frozen non-overview files remain unchanged. This review is not
a proof-assistant formalization and establishes no ordinary Lychrel
construction or arbitrary auxiliary termination.
