# Base-122 recurrent exteriors, half-block stripping, and finite escape

## 1. Results and scope

This package studies the narrow center map F and its broad extension Fhat
from [the period-four construction](compatible-higher-periods.md). It proves:

* Every infinite narrow orbit starting at retained width at least eight
  has radial exterior P=(199,109,129,116) after one map.
* The half-block embedding T(C)=P[J(C)] intertwines a broad inner map
  with a narrow outer map. For each fixed finite C, T(C) survives forever
  under F if and only if C survives forever under Fhat.
* If C has finite broad lifetime L, every legal exterior realization of
  T(C) has narrow lifetime between L+1 and L+27.
* Every narrow center of retained width at most nine terminates within
  158 successful maps. This follows from a finite escape quotient and
  only 366 broad boundary sources; no width-nine census is needed.

These are finite, computer-assisted structural results. They do not
prove that all widths terminate or construct an infinite center orbit.
In particular, no ordinary Lychrel number is claimed here. An unclosed
carry path is used only as a necessary condition on a literal trajectory.

The notation T avoids confusing this embedding with the power 122^n;
the companion [center-search document](base122-center-search.md) calls
the same embedding M.

## 2. Exact maps and the half-block identity

Retain n digits, including leading zeros and the empty width-zero word.
Write B=122^n and R_n for reversal at exactly that width. Define

    h=c+R_n(c)+1-B,           z=h+R_n(h),
    Fhat(c,n)=(113B-1-z,n+1), domain 0<=h<B.

F has the identical output and the additional condition z>=B. The second
sum automatically satisfies 0<=z<2B. Put J_n(c)=B-1-c. Complementation
acts on a radial pair sum as s -> 242-s and on a literal center digit
as d -> 121-d.

The frozen carry state q=(a,d,e,f,k) represents

    h=c+R_n(c)+a-dB,  z=h+R_n(h)+e,
    G_q(c,n)=((k-f)B+z,n+1),
    0<=h<B, fB<=z<(f+1)B.

F=J G_q for q=(1,1,0,1,10). Fhat uses both
q=(1,1,0,f,9+f), f=0,1. The local G relation emits a pair sum t;
the corresponding autonomous F relation emits 242-t. The producer
uses the frozen local relation. The validator enumerates all sixteen
Boolean choices of inward carries directly.

Let

    P=(199,109,129,116), Q=242-P=(43,133,113,126), S=P Q,
    T(C)=P[J(C)].

Here P[C] means any legal exterior digit splits with the four given
opposite sums and the specified literal retained inner center C. Equality
of padded expressions specifies the exterior radially and the remaining
center literally; it does not prescribe the exterior digit splits.

Complete paths that consume P and emit P under the complemented map
give the following terminal states:

| Outer root | Complete terminal states |
| --- | --- |
| (1,1,0,0,9) | none |
| (1,1,0,1,10) | (0,0,1,0,111), (0,0,1,1,112) |

The two terminal states are exactly the broad phase-one map G1hat,
followed by complement. The frozen conjugacy is

    G1hat J = J G0hat,        Fhat=J G0hat.

Therefore, with the literal center C retained,

    F(T(C))=T(Fhat(C))                                  (1)

whenever Fhat(C) exists. Every outer map in (1) is narrow, including
when the inner second terminal carry is zero. Also

    T^2(C)=P[Q[C]]=S[C].                                (2)

The certificate stores every reachable layer, not merely the endpoints.
Independent literal-digit controls test both extreme exterior splits
for all 15,007 literal centers through width two (30,014 checks). Broad
domain counts are 1, 61, 7,503 at widths zero, one, two. These controls
check the implementation; the complete column identities and conjugacy
prove (1) at every width.

## 3. Why four correlated prefix layers matter

A labelled temporal arc (u,v,q) records a complete source radial prefix
u, output prefix v, and the inward carry state q after reading that
prefix. Start from the narrow root with both prefixes empty. At each
depth:

1. Extend every retained labelled arc with all 243 possible input sums
   and every legal local output and inward carry state.
2. Project onto temporal edges u -> v.
3. Keep every vertex admitting an infinite path: all cyclic components
   and every vertex reaching one.
4. Retain every carry-labelled arc whose two endpoints remain live.

Every actual infinite orbit survives this procedure at every depth for
which its source width has enough pairs. The converse is not assumed.
In particular, no middle closure is inferred from an exterior graph.

| Depth | Generated labelled arcs | Generated vertices | Live vertices | Retained labelled arcs |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 243 | 132 | 1 | 2 |
| 2 | 486 | 210 | 2 | 4 |
| 3 | 972 | 344 | 4 | 8 |
| 4 | 1944 | 596 | 8 | 16 |
| 5 | 3888 | 986 | 878 | 3352 |

The complete live sets through depth four are

    L1 = {(199)}
    L2 = {(199,49), (199,109)}
    L3 = {(199,49,7), (199,49,67),
          (199,109,129), (199,109,189)}
    L4 = {(199,49,7,56), (199,49,7,116),
          (199,49,67,178), (199,49,67,238),
          (199,109,129,55), (199,109,129,116),
          (199,109,189,177), (199,109,189,238)}.

At each of the first four depths, every retained arc targets the prefix
of P of that length. Thus every infinite narrow orbit of initial width
at least eight has initial prefix in L4 and prefix P at every positive
time. This is a one-map statement, independent of the initial width.

The fifth layer has a cyclic component of 105 vertices. Its larger
live set prevents inferring complete stationary padding from this
four-pair argument. In particular, P forcing does not establish S
forcing or rigidity at every further depth.

At depth one, 199 is the sole live vertex and has no other predecessor.
The dead-symbol maximum rank is six, attained at 198. The canonical
two-digit source with low-first digits (121,77), value 9515, has

    198 -> 200 -> 196 -> 205 -> 186 -> 224 -> 148

as its successive exterior sums and then fails. Thus seven successful
narrow maps force the initial outer pair 199, and that threshold is
sharp. This does not alone determine the next three pairs.

## 4. A finite escape quotient without enumerating 243^4 words

For a four-pair prefix outside L4, retain only its shortest prefix w
outside the corresponding Lj. All shorter prefixes of w are live.
The complete set of such minimal dead prefixes has

| Prefix length | States | Maximum outgoing path length |
| ---: | ---: | ---: |
| 1 | 242 | 6 |
| 2 | 241 | 14 |
| 3 | 482 | 21 |
| 4 | 964 | 27 |
| Total | 1929 | 27 |

For each state w, enumerate all local outputs from the original narrow
root while reading w, without constraining output symbols or the inner
terminal state. Truncate each resulting output to its first dead
prefix. Complete enumeration verifies that every output has a dead
prefix, so this operation is defined for every edge. The resulting
quotient has 2,658 distinct edges and is a directed acyclic graph.

An actual successful narrow map induces one of these edges. Truncation
discards inner information and may admit extra continuations, but it
cannot omit an actual one. Retained widths only increase, so each
subsequent quotient prefix still fits in the numeral. A sink has rank
zero; every other state's rank is one plus the largest successor rank.
Hence every successful map decreases the rank and there can be no more
than 27 maps from a source whose four-pair prefix is dead.

Rank 27 is attained by the following quotient states:

    (199,49,7,117), (199,49,67,239),
    (199,109,129,56), (199,109,189,178).

This is a sharp rank of the overapproximating graph, not a claim that a
literal center realizes a 27-map escaping path. The independent verifier
reconstructs the complete Cartesian state set, every carry endpoint,
every quotient edge, and every rank by reverse-topological sink removal.

If a width-at-least-eight source succeeds for 29 maps, both its initial
prefix and its time-one prefix must be live: a dead initial prefix
permits at most 27 maps, and a dead time-one prefix at most 28 in total.
An actual arc between these live prefixes is among the depth-four
retained arcs, so the time-one prefix is P. This finite statement is
the form used below; no infinite continuation is presumed.

## 5. Exact departure from P and the per-seed equivalence

Removing the output constraint from the four-column calculation gives
only two possible output prefixes from P:

    P, with terminal states (0,0,1,f,111+f), f=0,1;
    V=(199,109,129,115),
       with terminal states (0,1,1,f,112+f), f=0,1.

There are exactly these four full carry paths. The terminal families
have opposite first terminal carries and exhaust their possible values.
For T(C)=P[J(C)], the P branch closes precisely when Fhat(C) exists,
and then (1) gives the exact residual output.

Every padded source T(C) has its outer narrow domain defined, whether
or not the inner broad map exists. This can also be seen without a
middle argument: the outer input sum is 199, forcing first carry one;
the two outer first-sum digits have sum at least 154, forcing second
carry one. Thus when Fhat(C) fails, the narrow output exists and has
prefix V. The quotient rank of V is exactly 26.

Define lifetime as the number of successful maps before the next map
is undefined; the initial seed itself is not a successful map. If the
broad lifetime of C is finite and equal to L, apply (1) for its L
successful maps. There is then one additional outer narrow map to V,
followed by at most 26 further successes. Therefore

    L_Fhat(C)+1 <= L_F(T(C)) <= L_Fhat(C)+27.             (3)

No endpoint in (3) is claimed to be a sharp universal literal bound.
For the 366 boundary radial sources below the observed excess is
between 23 and 25, which does not justify replacing 27.

If the broad orbit is infinite, repeated (1) gives an infinite narrow
orbit from every legal T(C). If the broad orbit is finite, (3) makes
every such narrow orbit finite. Consequently

    T(C) persists under F iff C persists under Fhat.     (4)

This strengthens the earlier existence equivalence to each fixed
padded seed. It does not equate the two unpadded lifetimes and does
not make the one-step broad and padded-narrow domains equal.

## 6. Structural termination through narrow width nine

For fixed radial pairs and a middle digit, c+R_n(c) is independent of
the separate opposite digit splits. Hence the first broad domain and
the whole first output are also independent of those splits. It is
enough to test one canonical realization of each radial source.

An exhaustive literal-digit replay at widths zero through two gives:

| Broad width | Complete radial sources | Maximum successful maps |
| ---: | ---: | ---: |
| 0 | 1 | 4 |
| 1 | 122 | 73 |
| 2 | 243 | 130 |

Every source fails its next actual domain test. The certificate stores
each source, its lifetime, its failing retained center, its padded
narrow lifetime, and a full maximal-lifetime witness at each width.
The producer uses whole integers and retained reversal; the validator
uses independent low-to-high literal column additions.

A narrow width-eight seed either succeeds fewer than 29 times or has
time-one form T(D), where D has width one. Equations (3) and the table
bound its total lifetime by

    1 + 73 + 27 = 101.

At width nine, D has width two, giving

    1 + 130 + 27 = 158.

A narrower seed either fails before reaching width eight or reaches
it after 8-n successful maps, so its lifetime is at most 109-n. The
resulting certified bounds at widths zero through nine are

    (109,108,107,106,105,104,103,102,101,158).

These are convenient structural upper bounds; most are not exact
maximum lifetimes. More generally, a complete broad termination bound
B_r at width r gives narrow bound max(28, B_r+28) at width r+7, for
r>=1. The same argument uses one map to enter P, strips eight exterior
digits, and spends at most 27 maps after the inner broad orbit ends.

Conditionally, if infinite finite seeds exist, let w_hat and w_F be
the minimum broad and narrow initial widths. The boundary table gives
w_hat>=3. Narrow widths through nine terminate; one-step extraction
from a minimal infinite narrow seed yields a broad seed of width
w_F-7, whereas T adds eight digits to any infinite broad seed. Thus

    w_hat+7 <= w_F <= w_hat+8.

This conditional relation does not assert that either minimum exists.

## 7. Positive half-block returns and normalized cycle reduction

Since one Fhat map increases width by one and T adds eight digits,
a compatible positive k-half-block return edge has the form

    Fhat^(8k)(C)=T^k(D) radially, k>=1,              (5)

including the middle digit and checking every actual domain. The
source and normalized target have the same retained width. A finite
cycle of these edges, with possibly different positive k on each edge,
would yield infinite persistence: (1) allows each next finite segment
to be executed inside every accumulated padding layer. On a padded
source the broad and narrow maps agree, since the outer branch is
narrow. Repeating the cycle increases the padding exponent each time
while leaving a finite normalized center on the cycle. This proves
infinite survival of the initial finite source.

Padding each cycle vertex once converts a broad cycle into a narrow
cycle with the same k values. Conversely, a narrow cycle already is a
broad cycle. For a narrow cycle whose vertices are T(C_i), equivalence
(4) guarantees the broad inner trajectories indefinitely; cancellation
of the common exterior in (1) reduces it to a cycle of the form (5)
on the C_i.

An arbitrary narrow cycle can first be shifted forward one map.
Its vertices then have prefix P by Section 3. The return identities
are preserved because (1) commutes the extra map through each positive
padding power, and F equals Fhat on each cycle vertex. Stripping T
therefore produces a broad cycle on centers seven digits shorter than
the original vertices: shifting adds one digit and stripping removes
eight. This is a conditional reduction of the specified return-cycle
mechanism, not a classification of every possible infinite orbit.

The companion center-search package studies actual finite edges and
necessary modular restrictions. An edge alone is not a cycle. Neither
this exterior quotient nor a solver's unproved UNSAT response is used
to assert all-width exclusion of (5).

## 8. Failed approaches and retained limitations

Treating each stationary pair independently loses temporal and spatial
correlations. The stripped root sets at depths zero through four are

    {(1,1,0,1,10)},
    {(1,0,1,f,33+f): f=0,1},
    {(0,1,1,f,98+f): f=0,1},
    {(1,0,0,f,14+f): f=0,1},
    {(0,0,1,f,111+f): f=0,1}.

Single-row symbol graphs at depths zero through three have live sets
{199}, {49,109}, {129,189}, {55,116} and dead-rank maxima 6,7,7,6.
Nonstationary live symbols map immediately to the selected stationary
one. Iterating this argument proves only a three-map prefix-forcing
bound. Retaining full correlated prefixes strengthens it to one map.
These preliminary graph counts are exploratory observations; the
complete correlated certificate is the theorem premise.

A direct broad recurrent-prefix search grows rapidly. Its first layer
has 486 labelled arcs, 132 vertices, a 105-vertex cyclic component and
400 retained internal arcs. The second layer generates 97,200 labelled
arcs on 25,079 vertices, with cyclic component sizes 9,268 and 1 and
34,914 retained internal arcs. The third layer was interrupted before
completion. No third-layer result or all-depth extrapolation is claimed.

A full reachable four-pair graph from V, without shortening dead
prefixes, was stopped at 200,001 discovered vertices after 127,059
expansions and 256,180 edges. It was incomplete. The replacement
minimal-dead-prefix quotient is complete and much smaller, because
inner information is discarded once an earlier dead prefix is known.
The complete rank certificate, rather than the abandoned full search,
supports the lifetime bound.

The fifth correlated narrow layer also records an explicit barrier to
naive iteration: its 105-vertex cyclic component does not collapse to
a single selected fifth pair. None of these failed routes resolves
broad persistence at arbitrary width.

## 9. Reproduction and preservation

```sh
python3 scripts/certify_base122_recurrent_centers.py
python3 scripts/validate_base122_recurrent_centers.py
python3 -m unittest tests.test_base122_recurrent_centers -v
```

The certificate binds its source, validator, tests, derivation, frozen
local carry relation, and predecessor. The predecessor is
`results/boundary_checkpoint_verification.json`, SHA-256
`3015e952fde13693880779869aa6381cdb5f0268879d6986c647f6eff1a4a2bf`.
All 3,122 non-overview bindings are preserved. This package adds only
new files; no frozen source, certificate, report, or overview is edited.

The validator imports no new producer arithmetic. It uses independent
Boolean column enumeration, sink pruning for live vertices, per-vertex
reachability for cyclic components, reverse-topological quotient ranks,
and literal-digit center arithmetic. Mutation tests remove branches,
invent live vertices, alter ranks, corrupt a boundary failure, and
attempt stronger scope claims. This is an auditable finite mathematical
certificate, not a proof-assistant formalization.
