# Temporal prefix returns in compatible bases 122 and 26

## 1. Results and limits

Let Q(c,n)=(s+R_n(s)+1,n+1), where s=c+R_n(c)<b^n and reversal
retains exactly n digits. A radial prefix consists of opposite digit
sums, read outside inward. In base 122 write

    A=(119,126,111,141,82,77,88,66,109,146,72,96,171,144,75,91,60).

This is the selected critical head in the frozen
[head-basin theorem](base122-head-basin.md). The following are new
all-width implications for actual Q trajectories:

* If a successful two-map segment has the same first 50 radial pairs
  at both endpoints, every phase in that segment carries A.
* If a successful three-map segment has the same first 36 radial pairs
  at both endpoints, every phase in that segment carries A.

The initial state must have the indicated number of pairs. These are
finite segment statements, with every Q domain required. They impose
no upper bound on the remaining center width and no periodicity
assumption on that center.

Consequently, after an actual departure from A, the first 50 pairs
cannot return after two maps, and the first 36 cannot return after
three maps, whenever those pairs and maps exist. Moreover, if every
fixed radial coordinate of an infinite Q orbit eventually repeats
with common period two or three, its coordinatewise limit is actually
stationary and the orbit carries A eventually. By the frozen basin
and center conjugacy, existence of such an orbit implies raw-core
infinite persistence in base 122.

For contrast, base 26 has genuinely nonstationary temporal-period-two
necessary rays. Their existence does not supply a compatible finite
center. A finite center search along one spatial cycle produced no
growth returns in its declared bounds. No infinite finite Q seed,
ordinary Lychrel number, exclusion of all temporal periods, or
universal auxiliary termination is claimed.

The predecessor is `results/recurrence_checkpoint_verification.json`,
SHA-256 `03a54a053f2753ef27956b10c388971f9250686c4578aab99c2a013be6db6c36`.
All 1351 non-overview bindings remain unchanged.

## 2. Closing time while leaving the finite center free

For q=(a,d,e,f,k), inward carry bits A,D,E,F, and input symbol x, put

    u=x+a-bA,       v=x+D-bd,
    low=u+v+e-bE,   high=u+v+F-bf.

Require u,v,low,high in 0..b-1. The emitted symbol is low+k and the
inward state is (A,D,E,F,high). The exterior Q roots are
(0,0,1,0,0) and (0,0,1,1,1).

For temporal period p, a graph vertex is a tuple of p carry states.
An edge consumes a cyclic list of symbols x_0,...,x_(p-1): row j
must emit x_(j+1), with x_p=x_0. Its target is the tuple of all
inward carry states. Every tuple of exterior roots is a starting
vertex. The producer enumerates every reachable vertex and every
legal edge, without a cap in the three certified cases.

Any actual p-map segment whose endpoint radial prefixes of length R
agree gives a graph path of R edges. For each radial position, its
intermediate symbols and actual carries form one edge. The increasing
word widths cause no difficulty: the first R pairs exist throughout
because they already exist at the beginning. Finite center closure
has deliberately been omitted, so the converse is not asserted.

The complete graph sizes are:

| Base | p | Reachable vertices | Edges | Vertices with infinite continuation | Edges between them |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 122 | 2 | 6,139 | 6,172 | 24 | 25 |
| 122 | 3 | 7,639 | 7,640 | 24 | 25 |
| 26 | 2 | 516 | 604 | 42 | 48 |

Each vertex outside the infinite-continuation set has an exact
nonnegative maximum remaining path length. Sinks have rank zero;
other such vertices have rank one plus the maximum successor rank.
The saved ranks decrease along every edge among these vertices.
Every vertex in the complementary set has an edge within that set.
These two properties prove the partition exactly, without a temporal
search cutoff or an unverified SCC heuristic.

## 3. Finite forcing radii 50 and 36

At each of the first 17 spatial positions, augment a path by a Boolean
flag recording whether any temporal phase has differed from the
corresponding symbol of A. Enumerating all paths for those 17 positions
leaves the following complete layer:

| p | Final augmented states | States with a mismatching head | Maximum remaining rank of a mismatching state |
| ---: | ---: | ---: | ---: |
| 2 | 49 | 48 | 32 |
| 3 | 289 | 288 | 18 |

Every mismatching state has finite rank. A path with a mismatching
head can therefore have length at most 17+32=49 for p=2, or at most
17+18=35 for p=3. A path of length 50 or 36, respectively, must have
matched A in every temporal phase. Section 2 transfers this necessary
prefix implication to actual Q segments. The end phase equals the
initial prefix by hypothesis, so it also carries A.

The ranks are exact for the relaxed graph. The document does not
claim that the radii are minimal among actual finite Q trajectories;
a longest relaxed path need not close at a finite center.

After departure from A, the frozen no-return theorem prohibits A at
any later time. Thus a two- or three-step prefix return with the above
radius would contradict that theorem. A source that never carried A
is also subject to the same local return obstruction, without needing
the departure theorem.

## 4. Coordinatewise periodic limits collapse to the stationary grammar

In both base-122 graphs the sole live exterior root has carry one in
every temporal phase. Every live carry tuple is diagonal, and every
live edge has all its temporal symbols equal. The entire live graph
is a 24-edge cycle with one additional self-loop. Its cycle word is

    A B,       B=(122,119,125,113,137,90,61),

and the self-loop, situated just after A, has symbol 121. Therefore
all infinite necessary temporal-period-two or temporal-period-three
rays are stationary. Their common radial word consists of blocks

    A 121^k B,    k>=0,

possibly followed, after finitely many such blocks, by A 121^infinity.
All such necessary rays begin A. This is a description of infinite
carry paths, not a finite-source realization theorem.

Here "coordinatewise eventually periodic with period p" means that
for each fixed radial position i, s_(t+p,i)=s_(t,i) for all sufficiently
large t, with one common p in {2,3}; the threshold may depend on i.
For any fixed R, choose a time after every one of its R coordinates
has entered that regime. The resulting p-step segments give length-R
paths bearing the limiting p-phase prefixes. Finite branching yields
an infinite compatible carry path as R grows. Equivalently, any
nonlive choice has a finite continuation bound and cannot persist
through arbitrarily deep prefixes. The live graph forces equality of
all temporal phases at each coordinate and the stationary grammar.

For the raw-core consequence, a simpler finite argument suffices:
choose R=50 for p=2 or R=36 for p=3. All sufficiently late endpoints
then repeat their R-prefix, so Section 3 forces A at all sufficiently
late times. The frozen exact critical branch law makes the remaining
center follow F_crit forever, and its fixed leading digit reduces it
to F_raw with equivalent domains. The frozen converse embeds an
infinite raw-core seed into F_crit and then into Q with persistent A.
That converse establishes equivalence with infinite recurrence of A;
it does not establish a coordinatewise periodic limit for the embedded
orbit. Here coordinatewise eventual period two or three is only a
sufficient condition forcing that recurrence. Nothing here proves
that an arbitrary infinite Q orbit has a coordinatewise periodic limit.

## 5. A contrasting base-26 route and its current obstruction

The base-26 period-two graph has 42 live vertices and 48 live edges;
every live edge has unequal temporal symbols. Its two live roots are
the phase permutations of terminal carries (0,1). The first radial
phase symbols are (7,15), or their swap. The certificate includes an
explicit path from one such root into a spatial cycle and independently
checks every carry edge. This proves a nonstationary necessary ray.
It does not produce a finite center or a persistent orbit.

A useful exact center formulation comes from any paired carry state
q=(a,d,e,f,k). Starting with center c at width n and M=b^n, define

    h=c+R_n(c)+a-dM,
    z=h+R_n(h)+e,
    G_q(c,n)=((k-f)M+z,n+1),

on the two domains 0<=h<M and fM<=z<(f+1)M. In digit-array form,
add the center to its reverse with initial carry a and require final
carry d; reverse and add that normalized result with initial carry e
and require final carry f; append the high digit k. This derivation
retains both domain conditions.

One live base-26 spatial cycle, of 11 pairs, has phase words

    S0=(16,40,31,31,35,16,26,34,26,19,6),
    S1=(20,12,16,24,31,28,10,19,19,15,26),

and alternating boundary states

    q0=(0,0,0,1,13),       q1=(1,0,0,1,1).

It is reached from the root after the head pair words (7,6) and
(15,26), respectively. Its complete carry cycle returns to the same
boundary tuple. Reading it supplies the conditional transport from
S0 to S1 under G_q0, and back under G_q1, whenever the inner domain
holds. The center formulation suggested looking for a 22-map return
that adds S0 outside a center of unchanged residual width.

The [saved C++ scout](../scripts/compatible_base26_center_scout.cpp)
enumerates all 10,418,409 radial sources at widths 0 through 8. There
are no such one-block return edges. Numbers surviving all 22 maps at
widths 0 through 8 are 0,0,0,0,0,36,65,1800,3499. Thus domain survival
to the cap already occurs, but the selected spatial block is absent.
The [full bounded output](../results/compatible_base26_center_scout.jsonl)
retains every failure-time count. This is producer-only finite evidence;
no independent complete census and no all-width nonexistence claim is
made. The graph theorem does not depend on this scout.

A second attempted shortcut used the necessary two-map prefix
preimage operator T=Pre_q0 composed with Pre_q1 and the avoiding
layers C0={S0}, C_(j+1)=T(C_j) minus {S0}. Their first seven counts
were 1,12143,167991,969098,3427896,10433963,22803837. S0 belongs to
T(C2), and to later checked preimages. The odd-base permanent-departure
argument therefore does not transfer to this boundary tuple. The
exploration stopped with 114,708 allocated DAG nodes; it did not find
or assert an actual finite departure-and-return orbit.

For comparison, a separate complete ordinary Q census at base-26
initial widths 0 through 4 and cap 1024 has no survivors; exact maxima
are 34,77,89,142,196 successful maps. This used the frozen
`scripts/even_auxiliary_lifetime.cpp` engine. The absence of cap
survivors in those finite widths leaves wider sources unresolved.

## 6. Verification and failed higher-period extension

The independent validator imports no producer arithmetic. It derives
low carries by quotient and remainder, enumerates both high inward
carry bits, and reconstructs every outgoing edge of every saved
vertex. It checks all vertices are reachable, all expected targets
are present, every dead-rank recurrence, every live continuation,
all 17 augmented prefix layers, and the complete stationary grammar.
The base-26 infinite necessary ray is checked separately from any
finite center claim. These finite exact checks support the written
all-width arguments in Sections 2--4.

An exploratory period-four base-122 graph was stopped after 100,002
discovered vertices, 87,333 expanded vertices, and 99,987 recorded
edges, leaving 12,669 unexpanded vertices. It is incomplete and yields
no period-four conclusion. It used the same local product construction
with a check after each expanded vertex, hence the two-state overshoot
of the 100,000 target cap. No period above three is inferred from the
completed lower-period graphs.

Reproduce the certified graphs and checks:

```sh
python3 scripts/certify_compatible_temporal_heads.py
python3 scripts/validate_compatible_temporal_heads.py
python3 -m unittest tests.test_compatible_temporal_heads -v
```

Reproduce the bounded generalized-center scout:

```sh
g++ -O3 -std=c++17 scripts/compatible_base26_center_scout.cpp -o /tmp/compatible_base26_center_scout
/tmp/compatible_base26_center_scout 26 8 1 0 16,40,31,31,35,16,26,34,26,19,6
```

The [certificate](../results/compatible_temporal_heads_certificate.json.gz)
and [independent report](../results/compatible_temporal_heads_validation.json)
bind the new files and frozen prerequisites. Eight tests include
complete validation and rejection of missing edges, changed ranks,
false necessary-ray paths, altered forcing radii, omitted bad states,
and unsupported all-period or infinite-seed claims.
