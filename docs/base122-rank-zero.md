# A recurrent prefix region for base-122 rank-zero centers

## 1. Result and scope

Every infinite broad center orbit that starts in the exact residual image
language L, has U-padding rank zero, and has retained width at least eight
enters the following 404 prefix classes within twenty successful maps:

* One-pair prefixes with symbol in 121..147, 149..157, 160..177, 182..193,
  195..198, 200..207, or 210..233 (102 classes).
* Two-pair prefixes (158,s), 45<=s<=168 (124 classes).
* Two-pair prefixes (159,s), 47<=s<=169 (123 classes).
* Two-pair prefixes (199,s), 154<=s<=208 (55 classes).

It remains in this region thereafter. In this recurrent region there can
be at most seven consecutive narrow maps and at most ten consecutive
broad-only maps. Thus an infinite such orbit must use both branches
repeatedly: every eight-map window contains a broad-only map, and every
eleven-map window contains a narrow map. The seven-map narrow bound is
attained by an actual finite center trajectory.

These are necessary conditions on a hypothetical infinite center orbit.
The finite prefix graph has cycles, but no infinite actual center orbit
is constructed. No all-width termination or ordinary Lychrel existence
claim is made. The separate branch-run package studies each branch's
standalone obstructions; this package studies their combined transitions
and the smaller region in which an infinite rank-zero orbit must remain.

## 2. Frozen maps and reduction to rank zero

For retained width n, including leading zeros, write M=122^n and

    h=c+R_n(c)+1-M,
    Fhat(c,n)=(113M-1-h-R_n(h),n+1), 0<=h<M.

The narrow branch additionally requires h+R_n(h)>=M and has leading
output digit 111. The complementary defined branch requires
h+R_n(h)<M and has leading output digit 112. Call the latter broad-only.
The branch labels in the certificate are one for narrow and zero for
broad-only; an undefined map has neither label.

The [padding-rank theorem](base122-padding-rank.md) defines

    P=(199,109,129,116), U(C)=P[J(C)],
    nu(C)=max{r>=0: C has prefix U^r},

where J complements all retained digits. Every actual Fhat output lies
in L, L is forward invariant, and nu cannot increase on L. Moreover,
if X belongs to L and Fhat(X)=U(Y), then X=U(Z), Z belongs to L, and
Fhat(Z)=Y. The exact central boundary is part of that frozen theorem.

Consequently a hypothetical infinite broad orbit has eventually constant
rank r. Stripping those r layers at each sufficiently late time gives
an actual infinite rank-zero broad orbit in L. This is a conditional
reduction, not a bound on when the original rank stabilizes. Branches
of the stripped orbit must not be confused with branches of the padded
one: conditional padding maps defined inner broad steps to outer narrow
steps. The mixing conclusion in Section 1 concerns the rank-zero orbit.
An initially shorter infinite rank-zero orbit eventually reaches width
eight because every successful map increases width by one.

## 3. A finite prefix partition

The frozen [narrow quotient](base122-recurrent-centers.md) has live
prefix sets A_j at depths j=1..4. Their sizes are 1,2,4,8. A minimal
dead prefix w has length j, its length-j prefix lies outside A_j, and
its shorter prefixes are live. There are 1,929 such words. They form
a prefix-free family: an actual source cannot have two of them.

Intersects with L are computed using the exact frozen inverse recognizer
from its residual frontier

    I_9={(alpha,beta,a,c,9+alpha-beta): all four entries are bits}.

A source prefix can occur in an L word only if its resulting inverse
frontier is nonempty. This is a necessary prefix condition; acceptance
of an entire finite center additionally requires central closure.
Exactly 492 minimal dead prefixes have nonempty frontiers.

Among the eight depth-four live narrow heads, only P has a nonempty
L frontier. The other seven are

    (199,49,7,56), (199,49,7,116),
    (199,49,67,178), (199,49,67,238),
    (199,109,129,55),
    (199,109,189,177), (199,109,189,238).

Thus any actual L source of width at least eight and rank zero has
exactly one of the 492 compatible minimal dead prefixes. Its next
actual defined output also lies in L and has rank zero, so it has
such a prefix as well. These two facts justify a finite exterior
quotient without assuming that every accepted prefix has an infinite
completion.

The narrow subgraph on these 492 classes has 549 distinct edges and
is acyclic, with maximum rank 26. The only maximum-rank prefix is
(199,109,129,115). This preliminary observation motivates adding the
other branch; it is not the new recurrent-region conclusion by itself.

## 4. Complete local transitions and adaptive refinement

A forward carry state is q=(a,d,e,f,p). For source pair sum s and
inward bits A,D,E,F, compute

    u=s+a-122A, v=s+D-122d,
    low=u+v+e-122E, high=u+v+F-122f.

Require all four quantities to be digits. The complemented map emits
pair sum 242-low-p and continues in state (A,D,E,F,high). The outside
root is (1,1,0,f,9+f), with f=0 or f=1 selecting the two branches.
These are complete local column identities, including the pending
outer output digit. All sixteen choices of inward carries are retained.

For each source class and branch, process its entire class word. Discard
paths whose source or output prefix has empty L frontier. If the output
already determines a class, record an edge with its complete source
prefix, output prefix and terminal carry state. Otherwise extend by
one source pair, enumerate all 243 sums and all legal local carries,
and repeat. No arbitrary central carries are asserted realizable.

The first, coarse graph closes after just two adaptive expansions:
source (138) under branch zero can emit (199), which needs one more
pair to identify its output class. The coarse graph has 492 vertices,
2,034 carry-labelled endpoints, 725 distinct branch-labelled edges,
and one cyclic strongly connected component of size 159. Its recurrent
narrow-only subgraph already has maximum path length seven.

However, this quotient permits broad-only cycles: first symbols 158 and
159 retain too little information about the next coordinate. The
coarse graph and its cyclic branch-zero subgraphs are retained in the
certificate as the failed coarse description, not treated as actual
center cycles.

Refine just classes (158) and (159) to their L-compatible two-pair
extensions. Each has 124 extensions. Replacing two classes by 248
therefore gives 738 classes. No other source class is split. Six
adaptive paths now require one extra pair:

* Two paths from source (138), branch zero, emit (199).
* Two paths from source (219), branch one, emit (159).
* Two paths from source (219), branch one, emit (158).

Every extension closes immediately after that extra pair. All source
and output prefixes processed have length at most four. At width eight
or larger the required source pairs exist, including the fourth pair;
finite central acceptance is deliberately not inferred from the paths.

## 5. The complete combined graph

| Quantity | Coarse quotient | Refined quotient |
| --- | ---: | ---: |
| Prefix classes | 492 | 738 |
| Carry-labelled endpoints | 2,034 | 3,510 |
| Distinct branch-labelled edges | 725 | 1,247 |
| Adaptive expansions | 2 | 6 |
| Cyclic strongly connected components | 1 | 1 |
| Vertices in the cyclic component | 159 | 404 |
| Vertices with an infinite projected path | 474 | 720 |
| Maximum first-entry time on infinite projected paths | 20 | 20 |
| Maximum narrow run, entire graph | 26 | 26 |
| Maximum narrow run, cyclic component | 7 | 7 |
| Maximum broad-only run, cyclic component | cyclic | 10 |

The unique 404-vertex cyclic component consists exactly of the classes
in Section 1. In particular the compatible class (159,46) is outside
it. The component has 827 internal branch-labelled edges: 527 broad-only
and 300 narrow. It is a necessary recurrent region, not a proof that
any of its cycles closes an actual finite center.

The graph has 720 vertices from which an infinite graph path exists.
The remaining eighteen cannot occur on an infinite projected orbit.
Outside the unique cyclic component the surviving graph is acyclic.
Assign rank zero to component vertices and recursively assign one plus
the largest successor rank to every surviving exterior vertex. The
maximum is twenty. An infinite path therefore enters the component
within twenty transitions. It cannot leave and later return, since
that would put the departed vertices in the same strongly connected
component; leaving forever would enter an acyclic region and terminate.

Within the component, each single-branch subgraph is acyclic. Longest
path ranks are seven for branch one and ten for branch zero. The bounds
therefore apply to every actual rank-zero orbit projected into it.
They are not conclusions drawn from finite simulations of selected seeds.

## 6. A sharp seven-narrow-map witness

The width-eight radial source

    (199,154,67,121), canonical c=31485955726213815,

belongs to L and has rank zero. Its first seven maps are narrow. The
source classes along these steps are

    (199,154), (198), (200), (196), (205), (187), (223), (150).

The next map, from the last listed state, exists and is broad-only.
Every class lies in the 404-state component. The full literal states are

    (31485955726213815,8)
    (5482736833969766365,9)
    (669001472366478002173,10)
    (81591764371350232059343,11)
    (9959951018556348163585960,12)
    (1213521345758901369679441558,13)
    (148441404555587611815375131266,14)
    (18014794872597099297037262468665,15)
    (2221349354239730148806125459901014,16).

The independent checker verifies every literal digit operation, exact
L acceptance with central closure, the class membership and both branch
domains. This finite witness proves sharpness of the seven-step bound;
it is not an infinite seed.

## 7. Independent reconstruction and limitations

The producer uses the frozen forward transition implementation and
inverse carry enumerator. The checker uses the distinct frozen Boolean
forward-column implementation and inverse literal-high-digit enumerator.
It reconstructs the old small narrow prefix quotient, both new adaptive
graphs, every labelled endpoint and image frontier, all cyclic components,
every entry rank and every branch rank. Producer SCCs use Kosaraju;
the checker uses per-vertex reachability and independent sink pruning.
The adaptive exploration uses a stack in the producer and a queue in
the checker, with exact equality of the final finite relations.

Both implementations share the mathematical local identities, the
prefix classification convention and canonical ordering. The old huge
DFA/census and full repository regression are not rerun. All theorem
premises and code paths used here are explicitly file-bound.

```sh
python3 scripts/certify_base122_rank_zero.py
python3 scripts/validate_base122_rank_zero.py
python3 -m unittest tests.test_base122_rank_zero -v
```

The frozen predecessor is `results/ancestry_checkpoint_verification.json`,
SHA-256 `0d8aa378323b3cd5f47762c8a2a0854c0653da2178a663cf9d7feb7c6ea40aed`.
All 3,292 non-overview bindings are preserved. The finite recurrent
region remains compatible with mixed-branch infinite paths at the
prefix level. Further progress requires a stronger cross-coordinate
invariant or exact finite-center obstruction; these graph cycles alone
supply neither infinite persistence nor a new Lychrel number.
