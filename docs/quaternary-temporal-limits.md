# Temporal limits obstruct every bounded-head complementary Q embedding

## 1. Results and scope

Use retained-width base-four reversal R_m and the partial plateau map

    h=v+R_m(v)+1,
    P(v,m)=(h+R_m(h),m+1), provided h<4^m.

Leading zeros and the retained width are part of the state. For an
infinite P orbit, let s_(t,i) be the sum of its two digits at radial
depth i, numbered from zero at the outside. At each fixed depth this
pair exists for every sufficiently large t because the width grows
by one per map.

**Temporal-limit theorem.** Every indefinitely defined finite-seed P
orbit has an eventually constant symbol at each fixed radial depth.
Its coordinatewise limit is a stationary necessary carry ray accepted
by the three-state graph

    R --2--> E --1--> F,
    F --3--> F,       F --4--> R.                       (1)

Thus the limit consists of blocks `21 3^a 4`, a>=0, with either
infinitely many blocks or finitely many followed by `21 3^infinity`.
In particular, the limit cannot contain the consecutive pair `44`.
No temporal periodicity of the original orbit is assumed.

**Embedding obstruction.** No infinite P orbit has, at unbounded
selected times, a uniformly bounded radial head followed by an
unbounded block of radial fours. Consequently no infinite base-four
auxiliary Q orbit can be transported, after digit complementation,
into an infinite P orbit using uniformly bounded radial heads. This
includes aperiodic heads, bounded changes of head length, and an
embedding required only at infinitely many selected times.

The Q indices and P times in that statement must be unbounded. It is
not a claim about repeatedly encoding a single finite term. Unbounded
head lengths, different encodings, and ordinary reverse-and-add
existence remain outside the theorem. No infinite finite P seed is
constructed or excluded in general.

## 2. Complete local classes from the frozen periodic obstruction

The [earlier obstruction](quaternary-auxiliary-embedding-obstruction.md)
used five complete local carry classes to exclude periodic finite heads
around an all-twos center. The same local facts imply a stronger
nonperiodic result. We reconstruct them independently here.

For state q=(c,d,e,f,k), source pair sum s, and inward carry bits
c',d',e',f', put

    u=s+c-4c',       v=s+d'-4d,
    a=u+v+e-4e',     z=u+v+f'-4f.

Require every displayed digit to lie in 0..3. The output pair sum
is a+k and the inward state is (c',d',e',f',z). The exterior roots
are (1,0,0,0,0) and (1,0,0,1,1). These equations give the actual
paired-column relation at every time; dropping the finite center
constraints only adds possibilities.

| Class | Complete set of states |
| --- | --- |
| R | (1,0,0,0,0), (1,0,0,1,1) |
| T | (1,0,0,0,3) |
| B | (0,1,1,0,0), (0,1,1,1,1) |
| E | (0,0,1,0,1), (0,0,1,1,2) |
| F | (0,1,1,0,3) |

For each class, forget the carry choices and retain every input/output
symbol edge s->t. All 56 legal local edges yield exactly these relations:

| Class | Complete symbol relation |
| --- | --- |
| R | 0->{1,2}; 1->{1,3,4}; 2->{2,3}; 3->{3,4} |
| T | 0->{4,5}; 1->{6}; 3->{6} |
| B | 3->{0,1}; 4->{1,2}; 5->{0,1,3}; 6->{2,3} |
| E | 0->{2,3}; 1->{1,2,4}; 2->{3,4}; 3->{5} |
| F | 3->{3}; 4->{4,5}; 5->{3,6} |

Every strongly connected component is a singleton. The certificate
assigns an exact longest-path rank after deleting self-loops; every
remaining edge strictly decreases that rank. Therefore any infinite
temporal walk in one of these symbol graphs changes its symbol only
finitely many times and eventually remains on one self-loop. T and B
have no self-loops and admit no infinite temporal walk at all.

Retain the inward carry states of every self-loop. The complete table is

| Current class | Constant symbol | Next class |
| --- | ---: | --- |
| R | 1 | B |
| R | 2 | E |
| R | 3 | T |
| E | 1 | F |
| F | 3 | F |
| F | 4 | R |

For each row the set of all inward states is exactly the listed next
class, so the argument retains arbitrary choices that can depend on
time and on the unspecified interior.

## 3. Induction in depth without periodic time

Write q_(t,i) for the actual carry state at depth i in the map from
time t to time t+1. For depth zero, q_(t,0) is always in R. Thus the
outer symbols s_(t,0) follow an infinite walk in the R symbol graph.
They eventually equal some fixed symbol, by the finite graph argument
above. Every sufficiently late local edge is then a self-loop.

Suppose inductively that q_(t,i) belongs to one common class X for
every t beyond some finite time T_i. Increase T_i if needed so the
pair at depth i exists at both ends of every map. The sequence
s_(t,i) is an infinite walk in the complete symbol graph for X, and
therefore stabilizes to a self-loop symbol x_i. For every sufficiently
late t, the corresponding inward state q_(t,i+1) lies in the single
class specified by the self-loop table. This proves the induction
hypothesis at depth i+1.

Classes B and T cannot occur as that eventual class: at the next
depth they would require an infinite walk in an acyclic graph. Hence
R cannot stabilize on symbols one or three. Deleting those two
possibilities leaves exactly (1). This proves both coordinatewise
convergence and the stated grammar, for every finite depth and without
a bound on temporal period or source width.

The conclusion is necessary, not a realization theorem. Each admitted
infinite word does have a stationary necessary carry path: choose the
R root (1,0,0,1,1), the E state (0,0,1,0,1), and the sole F state
at the appropriate loop transitions. This constructs consistent
local columns on an infinite ray. It does not supply a finite center
or an infinite orbit starting from a finite integer.

There is also no claimed uniform stabilization time for all depths.
The time may depend on the depth and the orbit. Coordinatewise
stabilization therefore does not prove eventual stationarity of the
whole growing finite word, or termination of all finite P sources.

## 4. Arbitrary bounded heads cannot hide a growing block of fours

Suppose an infinite P orbit has states at distinct unbounded times
t_j whose radial words begin

    H_j (4)^(k_j),       length(H_j)=h_j<=L.

Assume k_j is unbounded. Choose a subsequence on which k_j tends to
infinity; its distinct times are still unbounded. Once k_j>=L+2,
both fixed positions L and L+1 lie inside the all-four block:

    h_j<=L<L+1<h_j+k_j.

The temporal-limit theorem says both positions have already stabilized
at all sufficiently large selected times. Their limiting symbols
would therefore be 4,4, contradicting (1).

This proof does not need a repeating head, a fixed head length, a
bound on the gaps between selected times, or embedding at every step.
It uses a single uniform upper bound L and two fixed spatial positions.
For the same reason, at each fixed radial position an infinite P orbit
can display the pair 44 only finitely many times.

## 5. Applying the obstruction to every infinite Q orbit

The [normalization theorem](quaternary-auxiliary-normalization.md)
proves that every infinite finite-seed base-four Q orbit eventually
has a finite normalized cycle. After one additional map its exact
literal cycle identity is

    Q^(2p)(Y)=1^p Y 1^p,       p>=1.                    (2)

The conditional padding identity `Q(1 X 1)=1 Q(X) 1` applies to
every defined inner step. Applying it at each residual phase r gives

    Q^(2pk+r)(Y)=1^(pk) Q^r(Y) 1^(pk),
    k>=0, 0<=r<2p.                                     (3)

Every inner step exists because the original Q orbit is infinite.
Thus the number of exterior radial pairs of sum two tends to infinity
along the whole orbit, not merely along one temporal subsequence.
This consequence does not require p=1.

Digit complement replaces each base-four digit d by 3-d. A pair sum
s becomes 6-s, so the growing radial twos in (3) become radial fours.
If unbounded Q iterates could occur as complementary centers behind
uniformly bounded radial heads at distinct unbounded times of an
infinite P orbit, Section 4 would give a contradiction.

This closes the bounded-head complementary route for every infinite
quaternary Q seed, including the asymmetric defect families. It
strengthens the frozen all-twos, periodic-head obstruction. It leaves
unbounded moving boundaries and other algebraic encodings open.

## 6. Computation, checks, and failed alternatives

The producer enumerates all four inward carry bits for every local
row. The independent validator instead obtains the two low carries
by quotient and remainder, enumerates only the two high carries,
and reconstructs every one of the 56 edges. It separately checks
reachability in each seven-symbol graph and verifies the strict ranks,
the complete loop-class table, the surviving three-class graph, and
the absence of 44. The all-depth and all-time implications are the
written inductions in Sections 3--5, not a proof-assistant formalization.

Complete finite prefix relations at radii one through five provide
additional controls. Each relation retains every terminal carry,
including paths without a finite center. Its graph has no nontrivial
strongly connected component; its self-loops agree exactly with finite
paths through the complete loop-class table. Producer and validator
compute longest non-self path lengths in opposite topological
directions and compare every edge through an exact digest. No finite
radius is extrapolated to prove coordinatewise convergence.

An attempted analogous shortcut for the normalized Q map fails: its
relaxed temporal prefix relations have nontrivial strongly connected
components, already including 043<->041 at radius three. These
necessary paths need not close at a finite center. Larger prefix
graphs alone do not classify genuine Q cycle periods; that remains
a separate problem. The present argument works because P has the
specific five-class structure above.

An independent mathematical review checked the nonperiodic depth
induction and the infinitely-often embedding corollary. In particular,
the proof distinguishes actual finite orbits from unclosed carry rays,
and uses (3) to cover every Q phase.

## 7. Reproduction and preservation

```sh
python3 scripts/certify_quaternary_temporal_limits.py
python3 scripts/validate_quaternary_temporal_limits.py
python3 -m unittest tests.test_quaternary_temporal_limits -v
```

Implementation: [quaternary_temporal_limits.py](../lychrelf/quaternary_temporal_limits.py).
Independent validator: [validate_quaternary_temporal_limits.py](../scripts/validate_quaternary_temporal_limits.py).
The predecessor is `results/rigidity_checkpoint_verification.json`,
SHA-256 `7b7c56b30e906365ada7fe64fa5b09a3396b37a4327a355915a6d30965230273`.
All 1,248 non-overview predecessor bindings remain unchanged. This
package adds new files and makes no ordinary Lychrel existence or
nonexistence claim.
