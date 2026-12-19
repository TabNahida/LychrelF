# Base-five critical growth: a delayed stripping obstruction

## 1. Result and scope

For retained-width base-five words define

    s=c+R_n(c),
    Q(c,n)=(s+R_n(s)+1,n+1), provided s<5^n.

Leading zeros are retained; every displayed width is part of the state.

Let S=(3,2,3,6,5,6,5,2) be the eight-pair stationary root word from the
[odd auxiliary classification](auxiliary-stationary-rays.md). The S-depth
of a finite word is the largest k for which its first 8k opposite digit
sums equal S repeated k times.

For every initial retained width n>=0 and every defined Q iterate, this
work proves the uniform bound

    S-depth(Q^t(C)) <= B(n),
    B(n)=1+max(0,floor((n-14)/2)).                         (1)

Consequently no directed cycle of exact stationary growth returns

    Q^(16q)(C)=S^q[C'],           q>=1,                    (2)

exists at any finite center width, even when a cycle mixes different q.
The sum of the q values along any growth path from width n is at most
B(n). The bound is deliberately loose; its purpose is to prove that
one fixed finite seed cannot acquire unbounded stationary padding.

The base-five case is critical: its stationary carry cycle contains
second-addition sums equal to b-1. The previous noncritical argument
cannot simply be applied. In fact the stronger bound n>=16k is false
here. Section 2 gives an actual fifteen-digit source that reaches one
S block. The replacement proof uses a complete finite prefix basin, a
strict rank away from S, and an exact finite central boundary closure.

This excludes the architecture in (2). It does not prove that every
base-five Q orbit terminates, exclude all other finite-center structures,
or establish an ordinary Lychrel number.

## 2. The old depth bound really fails

The frozen investigation already showed that backward S persistence can
fail. Its example began at width sixteen, so it did not disprove the
old source-width bound. The new complete boundary analysis gives the
stronger literal counterexample

| Successful maps | Integer value | Retained width | Outside pair sums |
| ---: | ---: | ---: | --- |
| 0 | 117209275 | 15 | 0,0,1,6,6,1,1 |
| 1 | 914886701 | 16 | 1,0,3,6,6,6,5,2 |
| 2 | 70551203053 | 17 | 3,2,3,6,7,8,5,2 |
| 3 | 1085861373077 | 18 | 3,2,3,6,5,6,5,2 |

All three Q maps are defined. The final word has S-depth one although
its initial width was fifteen. Its residual center is the value five
at retained width two. Thus the old implication

    Q^t(C) begins S^k, t>=2  =>  initial_width(C)>=16k

is false in base five. The source is covered by the complete boundary
closure below. No finite-survival experiment is being treated as an
infinite orbit.

## 3. The exact necessary relation on eight-pair prefixes

For a source of width at least sixteen, consider its first eight
opposite digit sums. A single Q map induces a necessary relation
between the source's and target's eight-pair prefixes. The relation
retains every legal carry path without assuming that an arbitrary
unfinished path has a compatible finite center.

A paired-column state is q=(a,d,e,f,p): the first-addition low and high
boundary carries are a,d, the second-addition carries are e,f, and p
is the pending high output digit caused by Q increasing the width.
For input pair sum x and inward carry bits A,D,E,F,

    u=x+a-5A,          v=x+D-5d,
    l=u+v+e-5E,        P=u+v+F-5f,
    y=l+p,            q'=(A,D,E,F,P).                    (3)

Require 0<=x<=8 and 0<=u,v,l,P<=4. The Q roots are

    (0,0,1,0,0),       (0,0,1,1,1).

Equation (3) enumerates every actual paired-column operation. It is
independent of the unspecified center and of the individual digit
split of each input pair sum. The producer inverts its low equation:

    2x=y-p-a-D-e+5(A+d+E).                               (4)

It tries all sixteen inward carry-bit quadruples, requires the right
side to be even, and checks all digit ranges. The independent validator
instead enumerates x=0,...,8 and performs both additions forwards.

Let Pre(W) be the complete set of input eight-pair words that can emit
W along such a Q-root path. Starting at {S}, repeatedly close under
Pre. The successive set sizes are

    1,100,368,908,1644,3644,5724,6733,7740,9420,9565,9565.

The last equality is checked by rebuilding every predecessor set, not
inferred from a search cutoff. Call the final set H. It is the exact
backward basin of S in this necessary prefix relation. It contains
9,565 of the 9^8 possible eight-pair words.

The graph has an edge U->V exactly when U belongs to Pre(V), for V in
H. Complete closure guarantees U also belongs to H. There are 12,922
edges. Each vertex has a path to S. The only directed cycle is the
self-loop S->S.

Removing that loop leaves a directed acyclic graph. Its longest-path
rank r is zero at S and satisfies

    r(U)=1+max{r(V): U->V},        U!=S.                  (5)

The rank decreases on every edge other than S->S. Its maximum is
fourteen. The vertex counts at ranks zero through fourteen are

    1,99,268,512,732,1218,1822,1071,468,900,1282,
    310,302,529,51.

The independent checker verifies every edge and every rank inequality,
as well as the recurrence (5). It also reconstructs all backward layers,
so neither missing predecessors nor unrelated extra vertices can be
hidden in the certificate.

## 4. Delayed persistence at arbitrary widths

Suppose a finite Q trajectory starts at width n>=16 and has an S prefix
at time t. Every earlier eight-pair prefix lies in H, because H is closed
under all necessary predecessors and each source in the interval has
width at least sixteen. These prefixes form a path in the certified
graph ending at S.

Let j be the first time in that interval at which S appears. Equation
(5) forces

    j<=r(initial_prefix)<=14.                            (6)

Moreover S has no outgoing edge to another vertex of H. Once the path
enters S, it stays S through time t. Equivalently, an actual trajectory
cannot leave S and later return to S while its widths are at least
sixteen. Leaving H would also prevent a later return, by backward
closure.

This is a delayed-persistence statement. It does not assert that S was
present at the initial time, and it does not assert that every necessary
graph edge can be realized by arbitrary finite centers.

## 5. Closing the short-width boundary exactly

A target of width sixteen comes from a source of width fifteen. After
seven paired columns, the source has one central digit x. If its state
is (a,d,e,f,p), the exact central closure is

    d,z=divmod(2x+a,5),
    f,l=divmod(2z+e,5),
    final target pair sum=l+p.                           (7)

For every target word in H, enumerate all paths emitting its first
seven symbols and all x=0,...,4, then require (7) to emit its final
symbol. This produces exactly 3,129 distinct radial source descriptions
at width fifteen. Their first Q outputs have 76 distinct prefixes in H.
Every listed source is also checked by literal arithmetic.

All possible digit splits of a radial source have the same first sum,
and hence the same future Q orbit. A canonical split therefore covers
every literal source represented by that radial description. The
independent validator reconstructs the entire source set from (3) and
(7); this is not a sample or a subset selected by a search heuristic.

Every one of these 3,129 orbits is replayed until its first actual Q
domain failure. The largest number of successful maps is twenty-three.
Exactly 240 sources encounter S, with 912 total S appearances across
their trajectories. No trajectory has S-depth greater than one.

It follows that every trajectory starting at any width n<=15 has
S-depth at most one at every defined time. If such a trajectory never
reaches width sixteen, it has no S block. Otherwise, if it ever reaches
S, its width-sixteen prefix must lie in H by Section 4's backward-closure
argument. Its preceding width-fifteen state is consequently one of the
complete boundary sources just checked. Its entire subsequent orbit
therefore has S-depth at most one.

Two unsuccessful approaches are resolved by these data. Closing under
preimages does not produce a basin with an empty short-width boundary:
there are 76 actual boundary output words. Also some boundary sources
do reach S, disproving the old width bound. The useful invariant is the
strict rank together with the bounded S-depth of every boundary orbit.

## 6. The all-width depth induction

We now prove (1) by strong induction on the initial width n. Section 5
handles every n<=15, for which B(n)=1.

Let n>=16, and consider an actual defined output Q^t(C) with positive
S-depth k. Let j be the first entry into S before this output. Section 4
gives j<=14, and every state from j through t retains the S prefix.
Write the literal center of Q^j(C) as c, at retained width

    n'=n+j-16 <= n-2.                                   (8)

The frozen [exact two-branch S padding identity](auxiliary-stationary-rays.md)
says that an inner first-addition overflow would increase the last
exterior pair from two to three. Since every outer output in this
interval still has prefix S, each corresponding inner Q map must be
defined. On that domain, stripping S transports the exact literal
center by Q. Thus

    strip_S(Q^t(C)) = Q^(t-j)(c).                       (9)

The right side has S-depth k-1. The induction hypothesis applies to
its strictly smaller initial width n'. Since B is nondecreasing,

    k-1 <= B(n') <= B(n-2).

For every integer n>=16, the definition in (1) gives

    1+B(n-2)=B(n).

Therefore k<=B(n). The case k=0 is immediate. This also covers t=0:
if the source already begins S, take j=0 and strip the existing block.
No limiting argument, exchange of quantifiers, or assumed infinite
center is used.

The number fourteen is essential to this descent: removing sixteen
outer digits after at most fourteen maps reduces the initial center
width by at least two. A rank bound of sixteen or more would not give
this induction.

## 7. Consequences for exact growth returns

Every edge in (2) has unchanged residual center width, since 16q Q maps
add exactly the 16q digits removed by q padding blocks. A finite path
with block counts q_1,...,q_r lifts through the exact conditional padding
identity to a literal trajectory whose endpoint begins
S^(q_1+...+q_r). The same statement holds for radial center codes because
the next Q map depends only on their radial data.

Applying (1) to the fixed initial center gives

    q_1+...+q_r <= B(initial_center_width).              (10)

A directed cycle could be repeated to violate (10), so no such cycle
exists at any finite width. This resolves the stationary-S growth-cycle
strategy in base five despite the failure of immediate backward
persistence and of the older sixteen-digits-per-block bound.

An arbitrary infinite Q trajectory need not acquire unbounded S-depth.
Such trajectories are outside the theorem. In particular, the graph H
is the backward basin of one specified prefix, not a classification of
all possible recurrent prefix behavior.

## 8. Reproduction and verification boundaries

The implementation, producer, independent validator, and tests are:

* [five_critical_growth.py](../lychrelf/five_critical_growth.py)
* [certify_five_critical_growth.py](../scripts/certify_five_critical_growth.py)
* [validate_five_critical_growth.py](../scripts/validate_five_critical_growth.py)
* [test_five_critical_growth.py](../tests/test_five_critical_growth.py)

Run from the repository root:

```sh
python3 scripts/certify_five_critical_growth.py
python3 scripts/validate_five_critical_growth.py
python3 -m unittest tests.test_five_critical_growth
```

The [compressed certificate](../results/five_critical_growth_certificate.json.gz)
contains every basin word and edge, the rank of every vertex, every
boundary source with its stopping time and S-appearance times, and the
literal counterexample. The
[validation report](../results/five_critical_growth_validation.json)
records independent reconstruction of the entire basin and boundary
source set and literal replay of every boundary orbit. The producer
uses integer reversal; the validator uses explicit digit arrays for
these trajectories and imports no producer arithmetic.

These finite checks establish all premises of the written induction.
They are not presented as a proof-assistant formalization of Sections
4-7. Tests deliberately remove a graph edge or boundary source, corrupt
ranks and stopping times, and alter unproved scope claims to ensure
those defects are rejected.

The frozen predecessor is `results/transport_checkpoint_verification.json`,
SHA-256 `26e9af7d4f08a2276aa75f7a023d6abef7d872e0b1493084646c12920d7d12d6`.
All 1,212 non-overview bindings are rehashed and preserved. Every file
in this package is new; frozen sources and proof documents remain
unchanged.
