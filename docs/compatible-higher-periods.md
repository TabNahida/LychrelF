# Period four opens a new base-122 center route

## 1. Results and scope

Use the retained-width auxiliary map

    Q(c,n)=(h+R_n(h)+1,n+1),    h=c+R_n(c)<122^n.

A radial pair is the sum of opposite digits, read outside inward.
The preceding [period-two and period-three theorem](compatible-temporal-heads.md)
forces the selected seventeen-pair critical head A and stationary
necessary limits. Period four behaves differently.

The complete period-four carry graph has 10,764,699 vertices and
10,769,116 edges. Exactly 2,044 vertices admit an infinite spatial
continuation. Their complete graph has 2,065 edges, of which 2,036 have
unequal temporal phase labels. It contains primitive temporal-period-four
necessary rays. This is a positive necessary-prefix construction, not a
finite seed that survives infinitely many Q maps.

Two new all-width finite-segment implications hold:

* A successful four-map segment returning its first 67 radial pairs
  has one of exactly three seventeen-pair phase-head patterns:
  (A,A,A,A), (V,W,V,W), or (W,V,W,V).
* If that segment returns its first 231 pairs and its source does not
  carry A, its first 44 pairs follow one of exactly four explicit
  temporal rotations. Their boundary carries force the exact center
  maps in Section 6 on all four actual maps.

Here every Q domain must hold, and the initial source must have the
specified number of disjoint pairs. The remaining center has no width
bound. The four non-A necessary rays have an eight-pair spatial tail;
all of them are explicitly classified, not merely sampled.

Consequently an infinite actual Q orbit that is coordinatewise eventually
period four must eventually either carry A permanently, reducing to the
frozen raw core, or follow the four new 44-pair heads, reducing to one
explicit autonomous partial center map F. Infinite persistence of F is
unresolved. Conversely, any infinite F seed would give an actual Q orbit
with those cycling finite heads. It would not by itself establish
coordinatewise periodicity of the entire interior.

No ordinary reverse-and-add existence theorem, all-period classification,
finite-center realization of a necessary ray, or universal termination
claim is made.

## 2. Completing the temporal product without a width cutoff

For a carry state q=(a,d,e,f,k), inward bits A,D,E,F, and input pair x,
the exact paired columns are

    u=x+a-122A,               v=x+D-122d,
    low=u+v+e-122E,           high=u+v+F-122f,
    output=low+k,            next=(A,D,E,F,high).

All four displayed digits must lie in 0,...,121. The two exterior roots
are (0,0,1,0,0) and (0,0,1,1,1). A graph vertex is a tuple of four such
carry states. An edge consumes (x_0,x_1,x_2,x_3), with row j emitting
x_(j+1) and x_4=x_0. Every one of the sixteen root tuples is included.

Every actual four-map endpoint-prefix return gives a path in this
product: at each radial position take its four actual symbols and
carry states. The growing physical widths do not invalidate this
projection because every required pair exists initially. The arbitrary
finite center is omitted from the graph, so a graph path need not be
realizable by a finite center.

The C++ producer exhausts all reachable vertices and every outgoing
edge. It has no state cap. The independent checker enumerates all sixteen
inward-bit choices directly and checks the four literal digit inequalities;
it imports no producer arithmetic. Both graph engines use explicitly
shared canonical traversal, sink-deletion and serialization conventions.
Thus arithmetic is reconstructed independently, while graph algorithms
are not claimed to be algorithmically independent.

For every vertex outside the live set, the exact maximum remaining path
length is a nonnegative rank: sinks have rank zero, and each other rank
is one plus the maximum successor rank. Every successor of a dead vertex
is dead. Every live vertex has a live successor. Both engines check these
recurrences and continuation conditions. The largest dead rank in the
whole graph is 186.

The canonical temporary binary binds every state, edge and rank: two
64-bit counts, packed 64-bit states, edges consisting of two 32-bit
indices and one 64-bit phase word, then 32-bit ranks. A live rank is
4294967295. All fields are little-endian; the engines reject unsupported
host byte order. A carry state occupies eleven bits and a phase symbol
eight bits. The file has 301,482,260 bytes. The producer and independent
checker rebuild and compare its SHA-256 and complete compact summary.
The large arrays are temporary; the certificate retains the entire live
graph, all first seventeen reachable layers, and their terminal dead ranks.

This exact full-graph reconstruction, not a hash alone, verifies closure
and the rank partition. The proof is computer assisted and has not been
formalized in a proof assistant.

## 3. Uniform finite-prefix forcing

The global rank bound gives a useful statement for every R>=0. A product
path of length R+187 cannot be dead at depth R: a dead vertex has at most
186 edges remaining. Therefore its first R edges belong to the live
graph. Applied to actual endpoint-prefix returns, this gives a uniform
187-pair margin for transferring any finite live-graph restriction.

A sharper calculation at depth seventeen gives 7,361 reachable vertices.
Only three are live; the 7,358 dead vertices have maximum rank 49. A path
of length 17+49+1=67 must therefore be live at depth seventeen, hence live
at every earlier position. Enumerating the live paths of that length
gives exactly the three phase patterns stated in Section 1, where

    A=(119,126,111,141,82,77,88,66,109,146,72,96,171,144,75,91,60),
    V=(119,166,86,114,105,52,84,150,94,34,65,143,178,143,108,45,58),
    W=(119,206,140,159,196,193,152,104,124,136,78,53,157,157,139,186,206).

The radius is a sufficient bound for actual segments. No minimality
among finite-center realizations is claimed. Unlike periods two and
three, A alone cannot be forced from arbitrarily long necessary
period-four paths: the V,W branches have infinite continuations.
That observation does not assert an actual finite four-map return
avoiding A.

## 4. The complete live graph and the four non-A rays

There is just one live exterior root, with terminal second carry one
in all four temporal phases. The cyclic SCCs have the following sizes:

| Vertices | Internal edges | Number of components |
| ---: | ---: | ---: |
| 24 | 25 | 1 |
| 8 | 8 | 1 |
| 22 | 26 | 1 |
| 808 | 808 | 2 |

The other 374 live vertices are transient in the spatial direction.
The 24-vertex component contains the earlier stationary cycle and its
self-loop. The 22-vertex component is not assumed to be a simple cycle.
The certificate retains all live edges, including edges between SCCs;
the table alone is not the infinite-language description.

From either non-A depth-seventeen endpoint only 47 live vertices are
reachable. There is one binary branch and otherwise one outgoing edge
per reachable vertex. Exhausting every such path until first entry into
the eight-cycle gives exactly four root-to-cycle paths, each of length
44. They are the four temporal rotations of the following heads:

    H0=(119,166,86,114,105,52,84,150,94,34,65,143,178,143,108,45,58,68,64,61,74,124,176,141,119,200,216,197,153,162,139,114,165,195,108,97,121,72,130,123,104,163,113,126).
    H1=(119,206,140,159,196,193,152,104,124,136,78,53,157,157,139,186,206,131,22,8,29,33,115,149,158,155,105,100,95,146,117,144,196,113,122,169,194,145,41,20,92,171,189,116).
    H2=(119,166,86,114,105,52,84,150,94,34,65,143,178,143,108,45,58,68,64,61,74,124,176,165,129,141,157,169,149,118,163,160,73,135,108,97,121,72,130,123,104,163,113,126).
    H3=(119,206,140,159,196,193,152,104,124,136,78,53,157,157,139,186,206,131,22,8,29,33,115,198,104,56,112,168,151,172,200,160,104,53,122,169,194,145,41,20,92,171,189,116).

Their periodic tails are

    S0=S2=(199,109,129,116,43,133,113,126),
    S1=S3=(43,133,113,126,199,109,129,116).

Thus every infinite period-four necessary ray whose first head is not A
has phase words H_j S_j^infinity, up to one common cyclic temporal
rotation j->j+r. Exhaustive path enumeration proves both inclusion
and exhaustion. The boundary carry tuple is

    q0=q2=(1,1,0,1,10),
    q1=q3=(0,0,1,0,111),

and the eight-pair tail returns to this same tuple.

The tail alone has temporal period two. The full ray has primitive
period four: H0 and H2 already differ at zero-based pair 23, while H0
and H1 differ at pair 1. This explains how the new construction avoids
contradicting the complete period-two theorem: deleting the differing
heads would change its required exterior roots.

The certificate also displays a root-to-cycle ray with an 89-pair
prefix and an 808-pair spatial cycle. Its tail itself distinguishes
phases zero and two and therefore has primitive temporal period four.
These are necessary rays; neither construction closes a finite center.

## 5. Actual coordinatewise limits and exact center extraction

An infinite actual orbit is coordinatewise eventually period four if,
for each fixed radial position i, its symbol at times t and t+4 agrees
for all sufficiently large t. The threshold may depend on i.

Choose a time beyond the stabilization thresholds of the first 67
positions. Every later four-map segment then has equal endpoint
prefixes of length 67. Section 3 forces either permanent A or alternating
V,W in the first seventeen pairs. Since those seventeen coordinates
have one fixed four-phase pattern, the alternative cannot keep changing
at later times. Permanent A reduces to infinite raw-core persistence
by the frozen [basin and center theorem](base122-head-basin.md).

In the other alternative, choose a time after the first 231 coordinates
have stabilized. The global dead rank 186 implies that the first 44
carry edges of each actual four-map product are live, because
231=44+186+1. Section 4 therefore identifies its exact path, including
its boundary carry tuple, as one of the four H_j paths. This is stronger
than identifying the visible head symbols alone: it also rules out
alternative dead carry histories with those same symbols.

Delete the 44 exterior pairs from each sufficiently late actual term.
The exact head transition and its now-forced boundary carries make the
remaining literal centers follow G0,G1,G0,G1 indefinitely, with the
actual domains in Section 6. A shift of the starting time aligns phase
zero. This proves the center reduction for actual coordinatewise limits;
compactness of necessary prefix paths alone would not establish the
finite-center dynamics.

Conversely, the checked root-to-boundary carry paths supply the
conditional identities

    Q(H_j[c])=H_(j+1)[G_(j mod 2)(c)]                 (1)

in radial exterior notation, for every finite center satisfying that
G domain and every legal digit split in the source head. The interior
output is literal. Any infinite alternating center orbit therefore
produces an actual infinite Q orbit with the four heads. Its whole
interior need not have a coordinatewise periodic limit.

## 6. Exact domains, complement conjugacy, and stationary padding

For a general boundary q=(a,d,e,f,k), let M=122^n and retain n digits.
The center's normalized first sum and its second sum are

    h=c+R_n(c)+a-dM,       z=h+R_n(h)+e.

The exact partial center map is

    G_q(c,n)=((k-f)M+z,n+1),
    domain: 0<=h<M and fM<=z<(f+1)M.                 (2)

The first condition matches the two first-addition carry fronts; the
second matches the second-addition fronts. Appending pending high digit
k gives (2). For the eight-cycle boundary this becomes

    G0: h=c+R_n(c)+1-M, z=h+R_n(h),
        0<=h<M, M<=z<2M, output=9M+z;
    G1: h=c+R_n(c),     z=h+R_n(h)+1,
        0<=h<M, 0<=z<M, output=111M+z.               (3)

Both domain conditions are essential. They are not replaced by a test
of whether the outer Q step exists.

Put J_n(c)=M-1-c. Retained reversal obeys
R_n(J_n(c))=M-1-R_n(c). If h,z are from G0(c), the first and second
sums for G1(J_n(c)) are respectively

    h1=M-1-h,       z1=2M-1-z.

Therefore the domains are equivalent, and

    G1(J_n(c))=113M-1-z=J_(n+1)(G0(c)).             (4)

Define one autonomous partial map

    F(c,n)=(113M-1-z,n+1),
    h=c+R_n(c)+1-M, z=h+R_n(h),
    0<=h<M, M<=z<2M.                               (5)

Every output has leading digit 111. If c_t follows the alternating
maps G0,G1, set x_t=J^(t mod 2)(c_t). Equation (4), with its equivalent
domains, gives x_(t+1)=F(x_t). Conversely the same time-dependent
complement reconstructs the alternating centers from any F orbit.
Hence infinite finite-seed persistence of F is exactly equivalent to
persistence of this specified alternating center system. Together
with (1), it would be sufficient for an actual infinite Q orbit with
H0,H1,H2,H3 cycling forever. No such F seed is constructed here.

There is a further exact structural identity. The eight-pair carry
cycle gives G0(S0[c])=S1[G0(c)] on the inner G0 domain, and every
symbol of S1 is 242 minus the corresponding symbol of S0. Complementing
therefore gives

    radial(F(S0[c]))=S0 radial(F(c))                 (6)

whenever F(c) exists. This holds for arbitrary legal source splits.
It supplies conditional stationary padding for the new center map.
For example, a genuine sixteen-map return
radial(F^16(c))=S0 radial(c), with all domains satisfied, would repeat
by padding induction and give an infinite F orbit. No such return is
asserted. Equation (6) is not claimed to make the source domains
identical when the inner map fails.

Exact finite arithmetic controls independently check (4) over all
1+122+14884=15,007 centers at widths zero through two. The numbers on
the G0 domain are 0,31,1891 respectively. These bounded checks support
the implementation; the algebra and carry identities establish the
all-width statements.

### 6.1. Completing both terminal branches

The narrow domains in (3) are forced by the live temporal product when
extracting an actual coordinatewise period-four limit. Visible finite
head transport alone permits a larger domain. Exhaust all single-row
carry paths with consumed head H_j and emitted head H_(j+1). From
(0,0,1,1,1), their complete endpoint sets are

    even j: q0f=(1,1,0,f,9+f),       f in {0,1};
    odd j:  q1f=(0,0,1,f,111+f),     f in {0,1}.

The other ordinary Q root, (0,0,1,0,0), has no such complete path.
The certificate retains every reachable layer, for both roots and all
four phases; the validator reconstructs all sixteen Boolean choices at
every column. Thus this is a complete terminal union, rather than an
extra branch guessed from numerical behavior.

In (2), k-f is independent of f for each endpoint family. Taking the
union over f therefore gives the broad maps

    G0hat: h=c+R_n(c)+1-M, z=h+R_n(h),
           domain 0<=h<M, output=9M+z;
    G1hat: h=c+R_n(c), z=h+R_n(h)+1,
           domain 0<=h<M, output=111M+z.             (7)

The second sum automatically belongs to [0,2M), so exactly one f is
selected. This includes width zero: G0hat(0,0)=(9,1), whereas narrow
G0 is undefined there. The same complement computation as (4) gives
G1hat J_n=J_(n+1) G0hat, with equivalent first domains and complementary
terminal branches. Consequently the broad autonomous map is

    Fhat(c,n)=(113M-1-z,n+1),
    h=c+R_n(c)+1-M, z=h+R_n(h), domain 0<=h<M.        (8)

Its leading digit is 111 or 112, and Fhat(0,0)=(112,1). Narrow F is the
restriction z>=M. The conditional head identity (1) also holds with
both G maps replaced by their broad versions, on these larger domains.
This constructive head law must be distinguished from the narrow
boundary forced by the live period-four limit argument in Section 5.
The latter theorem is not being weakened or replaced.

### 6.2. One block converts broad persistence into narrow persistence

The tail endpoint calculation contains more information than its one
live temporal-product cycle. Exhausting S0 -> S1 from q00 gives no path,
while starting at q01 reaches both q00 and q01. Exhausting S1 -> S0
from q10 reaches both q10 and q11, while starting at q11 gives no path.
These statements hold in both copies of the temporal phases. Every
reachable layer is retained and independently replayed in the certificate.

Thus a padded source is forced to start on the narrow branch, but its
inner center may use either branch. In exact literal-center notation,

    G0(S0[c])=S1[G0hat(c)]

whenever G0hat(c) exists, for every legal source digit split. Complement
of an entire retained word complements its literal center and replaces
each radial sum s by 242-s. Since S1=242-S0 entrywise, this proves the
stronger version of (6):

    radial(F(S0[c]))=S0 radial(Fhat(c)).             (9)

The output center in (9) is the literal Fhat(c), with width n+1, and
all outer narrow F domains hold. A single S0 block adds sixteen digits.
Apply (9) repeatedly, allowing the actual exterior digit splits to
change at every step. An infinite broad orbit from a finite seed c
then gives an infinite narrow orbit from any legal S0[c]. Conversely,
an infinite narrow orbit is already a broad orbit, because F is a
restriction of Fhat with identical values. Therefore

    an infinite finite seed for F exists
    if and only if an infinite finite seed for Fhat exists.           (10)

This is an existence equivalence between the two center systems. It
neither equates their lifetimes at the same seed nor proves that an
arbitrary padded seed has the converse survival property. It also gives
no equivalence with coordinatewise periodicity of a whole actual Q orbit.
For example, a genuine broad return Fhat^(16k)(c)=S0^k[c] radially,
with every domain satisfied and the same retained inner radial center,
lifts by one padding block to a narrow return. Repeated padding then
proves persistence. No such return is supplied by the current census.

Exact complement controls check all 15,007 literal sources through
width two for both narrow and broad maps. Broad phase-zero sources by
width are 1,61,7503, split between terminal branches f=0/f=1 as
(1,0), (30,31), and (5612,1891). Literal tests check both exterior digit
splits in all 488 one-digit broad head transports and in (9) for all
61 one-digit broad sources plus the empty center. These finite controls
verify the implementations; the complete carry endpoint sets and algebra
provide the all-width proof.

## 7. Failed approaches and the boundary of the new result

A direct attempt to transfer the quaternary recurrent-interface method
used ordinary Q prefix vertices, with one carry row and no width shift.
After one pair, temporal SCC pruning leaves a 120-vertex component with
476 labelled arcs and a singleton with two arcs. Expanding the former
produces 115,668 arcs and a 14,097-vertex recurrent component with
55,968 arcs; the singleton has no recurrent child. The next expansion
was interrupted before completion. No finite profile closure or
all-period collapse follows from this exploratory route. The completed
period-four rays now show why a general stationary-collapse conjecture
for necessary rays would have been false.

The earlier period-four scout stopped near 100,000 vertices. A new
Python scout was also incomplete: it expanded 583,738 vertices and
found 600,011 states and 601,116 edges before its declared cap. An
accelerated trial at ten million states remained incomplete after
9,993,454 expanded vertices, with 10,000,011 states and 10,003,660
edges. The final cap-free engines exhaust all 10,764,699 states.
These intermediate cutoffs support no negative conclusion.

A separate [producer-only F scout](../scripts/compatible_base122_f_scout.cpp)
enumerates all 7,293,039 radial sources at widths zero through five,
with a cap of 128 F maps. All fail before the cap. Their maximum numbers
of successful maps are 0,6,7,14,15,19 respectively, and no tested
sixteen-map-multiple S0 prefix candidate for a growth return occurs. The saved
[failure histograms](../results/compatible_base122_f_scout.jsonl) record
every count. This census is not independently reconstructed and is not
a premise of any theorem. Sources of greater width remain unresolved.

The same [scout](../scripts/compatible_base122_f_scout.cpp), using broad
mode, exhausts those 7,293,039 radial sources with cap 480. Its complete
[failure histograms](../results/compatible_base122_broad_f_scout.jsonl)
have maximum successful lifetimes 4,73,130,161,166,263 by widths zero
through five. All sources fail. Four width-five sources survived an
earlier cap of 256, but all subsequently failed by 263; finite cap
survival was not infinite persistence. No sixteen-map-multiple S0
prefix candidate occurs. This prefix test is only a necessary condition
for an exact growth return: a positive candidate would additionally
need equality of its inner retained radial center. Since there were no
prefix candidates, no exact selected growth returns were missed by
that extra requirement. The broad census is also producer-only bounded
evidence, not independently reconstructed and not a theorem premise.
It does not settle any greater width or prove universal termination.

The positive eight-cycle does not solve its center domain. Its simple
spatial and temporal form is the reason for isolating F, not evidence
of an infinite finite source. Similarly, the two 808-cycles are fully
checked necessary carry cycles, not finite growth returns. Periods
above four are unclassified, and actual infinite Q or ordinary
reverse-and-add existence in base 122 remains unresolved here.

## 8. Reproduction and preservation

```sh
python3 scripts/certify_compatible_higher_periods.py
python3 scripts/validate_compatible_higher_periods.py
python3 -m unittest tests.test_compatible_higher_periods -v
```

Reproduce the separate bounded center scout:

```sh
g++ -std=c++17 -O3 scripts/compatible_base122_f_scout.cpp -o /tmp/compatible_base122_f_scout
/tmp/compatible_base122_f_scout 5 128 narrow
/tmp/compatible_base122_f_scout 5 480 broad
```

The producer and full checker compile their separate C++ engines with
g++ and use temporary storage for the canonical graph arrays. The
compact [certificate](../results/compatible_higher_periods_certificate.json.gz)
and [validation report](../results/compatible_higher_periods_validation.json)
retain the complete live graph and its proof consequences. Tests also
reject false forcing bounds, missing rays and edges, altered center
controls, and unsupported infinite-seed or all-period assertions. Additional
literal-digit tests replay all 248 one-digit-center head transports using
both extreme exterior digit splits, and check stationary padding on all
31 one-digit F sources in its domain. Further tests reject an omitted
broad terminal branch and an altered branch count, and verify the broad
head construction and broad-to-narrow padding, including width zero.

The frozen predecessor is `results/interface_checkpoint_verification.json`,
SHA-256 `1562310819206ba3f5e84a857aaf4f34bb99bd932b2ac24d7fc1b216abcd04bc`.
All 1,389 non-overview bindings remain unchanged. All files in this package
are new. No novelty claim is made.
