# A necessary normal form for the binary cluster order (1,1,2)

**English** · [简体中文](binary-three-cluster-normal-form.zh-CN.md) · [Topic index](topics.md)

## 1. What is proved

Group binary reverse-and-add steps into pairs beginning with an even
least significant digit. The second step overflows. Write $A=01$ and
$D=11$ for the two possible overflow pairs. These are overflow symbols,
not numeral digits.

Consider an infinite trajectory whose tail has cluster order

```math
D A^{a_0}D A^{b_0}D^2 A^{c_0}
  D A^{a_1}D A^{b_1}D^2 A^{c_1}\cdots,
  \qquad a_i,b_i,c_i\ge1.\qquad\text{(1)}
```

The gaps can vary independently, be unbounded, and be nonperiodic.

**Necessary-condition theorem.** If such a trajectory exists, then
eventually

```math
a_i=b_i=1,\qquad c_i\ge4.\qquad\text{(2)}
```

Furthermore, its three cluster starts eventually have these exterior
prefixes. The low block is written in ordinary most-significant-first
binary notation, despite representing the least significant block.

| Cluster phase | Required low block | Required high block |
| --- | --- | --- |
| First singleton | `00000110` (8 bits) | `11000000` (8 bits) |
| Second singleton | `0110110` (7 bits) | `1101100` (7 bits) |
| Double cluster | `1111110` (7 bits) | `1111111` (7 bits) |

These assertions constrain every sufficiently late cluster, not just a
subsequence or a digit-period-one return. They do not exclude (1), prove
that (1) occurs, or imply a Lychrel number with this schedule. The
certified recurrent graphs are nonempty. In particular, no claim that
$c_i$ diverges or eventually becomes periodic is made.

One elementary consequence of (2) is

```math
\frac12\le\liminf_{t\to\infty}\frac{\ell_t}{t}
\le\limsup_{t\to\infty}\frac{\ell_t}{t}\le\frac7{10},\qquad\text{(3)}
```

where $\ell_t$ is the numeral length after $t$ additions. A complete
normalized cluster block has $6+c_i$ pairs and four optional overflows,
so its length increase is $10+c_i$ over $12+2c_i$ additions. For
$c_i\ge4$ this ratio is at most $7/10$. A partial block contributes at
most four optional overflows beyond those assigned to complete blocks;
the resulting bounded error vanishes after division by $t$. Every pair
has its compulsory overflow, giving the lower bound.

The earlier [three-pulse corollary](binary-mixed-pulse-languages.md)
leaves four optional overflows as the first possible count in a periodic
pair word. If a periodic word has exactly four such overflows, the
previous exclusions of isolated pulses, double-only clusters, and
$D^3$ reduce its possible maximal-run order to $(1,1,2)$ up to rotation.
Thus its remaining form is $(DA)^2D^2A^k$, $k\ge4$. This reduces that
infinite family of periodic candidates; it does not exclude the family.

## 2. Exact exterior arithmetic

At exterior width $w$, put $B=2^w$. A pair-boundary state $(X,Y)$ has
even $X$, $`0\le X<B`$, and $`B/2\le Y<B`$. Reversal $R_w$ uses exactly
$w$ bits, including any leading zeroes in the low block. For either
incoming high carry $`h\in\{0,1\}`$, one addition is

```math
U=X+R_w(Y),\quad V=Y+R_w(X)+h,
```
```math
X'=U\bmod B,\quad \delta=[V\ge B],\quad
Y'=\lfloor V/2^\delta\rfloor.\qquad\text{(4)}
```

Compose two steps and keep overflow words $01$ or $11$ to obtain the
finite relations $A$ and $D$. Every actual trajectory with disjoint
exterior blocks satisfies (4). The arbitrary incoming carry enlarges
the possible local behavior, so any necessary restriction proved for
this relation also holds for the actual trajectory.

The second-step overflow follows from the binary endpoint rule: a step
starting with an even low digit produces an odd low digit, and the next
step necessarily overflows and produces an even low digit. A positive
trajectory strictly increases and eventually has disjoint blocks of
any fixed width. Finite initial alignment issues therefore do not
affect a tail statement.

## 3. First representation: full positive-gap macro closure

Use three separate cluster phases $p=0,1,2$, with macro relations

```math
p=0:\ DA^+\to1,\qquad p=1:\ DA^+\to2,\qquad
p=2:\ D^2A^+\to0.\qquad\text{(5)}
```

Here $A^+=\bigcup_{j\ge1}A^j$. For a source, apply its $D$ run to
obtain $F$, then start with $C_0=A(F)$ and repeatedly enlarge
$`C_{j+1}=C_j\cup A(C_j)`$. Induction gives
$`C_j=\bigcup_{i=1}^{j+1}A^i(F)`$. The state space is finite, so the
sequence stabilizes; closure under $A$ then proves that the result is
exactly every positive finite gap. No numerical cutoff on gap lengths
is used.

The width-three seed includes all $3\cdot16=48$ phase-labelled states.
Retain every vertex on every directed macro cycle. At each new width,
extend every retained state by all four choices

```math
\widetilde X=X+a2^w,\qquad\widetilde Y=2Y+z,
\qquad a,z\in\{0,1\}.\qquad\text{(6)}
```

All intermediate states used by closure remain unrestricted. Only
macro endpoints are required to be among the candidate extensions.

For completeness of this lift, a width-$`(w+1)`$ step projects to (4) at
width $w$ with incoming carry

```math
\widehat h=\lfloor(a+z+h)/2\rfloor.
```

Projection preserves each overflow, hence every macro's phase and gap
length. A higher-width cycle projects to a lower-width closed walk;
its vertices are cyclic and all their extensions occur in (6).
Consequently every possible cycle survives each lift until disproved.
Every infinite path in a finite graph eventually stays in one SCC;
its sufficiently late vertices are among the retained vertices. This
also proves completeness for an arbitrary nonperiodic trajectory.

## 4. Deriving the gap restrictions

The independent validator reconstructs every saved two-step relation
from (4), then reconstructs all positive-gap closures and all macro
edges. It verifies each SCC by forward and reverse reachability inside
the claimed component and strict rank increase across components.

To determine whether a recurrent singleton gap can exceed one, start
with its $D$ image, apply $A$ twice, and close under further $A$ steps.
This computes exactly $DA^{\ge2}$. Count only targets in the next
cluster phase and in the source's own SCC. This last condition matters:
edges that merely leave an SCC cannot recur indefinitely.

At width six, the second-singleton phase has 13 recurrent sources and
no recurrent edge with gap at least two. This already proves eventual
$b_i=1$. At width fourteen the result is stronger:

| Phase | Recurrent sources | Recurrent edges with gap 1 | Gap at least 2 |
| --- | ---: | ---: | ---: |
| First singleton | 119 | 531 | 0 |
| Second singleton | 146 | 779 | 0 |
| Double cluster | 241 | 0 | 14,580 |

For the double phase, the validator separately evaluates $D^2A^2$ and
$D^2A^3$ and finds no edge inside a recurrent SCC in either case. Thus
its gap cannot be one, two, or three. This proves (2).

The argument is uniform over the gap sequence. An infinite path can
cross between distinct SCCs only finitely often because the finite
condensation graph is acyclic. Every sufficiently late macro edge is
therefore internal to a single SCC and obeys the listed restrictions.
An arbitrarily long gap is still represented by one exact macro edge;
no uniform bound on the gap is needed for this conclusion.

At width fifteen the three recurrent boundary sets have respectively
236, 286, and 424 states. Direct modular comparisons of every member
give the prefix table in Section 1. The next inward bit is not common
in each listed case; these are the longest common prefixes of these
particular saved sets. This observation does not promote the prefixes
to unique exterior states at every width.

## 5. Second representation: sparse control graphs

Dense macro closure caused the first discovery run to hit its edge cap.
An exact alternative represents gaps as ordinary finite-state loops.
There are seven control nodes $(p,j)$:

```math
0\le j\le r_p,\qquad (r_0,r_1,r_2)=(1,1,2).
```

Node $(p,0)$ is a cluster start. For $`j<r_p`$, a $D$ edge advances to
$(p,j+1)$. From $(p,r_p)$, an $A$ edge may either stay at that control
node or advance to $((p+1)\bmod3,0)$. Advancing consumes an $A$ too,
so every completed gap is positive. Staying $k-1$ times then advancing
represents exactly a gap of length $k$, for every $k\ge1$.

Take the product with the exterior state $(X,Y)$. The width-three seed
has $7\cdot16=112$ vertices. The graph has only pair edges rather than
every reachable macro source-target pair. An SCC represents recurring
clusters precisely when it contains a cyclic cluster-start vertex.
Pure $A$-loop SCCs can describe an infinite unfinished gap, but such a
path never returns to another cluster and is outside (1). They are
discarded. The width-three control detects and discards two such cyclic
vertices; retaining all SCCs without this acceptance condition would
give the wrong language.

After each layer, retain every vertex and internal edge in every SCC
that contains a recurring cluster start. Extend all these vertices by
(6), including the intermediate gap vertices. A new edge must project
to a retained edge. A cycle containing cluster starts projects to a
closed walk containing the same control transitions, so the projection
argument from Section 3 proves this pruning complete. An $A$-only cycle
has no way to become a cluster cycle under projection.

Every macro cycle expands to a finite product closed walk through
cluster starts. Conversely, every product closed walk through such a
start decomposes into macros of (5), with finite positive gaps. These
two constructions prove equivalence of the recurrent boundary sets.
As an implementation control, the independent checker confirms their
exact equality at every width from three through fifteen, not just
equality of counts.

A further control builds the normalized automaton with singleton gaps
exactly one and double gaps at least four. The latter is encoded by
three mandatory $A$ steps followed by the positive-gap loop. Its
recurrent boundary sets at widths fourteen and fifteen equal those of
the unrestricted automaton exactly. This is a consistency check of the
proved restrictions, not an assumption used to obtain them.

## 6. Bounded discovery and unsuccessful extensions

All discovery attempts have separate records. None of their incomplete
frontiers contributes a negative theorem.

1. **Unrestricted macro closure.** Width limit 40; per-layer caps of
   10,000 candidates, 100,000 pair-source states, 200,000 pair
   evaluations, 5,000,000 closure visits, 200,000 macro edges, and ten
   seconds. Widths 3--15 completed. Width 16 reached the 200,000-edge
   cap after 18,121 pair evaluations and 1,115,638 closure visits; its
   partial layer was discarded.
2. **Normalized supermacro experiment.** The new gap information led
   to the exact supermacro $`DADADD\,A^+`$, where each displayed symbol
   is a pair letter. The two singleton gaps were fixed at one, while
   the double gap remained arbitrary positive. This mechanical
   exploratory adaptation used one phase, a 20,000-candidate cap,
   100,000 pair-source cap, 200,000 pair-evaluation cap, 10,000,000
   closure-visit cap, 1,000,000-edge cap, width 40, and ten seconds per
   layer. It completed widths 3--17 and hit the edge cap at width 18.
   The saved source text records the mechanically adapted function;
   the explicit `macro_prefix` metadata states its actual semantics.
   This experiment is not the theorem certificate.
3. **Sparse product graph.** Width limit 40; per-layer caps of 200,000
   candidates, 200,000 pair evaluations, 1,000,000 edges, and ten
   seconds. Widths 3--19 completed. The next layer would have 283,728
   candidates, so width 20 stopped before evaluating any pair. Width
   19 has 70,932 retained product states and 11,184 cluster starts.
   These growing finite sets do not prove either survival at every
   width or impossibility at a later width.
4. **Targeted fixed-gap controls.** The remaining periodic normal
   forms with $k=4,5,6$ were tested using the frozen fixed-schedule
   lift, with maximum width 28, candidate cap 50,000, and ten seconds
   checked between layers for the whole run. The $k=4$ case hit the
   candidate cap at width 26, the $k=5$ case retained 2,044 states at
   width 28, and the $k=6$ case hit the candidate cap at width 19.
   None completed an exclusion. These are selected finite-gap probes,
   not evidence covering other values of $k$.

An attempted broader local explanation also failed: starting from the
entire even-low width-$`w`$ state space, first applying either $A$ or
$D$, then $D A^{\ge2}D^2$, leaves respectively 3, 6, 14, 14, 19, and
18 states at widths 3--8. Thus this short-segment calculation does not
justify claiming that every singleton preceding any double cluster has
gap one. The theorem uses the full recurrent order $(1,1,2)$.

No inference for arbitrary numbers of singleton clusters before a
double is made. In particular, the restriction for two singleton
clusters cannot be extrapolated to $(1,1,1,2)$ or a variable run count.

## 7. Certificate scope, checks, and reproduction

The theorem certificate contains complete macro layers through width
15, complete unrestricted product layers through width 15, and complete
normalized-control product layers through width 15. All three runs use
explicit resource caps. The saved nonempty width limits are intentional:
the theorem requires the gap restrictions and common prefixes, not an
empty graph.

The new validator imports no producer or package arithmetic/SCC routine.
It uses the frozen independent scalar pair checker, verifies complete
pair tables, reconstructs every product edge and projected edge filter,
and verifies SCC partitions by reachability and condensation ranks.
Its reuse of the independently checked macro representation supplies
the full unbounded-gap cross-check. Missing branches, changed control
edges, incorrect SCC retention, and corrupted ranks are rejected.

```bash
python3 scripts/certify_binary_three_clusters.py
python3 scripts/validate_binary_three_clusters.py
python3 -m unittest tests.test_binary_three_clusters
```

The exploration manifest binds the separate discovery artifacts and
their sources. It records the failed generalization controls and the
exact resource limits. The historical mechanically adapted supermacro
source is retained only as an audit trail; the theorem depends on the
reviewable package and independent certificate checker above.

The useful next question is an invariant for the normalized family
$(DA)^2D^2A^{k_i}$, possibly distinguishing bounded from unbounded double
gaps. The present result neither supplies that invariant nor turns
finite surviving graphs into an existence proof.
