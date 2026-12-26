# Independent review of the D5 center family and mixed-width graph

**English** · [简体中文](odd-valuation-three-five-step-center-graph-review.zh-CN.md) · [Topic index](topics.md)

## 1. Review result and scope

The [D5 center and graph package](odd-valuation-three-five-step-center-graph.md)
passes this independent mathematical and arithmetic review. For odd
m>=3, its last two local center closures give precisely

    K4(W)=2W(b+1)^2+(2-delta)b^2+3+delta,
    b=2m+1, W odd, 1<=W<=2m-3, delta=1 if W>m and 0 otherwise.

The graph theorem additionally requires the stated stationary-positive,
single-critical, valuation-three hypotheses, the P2/P3 exclusions,
the D5 temporal consequences, the finite-center parity/reflection
lemmas, and exact stationary padding. Local realizability of a K4
center does not supply an earlier complete prefix history.

The [review script](../scripts/review_odd_valuation_three_five_step_center_graph.py)
imports no producer arithmetic or other repository implementation.
It independently reconstructs all 40 affine cells using exact polygon
vertices and recession rays, rather than Fourier-Motzkin elimination.
It proves all 1040 inequalities even on the corresponding real
polyhedra. An exact polynomial interpolation certificate verifies the
residual identity in every cell. Fixed-width integer arithmetic checks
73904 complete source choices; a distinct digit algorithm reconstructs
all 72 new base147 trajectories and checks S at every defined map.
The [report](../results/odd_valuation_three_five_step_center_graph_review.json)
binds the reviewed sources and all frozen prerequisites.

This is a written proof review with exact arithmetic certificates,
not proof-assistant formalization. No mathematical correction to the
reviewed package was required. No general graph acyclicity is asserted,
no arbitrary Q termination theorem follows, and no new ordinary
Lychrel construction follows from this continuation.

## 2. Exhaustive local closure without assuming a root path

Use the raw terminal row

    (a,1-a,e,f,1-e+f), a,e,f in {0,1},

and two source digits x,y with t=x+y. Both columns of the first
addition have the same uncarried sum t. If a=1, ending with carry
zero forces t<=b-2; if a=0, ending with carry one forces t>=b.
The forbidden intervening value t=b-1 closes neither branch. Put

    r=t-b(1-a).

The exact first digits are [r+a,r+1-a], with 0<=r<=2m-1.
Their sum is 2r+1, which is odd, so it cannot equal the even
threshold b-1. Consequently the low and high carries of their
second addition agree. They are zero for $`r<m`$ and one for $r\ge m$.
Calling this shared carry f gives

    W=2r+1-2mf,
    C=[W+e-f,W,1-e+f].

For each odd W in 1..2m-1, each f uniquely gives
r=(W-1)/2+mf. Either a yields a legal t, and either e yields legal
C digits. A legal t always has a split into x,y in 0..b-1.
These implications prove local necessity and sufficiency; they do
not assert that each choice is reachable from an exterior root.

The final P1->S row has state (0,0,1,F,F). The outside sum of C is
W+1, regardless of e and f. Its first addition therefore produces

    [W+1,2W-b*delta,W+1+delta], delta=1 if W>m.

Its high carry is zero exactly when W+1+delta<b. Because m>=3,
the odd value W=2m-1 lies above m and fails this inequality; every
smaller allowed odd W satisfies it. The final second addition plus
one has integer value

    (2W+2+delta)(b^2+1)+(4W-2b*delta)b+1
      =2W(b+1)^2+(2-delta)b^2+3+delta.

The final second carry is the retained fourth digit F, so it adds
no rejection. This proves the claimed exact local family.

For each W there are eight carry/source-sum tuples (a,e,f,t).
For a fixed f, the two a choices have respectively r+1 and 2m-r
source splits, totaling b. The two e choices and two f choices
therefore give 4b source-digit/carry choices per W. Across all W,
the totals are 8(m-1) tuples and 4b(m-1) digit choices. Strict
increase inside each delta branch is 4(b+1)^2; the step between
branches is 4(b+1)^2-b^2+1>0. Thus there are exactly m-1 distinct
retained-width-four vertices.

The m>=3 restriction is essential. Independently, at b=3 the source
[x,y]=[0,0] and (a,e,f)=(1,1,0) produce C=[2,1,0], then
[2,2,2,1]. Its W=1 equals m, so its final first addition does not
overflow. This corroborates the excluded-domain counterexample in
the author note, using a different local carry tuple.

## 3. Independent unbounded arithmetic certificate

Write m=2h+1 and W=2k+1, with h>=1 and 0<=k<=2h-1. The two
subtractions in the final first addition determine delta by k<=h
or k>h. The final second addition has carries C,J,F. Direct
threshold comparison gives the following exhaustive partition:

| Case | Restrictions | delta | C,J,F |
| --- | --- | ---: | --- |
| A | $`k<h`$ and $h\ge2k+1$ | 0 | 0,0,0 |
| B | k<h and h<=2k | 0 | 0,1,0 |
| C | k=h | 0 | 1,1,1 |
| D | k>h and 2k<=3h | 1 | 1,0,1 |
| E | k>h and 2k>=3h+1 | 1 | 1,1,1 |

For example, when k<h the low sum is 4k+5<4h+3=b, so C=0.
The middle sum is 8k+4 and crosses b exactly when h<=2k.
When k=h, C=J=F=1. When k>h, the middle first digit is
4k-4h-1, so its doubled sum plus C=1 is 8k-8h-1. This crosses
b exactly when 2k>=3h+1. The high final carry is F=C in all cases.
Integer comparisons make the A/B and D/E partitions exhaustive,
with no missing equality case.

Instead of importing the producer's elimination routine, the review
enumerates intersections of pairs of exact rational boundary lines
and feasible directions perpendicular to boundary normals. The five
polyhedra have the following complete geometry:

| Case | Vertex (h,k) | Primitive recession rays |
| --- | --- | --- |
| A | (1,0) | (1,0), (2,1) |
| B | (2,1) | (1,1), (2,1) |
| C | (1,1) | (1,1) |
| D | (2,3) | (1,1), (2,3) |
| E | (3,5) | (1,2), (2,3) |

Each region is the displayed vertex plus the nonnegative cone of
its displayed rays. This can also be verified directly by substituting
that representation into the inequalities. Every region is pointed;
the one-dimensional equality case C is explicitly retained. Thus an
affine expression is nonnegative throughout the region when its
value at the vertex and its slopes along every ray are nonnegative.
The checker performs these exact comparisons for both source-sum
bounds and both bounds on each of twelve successive digits. With
eight carry triples and five regions, this gives

    (2+2*12)*8*5=1040

proved inequalities. Unlike a finite parameter scan, these tests
include all unbounded rays.

The final integer and K4 formula are each polynomials of degree at
most three in h and at most one in k. The checker evaluates their
difference exactly on h=0,1,2,3 and k=0,1. Vanishing on this 4-by-2
grid proves the polynomial is identically zero by univariate
interpolation first in h and then in k. These evaluation nodes need
not satisfy a carry region: the purpose is to certify the algebraic
identity, whose digit legality is separately proved above. There
are 320 exact evaluations across the 40 cells. No numerical
approximation or finite-tail extrapolation is involved.

## 4. Short horizons and graph edges

Let M=2L-1. An actual source of width M reaches width 2L after one
map. D5 therefore bounds any first entry by the initial horizon six.
The frozen short-boundary lemmas exclude horizons one and two.
At horizon three, P2 has an excluded double predecessor, while P1
and P3 require unequal first carries across an empty center. At
horizons four and five, the P2/P3 predecessor exclusions leave P1.
At horizon six, reflecting the initial middle digit gives a complete
six-edge necessary chain. Its penultimate word would be S, contrary
to first entry. Thus four and five are the only possible horizons.
The argument does not reintroduce the false exceptional-base D4
premise.

A vertex is the complete retained-width state (3,T) or (4,W), not
just a numerical parameter. Both widths are less than M because
L>=3. A width-d vertex reaches M after M-d maps. Combining the two
short horizons with the retained residual widths gives

    tau3=M-d+4=2L+3-d,
    tau4=M-d+5=2L+4-d.

These are first-entry horizons, not merely two observation times.
The earlier one must be tested first and terminate the search if
it contains S. Otherwise a stationary occurrence persisting to the
next map could incorrectly create a second edge. The reviewed code
returns immediately at the earlier entry. A genuine entry with an
invalid residual raises an error rather than silently deleting an
edge. There is at most one outgoing edge from each vertex.

No S at either permitted horizon means no future first entry, even
if the trajectory continues indefinitely. An undefined map prevents
all later actual entries. The proof uses the short-horizon theorem;
it does not infer future absence from an arbitrary iteration cap.

## 5. Cycle equivalence and bounds at all initial widths

For an edge from width d to width e, duration is 2L+e-d. For a path
of r edges, intermediate widths cancel, giving total time
2Lr+d_r-d_0. A closed graph walk repeats both width and literal
center, so its duration is 2Lr. Exact stationary padding lifts all
subsequent edge maps inside previously acquired blocks. The resulting
identity is

    Q^(2Lr)(K)=S^r[K]

in the radial sense of the padding theorem. It can be iterated
indefinitely because each edge consists of defined actual maps.
Exterior digit splits need not repeat. Thus a directed cycle supplies
unbounded outside S-depth from a fixed finite seed.

Conversely, strip S at the first occurrence along a trajectory with
unbounded depth. An inner first-sum failure changes the last radial
symbol of the surrounding S. No recovery then prohibits every later
positive outside depth at that level. All segments leading to further
depth therefore strip to defined residual Q segments. If a residual
starts at width n>=2L, conditional D5 entry at j<=5, including j=0,
gives

    n'=n+j-2L<=n-c, c=2L-5>0.

Repeated stripping must eventually reach width below 2L. Any later
entry crosses M and leaves a K3 or K4 vertex. Unbounded remaining
depth then produces an arbitrarily long walk in a graph with 2m-1
vertices, hence a genuine repeated vertex and a directed cycle.
Initial S blocks are covered by j=0; they do not create an infinite
walk at time zero. Empty residuals are permitted by retained-width Q.

If the graph is acyclic with longest path H edges, each kernel has
depth at most H. Every source of width below 2L consequently has
depth at most H+1. For n>=2L, apply strong induction to the residual
width n'<=n-c:

    depth<=1+(H+1+floor(n'/c))<=H+1+floor(n/c).

For the sharper implication, depth>=H+2 first forces n>=2L.
For each additional unit of depth, the same stripping inequality
costs at least another c initial digits. Therefore

    depth>=H+2 implies n>=2L+c*(depth-H-2).

A later loss of S reduces outside depth and cannot violate these
bounds. Neither inequality claims optimality for every n or depth.
Acyclicity remains a hypothesis until proved for the particular graph.
The proof excludes compatible positive-block-growth cycles when that
hypothesis holds, but says nothing about infinite Q trajectories
that avoid S.

## 6. Independent controls and fixed-base implications

Literal local checks exhaust all a,e,f,x,y for
m=3,7,11,15,21,37, totaling 73904 choices. The integer implementation
computes each retained-width reversal and both outgoing carries;
it shares no digit-adder code with the producer. All accept/reject
decisions, all residual values, and both counting formulas agree.
A further 168 local closures check seven boundary W values in each
of m=73,112345,1000000001, including W=m and both sides of the
carry switch. The m=1 failure of the large-W exclusion is preserved.

For base147 the review checks the saved 42-step modular orbit and
decodes S without rerunning its historical inverse products. A
separate digit algorithm then reconstructs every one of the 72 new
width-four kernels through map 84 or its first failure. It checks
for S at every defined map with sufficient width, independently of
the producer's two-horizon observation rule. All saved trajectory
hashes agree. There are 26 first-sum failures, 46 trajectories still
defined without S, and zero edges, using 404755 elementary digit
addition columns. The frozen empty graph on 73 width-three vertices
is imported without replaying those trajectories. Thus the union
has 145 vertices and zero edges.

Six negative controls reject an omitted affine cell, a changed digit,
a changed domain endpoint, a changed carry, the wrong delta at W=m,
and admission of W=2m-1. Additional finite checks cover 4080 mixed
width paths and 4800 induction inequalities. These support the code;
the written padding and descent arguments prove the infinite claims.

At base224691, the general local graph would have 224689 vertices.
The separate fixed-base horizon-four and horizon-five exclusions,
combined with the short-horizon classification, imply that every
kernel lacks an edge. No large graph simulation is necessary. This
review does not replace the independent review of those fixed-base
gates, and their stronger minimum-width result is distinct from the
conditional general graph theorem.

## 7. Preservation and reproduction

The author source hashes are checked before the review. All 2346
direct non-overview bindings across 2331 distinct paths from
results/valuation_three_five_row_checkpoint_verification.json are
checked before and after production. Its SHA256 is
cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439.
Only this review note, its script, and its report are added. No
frozen package or inherited overview is edited, and no historical
producer, large product, or test suite is rerun.

```sh
python3 -B scripts/review_odd_valuation_three_five_step_center_graph.py
```
