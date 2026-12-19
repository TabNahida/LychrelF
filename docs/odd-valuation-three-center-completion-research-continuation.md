# Finite-center closure and sharp entry in an exceptional odd base

## Abstract

We complete the finite-center analysis of the unique fourth-predecessor
exception among stationary-positive, single-critical odd bases with
v2(b+5)=3. In base 224691 the primitive stationary radial block has
74154 pairs. Complete center obstructions exclude every entry from
retained width 148307. The exact minimum initial width for eventual
stationary entry is therefore 148308. A fully specified source of that
width first enters after exactly five auxiliary maps, making the
universal conditional five-map bound sharp for actual finite trajectories.
No recovery after loss and exact padding then give the all-width bound
n>=148308+148303(d-1) for an iterate of outside stationary depth d>=1.
Compatible positive stationary-block growth cycles are excluded.

We also derive the four-digit residual family for a possible fifth
entry at the short boundary in a general D5 setting. Together with
the known three-digit family it gives a functional graph with 2m-1
retained-width vertices. Edge durations depend on both endpoint widths;
around a cycle they telescope to 2L times the number of edges. This
conditional framework remains useful where short entries have not been
excluded. In the exceptional base, the stronger center contradictions
make a large graph evaluation unnecessary.

All constructions and exclusions in this continuation concern the
retained-width auxiliary system. No new ordinary Lychrel construction
follows from this continuation.

## 1. Definitions and the research question

For an integer base b>=2, ordinary reverse-and-add is
T_b(x)=x+reverse_b(x), with canonical digits. A Lychrel seed is a fixed
finite integer whose entire iterated trajectory avoids palindromes.
Testing finitely many iterations is not a proof of this property.

The auxiliary system instead retains an explicit width n, including
leading zeros. Write R_n for reversal of exactly n base-b digits and
define

    v=x+R_n(x),
    Q_b(x,n)=(v+R_n(v)+1,n+1), provided v<b^n.         (1)

The first sum must fit width n. The second sum is allowed its extra
retained digit. Later leading zeros are retained even when the initial
source has canonical width. An auxiliary trajectory is not automatically
an ordinary trajectory; an embedding and nonpalindromicity argument
would be additional requirements for a Lychrel construction.

Opposite digits form radial sums A_j=x_j+x_(n-1-j), indexed from
outside inward. A stationary-positive odd base has a primitive radial
word S=(S_0,...,S_(L-1)) arising from a legal exterior carry root.
An S occurrence means that the first L opposite sums equal S. Its
outside depth is the number of consecutive S copies from the exterior.
The expression S[C] denotes a legal digit splitting around literal
retained center C; equalities using it preserve radial data and center,
without requiring the exterior splitting to remain identical.

Put b=2m+1 and N=4m+9. The stationary carry reference is encoded by
multiplication by -2 modulo N. A critical site is a stationary boundary
at which a nonstationary interval branch can start. For a single
critical A site i, the three alternative words are P_ell, ell=1,2,3.
Set h_j=-(-1)^(i-j) on i-ell+1<=j<=i and zero elsewhere; then

    P_ell,j=S_j+m(h_j+h_(j+1)).                       (2)

In particular P1 subtracts m from columns i-1 and i. The frozen
interval theorem says that S,P1,P2,P3 exhaust penultimate prefixes
in a complete two-edge necessary chain into S. The D-oriented case
uses the complementary sign.

Pre^k(P) is the complete k-row inverse-prefix language over all L
columns, retaining both legal exterior roots and every terminal carry.
It omits finite-center closure. Its emptiness excludes actual orbits;
its nonemptiness alone does not construct one. Closing this gap in the
exceptional base is the principal objective here.

## 2. Frozen premises and exact raw arithmetic

The preceding five-row continuation establishes, for every qualifying
single-critical valuation-three base,

    Pre^2(P2)=empty, Pre^3(P3)=empty, Pre^5(P1)=empty.  (3)

Base 224691 is the unique member with Pre^4(P1) nonempty. Its constants
are

    b=224691, m=112345, N=449389,
    L=74154, i=74133, reset boundary R=74130.

The root coordinate starts at 224697, returns after L steps under
multiplication by -2 modulo N, and has exactly the stated critical
site. These root and predecessor statements are frozen premises, with
complete certificates and independent reviews linked in Section 9.

For clarity, the exact column relation used by the new calculations
is recorded here. A raw row has source (a,d,e,f,p) and target
(A,D,E,F,p'), where the first four entries are carry bits and p is a
pending digit. If x is the source radial symbol and y the required
output, the column equations are

    u=x+a-bA, v=x+D-bd,
    low=u+v+e-bE, p'=u+v+F-bf, y=low+p.               (4)

All of p,u,v,low,p' must be base-b digits and 0<=x<=2b-2. Solving
for x gives 2x=y-p-a-D-e+b(A+d+E). Enumerating all sixteen target
carry choices and checking these inequalities is complete. The input
of an inner row becomes the output required by its next outer row.
This coupling must not be replaced by unrelated per-column witnesses.

The frozen reset lemma contains every d-row root path at R in

    each row=(0,0,e,f,14042-e+f),

with e=1 in all but the outer row; every f and the outer e are free.
It is a superset of possible root histories. Propagating this superset
is sufficient for emptiness, while an existence claim still needs an
actual exterior path and center.

## 3. Reducing the short boundary to two horizons

Equations (2)-(3) imply that every complete six-edge necessary chain
ending in S has penultimate word S. Any other penultimate prefix
would have too many predecessors. For actual initial width n>=2L,
first entry is consequently at most five maps, conditional on entry.
The unrestricted chain statement also excludes loss followed by recovery:
prepend stationary necessary self-edges to a short recovery segment,
if needed, and contradict its nonstationary penultimate word.

Now start at M=2L-1. The first image has width 2L, leaving at most
six initial maps before first entry. Reflection of the initial middle
digit supplies a synthetic final radial pair and hence a complete
necessary first edge. Time six contradicts the six-edge conclusion.
The short-boundary lemmas exclude times one and two. At time three,
P2 violates its double-predecessor exclusion; P1 and P3 have odd
terminal first-carry parity, impossible for the empty center at width
2L. Therefore only times four and five remain, both through P1.

This is a finite union of two actual entry languages. Neither one may
be silently omitted, and no continuation from an earlier S occurrence
to the later horizon is assumed. The global D4 assertion is false in
this base, even though the local equations for a fixed fourth horizon
are still valid.

## 4. Complete exclusion at width 148307

At horizon four, there are three inverse rows ending in P1. The
middle row maps an empty center to its pending digit z. The inner
row maps that one-digit center into P1. The complete reset product
contains 25 layers, 2688 stack records, 320 terminal stacks, and 928
last-column edges. Exactly 96 terminals close the middle empty center;
all have the two innermost rows

    (1,0,1,f,f), (0,0,h,h,168506), f,h in {0,1}.

Thus z=168506 and the next first addition would have to send incoming
carry one to outgoing carry zero. Instead

    2z+1=337013=224691+112322,

whose outgoing carry is one. Equivalently, the required carry-zero digit
exceeds the legal maximum by 112323. This excludes every candidate
before the remaining center equations or outer reflection are needed.

At horizon five, the frozen four-row product supplies all 448 terminal
stacks. In the three inner actual rows, the source centers have lengths
zero, one, and two. Empty-center closure retains 64 terminals; closing
the next one-digit center retains 16; the next closure retains none.
The last 16 force

    first center [56063],
    next center [224252,168506],
    inner first carries (1,0).

The two-digit opposite sum is 392758. Starting with carry one, both
positions produce carry one, contradicting the required final zero.
The report also reconstructs all 1152 last edges from the 384 preceding
stacks, so the terminal calculation is tied to the entire saved product.

Both contradictions hold on containing sets of all actual histories.
Their force is not empirical absence in a sampled search. Together
with Section 3 they prove E_M=empty, where E_M denotes every source
of width M that ever acquires S.

## 5. A complete actual fifth-entry construction

The previous full-root four-row witness did not close the finite
centers, so it proved only necessary-prefix sharpness. Its terminal
stack, ordered from P1 outward, ended in

    (1,0,0,0,1), (0,1,1,0,56160),
    (1,1,0,0,112235), (0,0,0,0,210162).

Changing the high second carry in rows one and three to one gives
the legal new stack

    (1,0,0,1,2), (0,1,1,0,56160),
    (1,1,0,1,112236), (0,0,0,0,210162).               (5)

Only the target F and p' in (4) change; each affected p' increases
by one. All emitted inputs and earlier states remain unchanged. The
source can therefore use the old witness's outer radial word, now
with a width-2L empty center. Explicitly it agrees with S except for
the outer input 7021 at R-1 and the 24 saved tail inputs at R,...,L-1.
Split each sum A_j into floor(A_j/2) on the low side and its remainder
on the high side. The source has 25 deviations and leading digit
112344>0, so its canonical width is 148308.

Applying (5) from outside inward and then P1->S yields the centers
below, with digits listed least significant first.

| Time | Center |
| ---: | --- |
| 0 | [] |
| 1 | [210162] |
| 2 | [166577,112236] |
| 3 | [108246,108245,56160] |
| 4 | [104122,208290,104123,2] |
| 5 | [208250,175445,175445,208249,0] |

Every required carry closes. More decisively, a complete digit-level
reconstruction performs all five maps of (1), checks every first-sum
domain condition, and hashes all six complete words. Across 1483100
addition columns it obtains S flags false,false,false,false,false,true.
Thus this is a fixed finite source with actual first entry at time
five. A separate reconstruction and researcher review support the
construction; local terminal feasibility alone is not used as existence.

## 6. Exact minimum width and the all-width theorem

Every width below M must cross M before a 2L-digit S occurrence is
possible, since each defined map adds one retained digit. E_M=empty
therefore excludes every initial width below 2L. A legal S source of
width 2L already enters at time zero; the construction in Section 5
additionally attains positive-time entry at that width. Hence

    minimum initial entry width B=148308,
    sharp actual conditional first-entry bound D=5.

Let c=2L-D=148303>0. If a trajectory from width n reaches outside
depth d>=2, strip its first S occurrence at time j, where 0<=j<=5.
The residual initial width is n'=n+j-2L<=n-c<n. Exact stationary
padding is

    Q(S[C])=S[Q(C)]

when the inner first sum fits. If it overflows, the outer S block
loses its last pair by a unit change. No recovery means that overflow
cannot occur before the selected later depth event. The residual thus
has a defined trajectory reaching depth d-1. Strong induction on n,
starting with the exact threshold B for depth one, gives

    depth>=d>=1 implies n>=148308+148303(d-1).          (6)

Initial S stacks are included through j=0. The domain distinction in
padding matters: an exterior map can exist even when its inner map
does not. The no-recovery argument, rather than an incorrect domain
equivalence, justifies stripping through the required segment.

For any fixed finite seed, (6) bounds outside S-depth. A compatible
positive-block return could be lifted repeatedly to unbounded depth,
so it cannot exist at any width. Equality in (6) for all d is not
asserted. Nor does this exclude an infinite Q trajectory that avoids
S or has bounded S-depth.

## 7. General fifth-entry centers and varying return times

The fixed-base exclusion leaves a reusable general calculation. Assume
the same D5 short-horizon classification, odd m>=3, and L>=3. At a
possible short-boundary fifth entry, the two-digit source center [x,y]
of the row into P1 has t=x+y. Its terminal state is
(a,1-a,e,f,1-e+f). First closure forces

    r=t-b(1-a) in [0,2m-1], f=1 if r>=m and 0 otherwise,
    W=2r+1-2mf.

The center in P1 is [W+e-f,W,1-e+f]. Its outside sum is W+1,
independent of e,f. In the final map to S the first center digits are
[W+1,2W-b*delta,W+1+delta], delta=[W>m]. The required final first
carry is zero exactly for odd 1<=W<=2m-3. The resulting width-four
residual is

    K4(W)=2W(b+1)^2+(2-delta)b^2+3+delta.              (7)

All these local possibilities can be realized in the last two center
calculations. This is not full-root reachability of a five-map chain.
There are m-1 distinct residuals. Together with the m width-three
fourth-entry centers K3(T)=2T(b+1)+1, odd 1<=T<=2m-1, they give
2m-1 vertices, distinguished by retained width as well as value.

Follow actual Q from a vertex of width d=3 or 4 and record only its
first S entry. If the stripped residual has width e=3 or 4, the edge
takes exactly 2L+e-d maps. The earlier horizon is tested first; S
persistence at the next horizon is not a second first-entry edge.
The graph is functional. Around a cycle of r edges, widths telescope,
so total time is 2Lr. Padding lifts such a cycle to unbounded depth.
Conversely, repeated stripping of an unbounded-depth finite-seed orbit
reduces its initial width by at least 2L-5 until it reaches this finite
graph. An infinite walk must repeat a full vertex, giving a cycle.

If the graph is acyclic and its longest path has H edges, the same
width descent proves depth<=H+1+floor(n/(2L-5)), and depth>=H+2
implies n>=2L+(2L-5)(depth-H-2). These assertions are conditional on
the stated structural premises and graph acyclicity. In base 224691,
Section 4 already proves that every small vertex lacks an entry edge;
no enumeration of its 224689 vertices is needed for (6).

## 8. Evidence, failed routes, and limits

The fourth-entry exclusion is supported by a complete new raw product,
a separate-equation checker, and separate researcher reconstruction.
The fifth-entry exclusion uses all 448 frozen terminals and complete
last edges, with literal center arithmetic and a separate review. The
actual fifth-entry construction has complete digit reconstruction rather
than only prefix tests. The mixed-width formulas have 40 unbounded
affine cases with 1040 checked inequalities and 224632 finite local
controls. Its new base-147 width-four graph control has 72 vertices
and zero edges; no universal acyclicity conclusion follows from it.

The failed inferences are retained: the old fourth-predecessor witness
did not automatically close; global D4 cannot be assumed in the
exceptional base; checking one short horizon does not settle their
union; a locally feasible center need not have a root history; varying
vertex widths change individual edge durations; and domain failure
inside padding cannot be ignored. The m=1 endpoint is explicitly
outside the general local formula's stated range: its largest W can
remain valid, so the m>=3 hypothesis is necessary.

The fixed-base proof removes one genuine finite-center obstruction
from the previous research frontier. It leaves other valuation-three
finite-center questions, the reset after a later critical site, higher
valuations, and auxiliary persistence outside unbounded stationary depth
open. There is no claim of mathematical novelty or proof-assistant
formalization. The research goal remains active.

## 9. Sources and reproducibility

The principal dependencies and complete artifacts are:

* [Frozen five-row continuation](odd-valuation-three-five-row-research-continuation.md)
  and [exceptional complete-root product](odd-valuation-three-exceptional-depth.md).
* [Fourth-entry exclusion](odd-valuation-three-exceptional-fourth-entry.md)
  and [separate review](odd-valuation-three-exceptional-fourth-entry-review.md).
* [Fifth-entry exclusion](odd-valuation-three-exceptional-horizon-five-centers.md)
  and [separate review](odd-valuation-three-exceptional-horizon-five-centers-review.md).
* [Actual fifth-entry source and certificate](odd-valuation-three-actual-fifth-entry.md).
* [Full fixed-base composition proof](odd-valuation-three-exceptional-growth-completion.md).
* [General mixed-width center theorem](odd-valuation-three-five-step-center-graph.md).
* [General boundary induction criterion](odd-higher-valuation-short-entry-review.md)
  and [exact stationary padding](auxiliary-stationary-rays.md).

Each topic links its producer, checker, exact reports, and reproduction
command. New evidence preserves the frozen predecessor checkpoint's
2346 direct non-overview bindings and 2331 distinct non-overview paths.
The historical tests remain 1254 plus prior deltas [28,21,14,7]; they
are not rerun or counted as new checks. The new integration checkpoint
records the exact inventory delta, review roles, source hashes, and
the scope of every claim.
