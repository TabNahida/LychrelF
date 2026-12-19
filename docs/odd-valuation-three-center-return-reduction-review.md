# Independent review of the finite center-return graph reduction

## 1. Reviewed theorem and limits

The [finite center-return reduction](odd-valuation-three-center-return-reduction.md)
passes independent mathematical review and complete reconstruction of
its new arithmetic controls. Under its four explicit D4 hypotheses,
the finite graph on the m centers

    q_T=2T(b+1)+1, retained width 3, T odd in [1,2m-1],

has a directed cycle if and only if some Q trajectory from a finite
seed has unbounded outside S-depth. If the graph is acyclic and H is
its maximum number of consecutive edges, then, with c=2L-4>0,

    depth <= H+1+floor(n/c),
    depth>=H+2 implies n>=2L+c*(depth-H-2).

Here n is the initial retained width, including time-zero occurrences
of S. The graph need not be acyclic in every base. This theorem does
not decide indefinite survival of trajectories that avoid S, and an
auxiliary cycle would still require a separate ordinary reverse-and-add
embedding and nonpalindromicity proof.

The [review checker](../scripts/review_odd_valuation_three_center_return_reduction.py)
does not import the new author script, its frozen column engine, or
its Q routine. It reconstructs the modular reference, all complete
base147 raw layers using direct-input equations, and every recorded
literal trajectory using fixed-width integer reversal. It also
reconstructs the author's new short base3507 experiment. Its saved
[report](../results/odd_valuation_three_center_return_reduction_review.json)
contains exact source bindings.

The endpoint reviewer independently obtained the same base147 counts
in an earlier scratch calculation and separately agreed with the
mathematical reduction. That communication is corroboration; neither
its scratch results nor its code are inputs to this saved checker.

## 2. Why the graph's finite horizon is exact

A q_T source has width 3, and L>=3 implies 3<2L-1. If its trajectory
ever acquires S, it must pass through width 2L-1. This happens after
2L-4 defined maps. The short-boundary hypothesis forces the first
entry to be exactly four maps after that boundary, hence exactly
2L maps after q_T. Earlier acquisition is excluded by the same boundary
theorem; later acquisition would violate its unique permitted horizon.

At that time the retained width is 2L+3. Stripping S leaves exactly
three retained digits, and the reviewed center theorem forces those
digits to be q_U for one of the graph vertices. Thus an edge records
an actual entry and its unique literal residual. Failure of a map
before the horizon, or absence of S at the horizon, proves absence
of an edge. The latter conclusion does not prove later Q failure.

If S is present but the residual is outside the q_U family, the stated
hypotheses or the implementation are wrong. The author's assertion
rejecting this case is necessary; silently omitting that edge would
invalidate the claimed complete graph. The graph can include vertices
whose preceding width-(2L-1) source is not reachable in some other
trajectory: each edge is defined directly from its own finite seed,
so this deliberate inclusion does not create false auxiliary cycles.

## 3. A graph cycle yields a genuinely defined infinite orbit

For an edge T->U, every one of the 2L maps from q_T is defined and
the last state has radial exterior S and literal residual q_U. Exact
padding lifts the next edge inside that exterior. Applying this
argument successively around a cycle of r edges gives

    Q^(2Lr)(q_T,3)=S^r[q_T].

Every intermediate lifted map remains defined because its inner map
does. The identity therefore iterates indefinitely from a fixed finite
seed. Equality of exterior digit splits is unnecessary: both additions
depend only on opposite digit sums and the literal center. The
padding theorem is stated with exactly this radial meaning.

This argument does not assume that a large but finite tested sequence
continues. A cycle is a finite return certificate together with an
all-center padding identity, which supplies the induction.

## 4. Reverse implication and the quantitative width bounds

Suppose a finite-seed trajectory has arbitrarily large S-depth. At its
first S occurrence, strip the exterior block. If an inner first sum
later overflowed, the padding theorem would change the last radial
symbol of that exterior S. No recovery forbids a subsequent S
occurrence. Thus every part of the trajectory leading to later depth
is an actual defined residual Q trajectory.

For residual initial width n>=2L, first entry occurs at j<=4, allowing
j=0. Stripping gives

    n'=n+j-2L <= n-(2L-4)=n-c.

Since c>0, repeated descent eventually reaches an initial width below
2L. Its next entry crosses width 2L-1 and then uses the exact fourth
entry, leaving a q_T residual. Unbounded remaining S-depth would
then give arbitrarily many consecutive graph edges. In a finite graph,
such a walk contains a directed cycle. This proves the reverse
implication without assuming bounded time to entry from arbitrary
small widths before they reach the boundary.

For an acyclic graph, each q_T trajectory has depth at most H, where
H<=m-1. Every source of width n<2L has depth at most H+1, since its
first entry leaves one of these residuals. Strong induction on n,
using the decrease n'<=n-c when n>=2L, gives

    depth <= H+1+floor(n/c).

For the sharper bound, depth>=H+2 first forces n>=2L. If depth is
larger, remove the first S and apply the same implication to the
residual trajectory of depth one less. Each such removal requires
at least c additional initial digits. This proves

    n>=2L+c*(depth-H-2).

Both bounds remain valid if the outer S is eventually lost: depth
after its unrecoverable loss is zero, so only the preceding defined
residual segment matters. Empty residual centers after a time-zero
strip are also permitted by the retained-width Q definition.

## 5. Complete base147 reconstruction

The independent reference starts at w=2m+7=153 modulo N=301 and
iterates w->-2w. Decoding the frozen ordinary coordinate table gives
42 distinct states, no trap, and one critical A state at index 9.
The signed powers of two have size 84 and exclude 5. Thus the base
is stationary-positive and single-critical. Also b+5=152 has exact
2-adic valuation three, and m=73 lies within the frozen P2/P3 theorem.

The new fourth-predecessor computation starts at all 16 depth-four
exterior stacks. For each raw row (a,d,e,f,p), every target bit choice
(A,D,E,F) is retained if the direct-input formula

    2x=y-p-a-D-e+b(A+d+E)

is integral and all five digits p,u,v,low,p_next are in [0,b-1], where

    u=x+a-bA, v=x+D-bd,
    low=u+v+e-bE, p_next=u+v+F-bf.

This differs from the author's imported sum/difference inversion.
Every complete canonical layer hash agrees, with counts

    16,256,800,1344,1936,32,32,256,800,
    192,448,288,288,512,928,320,352,0.

There are 8800 stack occurrences across 18 layers. The first empty
boundary is 17, so the entire fourth-predecessor relation is empty.
Together with the frozen P2/P3 exclusions, this supplies D4 and the
associated horizon-four boundary result in this finite control base.
No all-parameter fourth-predecessor extrapolation is involved.

All 73 center trajectories are reconstructed to their first undefined
map or the full horizon 84. Every recorded trace hash, every horizon
residual, and every presence/absence check for S agrees. There are
25 failures and 48 surviving paths, with zero edges. The complete
defined maps use 417086 elementary addition columns. This graph has
H=0, so the conditional reduction gives in this base

    depth <= 1+floor(n/80),
    depth>=2 implies n>=84+80*(depth-2).

The 48 surviving paths are not declared terminated. Their absence
of S at the exact horizon is what excludes graph edges.

## 6. Failed shortcut and retained limitations

The new 128-map base3507 experiment is independently reconstructed:
all 1753 q_T seeds are checked, the failure histogram and capped-set
hash agree, 64 paths fail, and 1689 remain defined at the limit.
This is a control demonstrating the failure of a quick-termination
strategy. It is not the old large base3507 predecessor product, which
is not rerun. The empty base3507 graph follows instead from its frozen
minimum entry width 1391, greater than each seed's retained width 3.

The reduction is explicitly conditional on D4. Base224691 has a
complete fourth predecessor and therefore is not automatically covered
by this theorem. A later five-row temporal bound must not simply be
substituted into the present horizon, center family, or graph definition.
No infinite family of acyclic graphs has been proved by these controls.

One wording ambiguity in the author draft was corrected before this
review was frozen: unbounded depth concerns a trajectory from a finite
seed, not a trajectory containing only finitely many maps. No
mathematical formula or experiment required correction.

## 7. Preservation and reproduction

All 2300 direct bindings in
results/valuation_three_uniform_checkpoint_verification.json, SHA256
29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee,
are checked before and after the review. The center-filter independent
review and all theorem dependencies are bound by hash. No inherited
document is edited, no historical producer or test suite is rerun,
and no broad base census is performed.

```sh
python3 -B scripts/review_odd_valuation_three_center_return_reduction.py
```

This is a separately implemented arithmetic reconstruction and a
written mathematical review, not proof-assistant formalization.
