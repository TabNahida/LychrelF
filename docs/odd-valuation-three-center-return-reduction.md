# Reducing stationary growth to a finite three-digit return graph

## Status and purpose

This is a new root-authored mathematical reduction, with exact finite
controls in the companion script. Separate end-to-end mathematical
review is not yet recorded. It builds on the frozen uniform four-row
theorem and the newly derived
[fourth-entry center filter](odd-valuation-three-fourth-entry-center-filter.md).
It does not assert that the finite graph below is acyclic in every base.

The reduction is relevant to a finite-seed construction: a cycle in
this graph would give an actual indefinitely defined auxiliary Q orbit.
Ordinary reverse-and-add would still require a separate exterior
embedding and a proof of nonpalindromicity.

## 1. Explicit hypotheses

Fix a stationary-positive, single-critical valuation-three odd base
b=2m+1, and a stationary radial root word S of L pairs, with L>=3.
Use the retained-width map

    Q_b(c,n)=(v+R_n(v)+1,n+1), v=c+R_n(c)<b^n.

Assume the following already proved prefix and center facts for this base:

1. Every complete five-edge necessary chain into S has penultimate S.
   Actual first entry from width at least 2L takes at most four maps,
   and loss followed by recovery is impossible.
2. A source of width 2L-1 can first enter only at time four, through P1.
3. At such an entry the literal residual center, of retained width three,
   is

       q_T=2T(b+1)+1, T=1,3,...,2m-1.

4. Exact stationary padding holds: Q(S[c])=S[Q(c)] while the inner map
   is defined; an inner first-sum overflow changes the last pair of S.

The frozen large-base theorem supplies the first two hypotheses for
m>=786433. The center-filter note supplies the third. The fourth is
the all-positive-odd-base padding theorem. Other separately verified
bases, including base3507, can satisfy the same hypotheses.

The center filter asserts every T is locally possible but does not
claim that every corresponding complete root path exists. The graph
deliberately includes the entire necessary center family.

## 2. The finite graph and its exact edge meaning

Let V be the m odd parameters in [1,2m-1]. For each T, start the
literal retained-width trajectory from (q_T,3) and attempt exactly 2L
maps. Put an edge T->U precisely if all these maps are defined and

    Q_b^(2L)(q_T,3)=S[q_U],

where equality means the exact exterior radial word S and literal
three-digit residual q_U. A vertex has at most one outgoing edge.

This is a finite decision procedure. Literal additions decide all
definedness conditions, the final radial sums decide S, and
U=(residual-1)/(2(b+1)) must be an odd integer in the vertex interval.
An invalid U at a true S occurrence contradicts the center-filter
hypotheses rather than being a branch that may silently be dropped.

Every S occurrence from q_T has its first occurrence at exactly time
2L. Indeed its width first reaches 2L-1 after 2L-4 maps, and the
boundary hypothesis then permits only four further maps. A shorter
defined trajectory cannot already have S. If no edge exists, q_T
never acquires S, even if its Q trajectory continues beyond time 2L.

The identity q_T=Q_b(T,2) holds literally: the first sum of the width-two
source [T,0] has digits [T,T], and the next incremented sum is q_T.
This supplies explicit short predecessors but is not a termination
argument. A preliminary 128-map experiment in base3507 left 1689 of
1753 such centers still defined; stopping those paths at the experiment
limit would not establish that they never acquire S.

## 3. A directed cycle is a real auxiliary growth construction

Suppose T_0->T_1->...->T_r=T_0 is a directed cycle. Each edge is a
literal 2L-map defined trajectory. Exact padding lifts the next edge
inside every already acquired S block. Induction gives

    Q_b^(2Lr)(q_(T_0),3)=S^r[q_(T_0)].

Repeating the same lifted finite sequence yields an indefinitely
defined Q orbit from the fixed finite seed q_(T_0). The equalities
preserve radial exteriors and literal centers; the chosen exterior
digit split need not be identical because reverse-and-add depends on
opposite-digit sums and the center. No finite-sampling inference is
used in this implication.

This is a sufficient auxiliary construction only. No cycle has been
found by this note, and no ordinary Lychrel number is inferred.

## 4. Acyclicity controls every initial width

Conversely, suppose an actual trajectory from a finite initial width
has unbounded outside S-depth. Once its first S appears, no recovery
allows every intermediate map leading to a later S occurrence to be
stripped exactly. An inner overflow would remove S and therefore
prevent any later occurrence. The residual is an actual Q trajectory.

If its current initial width n is at least 2L, first entry at j<=4
leaves residual initial width

    n'=n+j-2L<=n-(2L-4).

This is a positive decrease because L>=3. Repeat until the residual
initial width is less than 2L. At that width any first S entry must
cross width 2L-1 and then enter four maps later. The residual is one
of the q_T, by the center filter. Unbounded remaining depth forces
arbitrarily many consecutive graph edges. A finite functional graph
with arbitrarily long walks has a directed cycle.

Thus a cycle exists if and only if some Q trajectory from a finite seed
has unbounded S-depth under the stated hypotheses. This does not decide
whether a trajectory avoiding S can survive forever.

If the graph is acyclic, let H be its longest number of consecutive
edges. Then H<=m-1. A q_T trajectory has S-depth at most H. Every
initial width n<2L consequently has depth at most H+1. For general
n, strong induction with c=2L-4 gives the convenient uniform bound

    S-depth <= H+1+floor(n/c).

The induction uses the preceding decrease for n>=2L, and the short-
width bound for n<2L. It includes time-zero S occurrences. In
particular, acyclicity excludes all compatible positive-block-growth
cycles at arbitrary initial widths without requiring the exact minimum
entry width. This is a different sufficient route from determining
the full width-(2L-1) entering language.

The slightly sharper consequence is

    depth>=H+2 => n>=2L+c*(depth-H-2).

It follows by induction from the fact that n<2L cannot exceed H+1,
followed by the same decrease. Neither inequality asserts that its
width bound is attained.

## 5. Computation and current limitations

A direct implementation uses O(m*L^2) elementary digit columns and
O(m+L) working storage when each trajectory is processed separately.
This can still be expensive in a large base. It replaces exponentially
many width-(2L-1) sources by m specified centers; it does not make every
instance computationally small. GPU or CPU parallelism can operate on
independent vertices once the exact edge checker is fixed.

The companion records a complete base147 finite control: all73 centers
are followed to either first undefined map or the full horizon84.
There are25 failures before the horizon and48 surviving trajectories;
none has S at the horizon. A separate complete raw depth-four prefix
product checks the needed entry premise in this base. The general
center theorem is used to interpret the graph; the finite control is
not evidence of universal acyclicity.

Base3507 has an empty graph already as a consequence of its frozen
minimum entry width1391, since every q_T has width3. This is an
imported theorem, not a new exhaustive graph replay. The exploratory
128-map survival counts illustrate why testing only for early failure
would have been an inadequate replacement.

The next tasks are independent review of this reduction and exact graph
evaluation or a symbolic graph invariant in bases for which the broad
prefix theorem is known but the minimum width is not. The ordinary
reverse-and-add objective remains separate and active.
