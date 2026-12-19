# Base-26 recurrent exterior constraints and an exact center reduction

## 1. Results and scope

The selected spatial cycle in
[the compatible temporal-head theorem](compatible-temporal-heads.md#5-a-contrasting-base-26-route-and-its-current-obstruction)
gives two different center problems. They must be distinguished:

* The **narrow** maps fix the second addition's terminal carry to one.
* The **broad** maps retain both second terminal carries.

This package proves the following all-width statements.

1. For the narrow maps, a source with at least two retained digits that
   survives six maps has exterior pair sum 16 in phase 0 or 20 in phase 1.
   An infinite narrow orbit has exterior symbols alternating 16 and 20
   from its first step. Five maps are insufficient: an exact finite
   example attains that bound with an incorrect exterior symbol.
2. Every narrow fixed growth return that adds any positive number of
   selected 11-pair blocks has an exact equivalent problem after removing
   one exterior pair. The new maps are the explicit A/B maps in Section 4,
   and the growth block is rotated by one pair. Infinite narrow finite-seed
   orbits also correspond exactly to infinite A/B finite-seed orbits.
3. This exterior rigidity stops at the next pair: a width-5 narrow source
   has second pair 40 at both ends of a successful 22-map segment, but that
   pair changes in between. This is an actual finite-center witness, not
   merely a cycle in a relaxed graph.
4. For the broad maps, every infinite exterior path enters a specific
   ten-vertex phase-symbol component within three maps after an exterior
   pair exists. This gives a necessary five-symbol phase-0 relation.
   It does not force the narrow 16/20 cycle. A width-2 broad source
   explicitly violates the narrow six-map implication.

No finite seed with infinite survival, ordinary Lychrel number, complete
classification of growth returns, or universal termination is established.
The narrow reduction is an exact reformulation, not a termination proof.

The predecessor is `results/interface_checkpoint_verification.json`,
SHA-256 `1562310819206ba3f5e84a857aaf4f34bb99bd932b2ac24d7fc1b216abcd04bc`.
All 1,389 non-overview bindings are preserved. This package adds new files;
it does not modify the frozen compatible-head theorem or its old scout.

## 2. Maps, retained widths, and exact local columns

All reversals retain the stated width, including leading zeros. Write
M=26^n and R=R_n. For q=(a,d,e,f,k), define

    h=c+R(c)+a-dM,
    z=h+R(h)+e,
    G_q(c,n)=((k-f)M+z,n+1),

with both domains 0<=h<M and fM<=z<(f+1)M. The narrow phase states are

    q0=(0,0,0,1,13),       q1=(1,0,0,1,1).

For the broad problem replace each state by its two branches

    q0f=(0,0,0,f,12+f),    q1f=(1,0,0,f,f),    f=0,1.

Their union has the exact arithmetic form

    F_p(c,n)=(K_p M+h+R(h),n+1),
    h=c+R(c)+p<M,         K_0=12, K_1=0.

There is no second-terminal-carry restriction in F_p. The two branches
are disjoint on their domains and agree with this common formula.

A radial word records opposite digit sums, outside inward, and the
unpaired middle digit when the width is odd. Write `s[C]` for an exterior
pair sum s around a retained center C; this denotes radial equality,
not a prescribed split of s into its two digits. The first addition
depends only on these pair sums and the middle digit, so every realization
of a radial word has the same subsequent value.

For a current boundary q and a consumed pair sum s, introduce inward
carry bits A,D,E,F. The four column digits are

    u=s+a-26A,           v=s+D-26d,
    low=u+v+e-26E,       high=u+v+F-26f.

All four must lie in 0..25. The emitted pair is low+k and the inward
boundary is (A,D,E,F,high). These equations are exact necessary local
conditions for every actual map. An arbitrary path satisfying them may
still fail to close at a finite middle; no converse realization theorem
for the projected symbol graph is used.

For each choice of narrow, broad, or stripped boundaries, enumerate all
51 input pair sums and every legal local carry assignment. Project an
edge to `(phase,input)->(1-phase,output)` while retaining the complete
carry-labelled relation in the certificate.

## 3. Narrow exterior rigidity, with a sharp threshold

The complete narrow relation has 103 carry-labelled edges and 53 distinct
phase-symbol edges. Its only cyclic component is

    (0,16) -> (1,20) -> (0,16).

Neither vertex has any other predecessor in the complete relation.
Therefore these two vertices are also the entire set with an infinite
symbol continuation. All other vertices have an exact finite rank:
sinks have rank zero and each other rank is one plus the largest successor
rank. The maximum is five. The certificate stores all 100 dead-vertex
ranks, including symbols with no outgoing edge.

Every successful map of a source of width at least two supplies one edge,
and its increased width still has an exterior pair. Six successful maps
would give a path of length six, which cannot start at a rank-at-most-five
vertex. This proves the first implication in Section 1 without bounding
the center width. An infinite trajectory cannot depart from the two live
vertices. More strongly, any finite segment ending at either live vertex
has occupied the alternating live cycle throughout: apply the unique
predecessor property backward at each step.

The threshold six is sharp for actual centers. Starting in phase 0 with
value 17 and retained width 2, the exterior path is

    17 -> 21 -> 18 -> 24 -> 24 -> 36.

Exactly five maps succeed and the sixth fails. This realizes the maximum
dead rank; it is not just a longest path in the relaxation.

Widths zero and one have no initial exterior pair, so they are handled
separately by all 54 phase/source cases. Their maximum numbers of successful
maps are, respectively, 0 and 4 in phase 0, and 0 and 6 in phase 1.
In particular none can have a 22k-map growth return for positive k or an
infinite narrow orbit. These are explicit boundary cases, not a width
cutoff in the exterior theorem.

## 4. Exact stripping of the forced exterior pair

Keeping only the stable edges of Section 3 leaves precisely these inward
boundary choices:

    16 -> 20:  (0,1,1,f,7+f),     f=0,1;
    20 -> 16:  (0,0,1,f,15+f),    f=0,1.

Both terminal carries must be retained after stripping. The constants
k-f cancel the branch dependence. The exact stripped maps are therefore

    A(c,n)=(7M+h+R(h)+1,n+1),
       h=c+R(c)-M,      domain c+R(c)>=M;

    B(c,n)=(15M+h+R(h)+1,n+1),
       h=c+R(c),        domain c+R(c)<M.

In A, h<M follows automatically from c+R(c)<=2M-2. In both maps h is
nonnegative on the displayed domain. Because h+R(h)+1 lies between 1
and 2M-1, its two terminal-carry branches cover the whole second addition.
These formulas also apply at n=0: A is undefined and B is defined.

The exact local identities, including their domains, are:

    G_q0(16[C]) has exterior 20  iff A(C) is defined;
    on that branch, G_q0(16[C]) = 20[A(C)] radially;

    G_q1(20[C]) has exterior 16  iff B(C) is defined;
    on that branch, G_q1(20[C]) = 16[B(C)] radially.

For completeness, the surrounding narrow map itself is defined for every
center C in these two displays. If A is undefined, the first display's
output exterior is 19; if B is undefined, the second display's exterior
is 17. Thus it would be incorrect to identify the entire surrounding
map's domain with the stripped domain. The domain equivalence includes
the requirement that the output exterior remain on the stable cycle.

One can also see this directly in the columns. For `16[C]` under q0,
the first low digit is 16 and the first high digit is 16+D. The second
low output is 6+D, so adding the exterior pending digit 13 gives 19+D.
The desired output 20 forces D=1, producing A's first-overflow condition.
The remaining high second digit is 7+f. For `20[C]` under q1, the first
digits are 21 and 20+D, and the second low output is 15+D. Adding the
pending digit 1 gives 16+D; the desired output 16 forces D=0 and produces
B. The remaining high digit is 15+f. This derives every stripped state
and explains the phase-dependent first-overflow conditions.

The selected growth blocks and their rotations are

    S0=(16,40,31,31,35,16,26,34,26,19,6),
    S1=(20,12,16,24,31,28,10,19,19,15,26),

    T0=(40,31,31,35,16,26,34,26,19,6,16),
    T1=(12,16,24,31,28,10,19,19,15,26,20).

Let H_p be one pair of narrow maps starting in phase p, and J_p one pair
of stripped maps starting with A for p=0 or B for p=1. Let
sigma_0=16 and sigma_1=20. For every k>=1, a narrow fixed growth return

    H_p^(11k)(C) = S_p^k[C]

exists exactly when C=sigma_p[X] and

    J_p^(11k)(X) = T_p^k[X].

To prove necessity, widths zero and one are excluded by the boundary
calculation. The final outer pair is sigma_p, so the unique-predecessor
argument forces every exterior edge to remain stable. Strip those edges
one at a time using the exact identities. Finally,

    remove_first_pair(S_p^k[sigma_p[X]]) = T_p^k[X]

because S_p=sigma_p V_p and T_p=V_p sigma_p. Conversely, wrap every
stripped phase in the appropriate sigma and use the same local identities
forward. This proves both the domains and the final radial word, for all
center widths and all positive k. It also proves the analogous conjugacy
for any collection of normalized return edges whose source and residual
target both carry the stable exterior pair.

For infinite orbits, Section 3 forces the stable pair at every time in the
narrow problem, so stripping gives an infinite A/B orbit. Conversely,
wrapping any infinite A/B orbit gives an infinite narrow orbit. Finite
width is preserved, with a difference of two digits. This equivalence does
not assert existence on either side.

## 5. Why the next pair cannot be forced in the same way

The stripped phase-symbol graph has 204 carry-labelled edges, 105 distinct
edges, and a cyclic component of 24 vertices. At phase 0 the two-map
projection's cyclic symbols are

    {25,26,27,28,30,31,32,33,34,38,39,40}.

The source with low-first digits

    [16,25,4,15,0],       value 267010, retained width 5,

has radial pairs (16,40) and middle digit 4. It survives 22 narrow maps,
with exterior 16/20 throughout. At even times its second pair is:

| Successful maps | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Second pair | 40 | 38 | 32 | 32 | 33 | 38 | 31 | 30 | 25 | 31 | 28 | 40 |

The final value is 9932292098836147145945587854984350085 at retained width
27. The certificate retains every intermediate value, width, radial word,
and middle digit; the independent validator replays ordinary digit-column
addition and requires both terminal carries at each step.

Consequently, neither an odd number (eleven) of two-map updates nor equal
second-pair endpoints can force that coordinate to be stationary. The
example does not have a full S0 growth return, so it does not disprove a
stronger argument using all eleven prescribed output pairs. It rules out
the attempted induction that repeats only the first-pair predecessor
argument at the next coordinate.

## 6. The broad recurrent exterior relation

Retaining both terminal carries produces 204 carry-labelled edges and
105 distinct phase-symbol edges. There is one cyclic component:

    phase 0: {3,4,13,15,16};
    phase 1: {13,14,18,19,20}.

The seven additional vertices admitting infinite projected continuations
are

    (0,0), (0,1), (1,0), (1,1), (1,6), (1,7), (1,12).

Their live successors, including the cyclic destinations, are exactly

    (0,0)  -> (1,12), (1,13)
    (0,1)  -> (1,14)
    (1,0)  -> (0,1)
    (1,1)  -> (0,3), (0,4)
    (1,6)  -> (0,13)
    (1,7)  -> (0,15), (0,16)
    (1,12) -> (0,1).

Every live path enters the cyclic component within three maps. Every
nonlive vertex has finite rank at most six. Thus seven successful maps
from a source with at least two retained digits require the initial
phase-symbol vertex to be among these seventeen. An infinite actual
orbit must stay in the live set and hence enters the ten-vertex component
within three maps. If a hypothetical orbit starts with fewer than two
digits, apply this implication once its increasing width first reaches
two. These are all-width necessary conditions, not finite-center closure
conditions or an existence result.

Inside the component the phase-0 two-map relation is

| Input pair | Possible pair two maps later |
| ---: | :--- |
| 3 | 13, 15 |
| 4 | 16 |
| 13 | 3, 4 |
| 15 | 13 |
| 16 | 15, 16 |

In particular, 16/20 has additional predecessors in the full broad
relation: `(0,4)->(1,20)` and `(1,7)->(0,16)`. The latter predecessor is
upstream of the cyclic component; the former is inside it. The narrow
unique-predecessor proof cannot be reused after adjoining the missing
terminal-carry branches.

This difference is realized by a finite center, not only by the projected
graph. Broad phase 0 starting from value 4 at retained width 2 succeeds
seven times, with exterior sequence

    4 -> 20 -> 16 -> 19 -> 15 -> 17 -> 10 -> 33,

then fails. Its first second-terminal-carry choice is zero. It violates
the narrow six-map conclusion and would be omitted by the earlier
fixed-carry scout. Any broad all-width return analysis must retain these
branches and correlations between spatial coordinates.

## 7. Verification and reproducibility

The producer uses quotient/remainder carry transitions and Tarjan SCCs.
The independent validator enumerates all sixteen Boolean inward-carry
assignments, computes transitive closure to reconstruct cyclic components,
and removes sinks in reverse topological order to check every finite rank.
It reconstructs all three complete labelled relations, verifies the narrow
unique-predecessor property, and checks every broad precycle rank.

The algebraic stripping proof is supported by independent literal controls
on all 2,808 phase/radial centers at widths zero through three, including
cases where the surrounding map succeeds but the stable branch fails.
These controls check the implementation; the all-width result follows
from the local column identities and the exact graph ranks. The 54 small
boundary cases and all three displayed trajectory witnesses are also
independently replayed. No solver UNSAT result is used.

Run from the repository root:

    python3 scripts/certify_base26_recurrent_centers.py
    python3 scripts/validate_base26_recurrent_centers.py
    python3 -m unittest discover -s tests -p 'test_base26_recurrent_centers.py'

The saved evidence is
`results/base26_recurrent_centers_certificate.json.gz` and
`results/base26_recurrent_centers_validation.json`. Adversarial tests reject
an omitted carry-zero branch, a missing broad predecessor, an incorrect
dead rank, a corrupted literal witness, and inflated domain/existence
claims. This package neither raises the old width-eight search cap nor
treats a projected recurrent component as a finite-center realization.
