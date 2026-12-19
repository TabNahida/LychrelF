# An arithmetic permutation behind the stationary center-return graph

## Result and scope

The D4 center graph is a subgraph of an explicit affine permutation.
Consequently a possible directed cycle must contain every vertex of one
arithmetic orbit. One independently certified missing outgoing edge per
orbit excludes all cycles. This gives an exact reduction in the number of
literal trajectories required for an acyclicity certificate. It does not
by itself prove that any edge is missing or that every base is acyclic.

The theorem concerns retained-width auxiliary reverse-and-add. It does not
give a new ordinary Lychrel number. In particular, bounded stationary depth
does not imply termination of auxiliary trajectories that avoid the
stationary word. All finite experiments below are separate from the
all-parameter arithmetic argument.

## 1. Structural premises

Use the definitions and hypotheses of the reviewed
[D4 center-return reduction](odd-valuation-three-center-return-reduction.md).
In particular b=2m+1, m is odd, S is the positive stationary radial word
of L>=3 pairs, and its single-critical valuation-three reference satisfies
the D4 temporal exclusion. The retained-width map is

    v=x+R_n(x)<b^n,
    Q_b(x,n)=(v+R_n(v)+1,n+1).

The graph has the m vertices

    q_T=2T(b+1)+1, width 3, T odd in 1,...,2m-1.

An edge T->U means that all 2L maps are defined and their final state
has exterior S and literal center q_U. The boundary theorem makes this
the only possible first-entry time. It also supplies no recovery and the
padding needed to equate graph cycles with unbounded stationary depth.

The arithmetic result is also valid in any other setting that supplies
these same graph and padding premises and gcd(3,m)=1. Checking an input
base against the arithmetic conditions in the companion module does not
check the structural premises. Base 224691 fails D4 and is explicitly
excluded from the three-digit graph conclusion.

## 2. Why the division by three is legal

Put N=4m+9. The stationary root coordinate starts at 2m+7 and evolves
by multiplication by -2 modulo N. In a critical state the first carry
bits agree and the normalized pending digit is m. Its coordinate is
3m+6 for class A, or m+3 for class D, using the coordinate definition in
[the stationary-ray construction](auxiliary-stationary-rays.md).

If 3 divides m, then 3 divides N, the initial coordinate is 1 modulo
three, and multiplication by -2 preserves that residue. Both possible
critical coordinates are zero modulo three. They cannot be visited.
Thus any reference with a critical site has gcd(3,m)=1. This argument
does not rely on enumerating bases or the length of the reference word.

Let sigma be the sum of the L radial symbols in S. Modulo m, b=1, so
the integer represented by S[C] is sigma+C, independently of the split
of each radial symbol between its two opposite digits. Reversal preserves
an integer modulo m, and every defined Q satisfies

    Q(x)=4x+1 modulo m.                              (1)

Apply the exact padding identity Q(S[C])=S[Q(C)] to any center whose
inner map is defined, for example a width-one zero center. The two sides
of (1) give 4sigma+4C+1=sigma+4C+1 modulo m. Hence 3sigma=0 and,
since three is invertible, sigma=0 modulo m.

Only one defined center is needed for this deduction. No assertion that
the inner and outer Q domains coincide is used.

## 3. Forced target and arithmetic cycles

Iterating (1) for k maps yields

    3 Q^k(x)+1 = 4^k(3x+1) modulo m.

At a graph edge, stripping S changes the value by sigma=0 modulo m.
Furthermore q_T=4T+1 modulo m. Cancelling four gives

    3U+1 = a(3T+1) modulo m,  a=4^(2L) modulo m,
    U = aT+(a-1)/3 modulo m.                         (2)

Every residue modulo the odd m has exactly one odd representative in
1,...,2m-1. Both a and three are units modulo m. Equation (2) therefore
specifies a permutation of all m vertex labels. The true return graph
can only delete edges from this permutation; it cannot choose a different
target. In particular it is injective as well as functional.

The change of coordinates z=3T+1 conjugates the permutation to z->az.
For d=m/gcd(z,m), its orbit length is

    ell(T)=ord_d(a), with ord_1(a)=1.                 (3)

Indeed a^r z=z modulo m is equivalent to a^r=1 modulo d. As z ranges
over all residues, exactly phi(d) values have this denominator d. Thus
the total number of arithmetic cycles is

    sum over d dividing m of phi(d)/ord_d(a).        (4)

Equivalently ord_d(a)=ord_d(2)/gcd(ord_d(2),4L). No factorization is
needed to use the companion's direct permutation decomposition.

## 4. Cutting cycles and bounding depth

Deleting any one edge from a permutation cycle destroys that entire
cycle. A valid certificate can therefore select one or more labels in
each arithmetic orbit and prove that their outgoing graph edges are
absent. An actual undefined Q map before time 2L is one sufficient
witness. A defined trajectory without exterior S at time 2L is another,
using the D4 first-entry theorem. Surviving some shorter time is not a
witness of either an edge or a nonedge.

If all arithmetic cycles are cut, the largest remaining run of consecutive
uncut edges is an upper bound H for the true graph's longest path. In
particular H<=ord_m(a)-1; every orbit has length dividing ord_m(a).
The companion computes the stronger bound from the actual locations of
all certified cuts. It returns an unresolved result when any whole orbit
remains; it never treats an untested vertex as an absent edge.

The inherited depth result then gives, with c=2L-4,

    depth <= H+1+floor(n/c),
    depth>=H+2 implies n>=2L+c*(depth-H-2).

If the whole graph is independently proved empty, H=0 is available and
is stronger than the bound from a smaller cut set. An acyclicity certificate
alone does not prove emptiness, an exact minimum entering width, or
attainment of any displayed inequality.

Some exact arithmetic decompositions are:

| Base b | m | L | a | Cycle lengths and counts | One cut per cycle |
| ---: | ---: | ---: | ---: | --- | ---: |
| 147 | 73 | 42 | 64 | one of length 1; 24 of length 3 | 25 |
| 515 | 257 | 120 | 1 | 257 of length 1 | 257 |
| 2211 | 1105 | 714 | 1 | 1105 of length 1 | 1105 |
| 2291 | 1145 | 264 | 246 | five of length 1; 60 of length 19 | 65 |
| 3507 | 1753 | 696 | 1024 | one of length 1; 24 of length 73 | 25 |

The identity cases explain an essential limitation: arithmetic alone can
provide no trajectory-count reduction when a=1. The 65-versus-1145 and
25-versus-1753 comparisons concern acyclicity, not a proof that every
edge is absent. The complete census is recorded separately.

## 5. Mixed retained widths require a different argument

For the [D5 graph](odd-valuation-three-five-step-center-graph.md), define

    z(3,T)=2(3T+1) modulo m,
    z(4,W)=3W+2 modulo m.

These coordinates equal 32*4^(-d)*(3x+1) for the retained vertex (x,d).
Using the edge duration 2L+e-d gives z_target=a*z_source with the same a.
The width-three vertices cover every residue. The width-four vertices
cover every residue except -1: their odd parameter range omits precisely
W=2m-1. Thus each quotient residue has two actual vertices except the
single width-three vertex above -1.

This is a quotient constraint, not a permutation of the full mixed graph.
Deleting one actual vertex's edge per quotient orbit need not eliminate
a cycle that uses the other vertex above the same residue. A sufficient
cut removes the outgoing edges of every actual vertex above one residue
in each quotient orbit. Alternatively one can compute the partial
first-return map on a chosen fiber of size at most two.

An actual simple cycle above a quotient orbit of length ell has length
ell or 2ell. If the quotient orbit contains -1, only ell is possible,
because that fiber has one vertex. These statements do not establish
acyclicity in a new D5 base. They record why the simpler D4 sieve cannot
be applied unchanged to the exceptional base.

## 6. Reproduction and review

The implementation is
`lychrelf/odd_center_return_sieve.py`. Its arithmetic API only returns
necessary targets, permutation cycles, and graph bounds conditional on
independently established absent edges.

```sh
python3 -B -m unittest tests.test_odd_center_return_sieve
```

The tests compare the Q congruence against complete small retained-word
arithmetic, derive targets by a direct geometric recurrence without
division by three, check actual stationary padding residues, and exhaust
all edge-deletion subsets of a small permutation against literal graph
walks. These computations support implementation correctness; Sections
2--5 are the all-parameter proof.

The [independent review](odd-center-return-arithmetic-review.md) checks the
proof and implementation. It verifies 2672 parameter pairs, 669328 labels,
81244 arithmetic orbits, and 8832 complete edge-deletion subsets. The
[complete census](valthree-mixed-center-census.md) supplies a separate
reference in seven qualifying bases.

The smaller certificate in `scripts/certify_odd_center_return_sieve.py`
uses that census only to select inexpensive labels, then recomputes every
chosen trajectory with the earlier integer-reversal engine. It reconstructs
25, 65, and 25 absent edges in bases 147, 2291, and 3507, respectively.
Of these 115 witnesses, 105 fail before their horizon and ten survive
but fail the exact S-prefix check at the prescribed horizon. Every
arithmetic cycle is cut. The reconstruction checks 1776044 addition
columns, and proves acyclicity without treating the unselected vertices
as missing edges. Its report is `results/odd_center_return_sieve.json`.

```sh
python3 -B scripts/certify_odd_center_return_sieve.py
python3 -B scripts/review_odd_center_return_arithmetic.py
```

This witness selection used the full census; no claim is made that the
cheapest witness locations were known before that computation. Once the
certificate is saved, checking its selected trajectories is sufficient
for acyclicity under the imported D4 premises.
