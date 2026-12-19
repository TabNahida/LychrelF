# Independent review of arithmetic pruning for center-return graphs

The [arithmetic refinement](odd-center-return-arithmetic.md) and its
[implementation](../lychrelf/odd_center_return_sieve.py) pass this
independent review. This note checks the arithmetic refinement of the D4
[center-return theorem](odd-valuation-three-center-return-reduction.md),
and derives the corresponding limitation and extension for the D5
[mixed-width graph](odd-valuation-three-five-step-center-graph.md).
It assumes their exact padding, center-family, and first-entry
hypotheses. It does not infer those hypotheses from modular arithmetic.

## 1. The critical-root and shell-sum assertions are valid

Write b=2m+1, with m odd. The ordinary root coordinate starts at
2m+7 modulo N=4m+9 and evolves by multiplication by -2. Critical
A and D coordinates are 3m+6 and m+3. If 3 divides m, reduction
modulo 3 is compatible with reduction modulo N; the initial coordinate
is 1, multiplication by -2 preserves 1, and both critical coordinates
are 0. Thus a root that reaches a critical site has gcd(3,m)=1.
Uniqueness of the critical site is stronger than this argument needs.

Let sigma be the sum of the L radial symbols in S. Since b is 1
modulo b-1, any digit splitting of S[c] satisfies

    value(S[c]) = c+sigma modulo b-1.

Every defined retained-width Q step satisfies Q(x)=4x+1 modulo b-1.
Apply the exact padding identity Q(S[c])=S[Q(c)] to any center with
a defined step, for instance c=0 at positive retained width. Its two
sides have residues 4c+4sigma+1 and 4c+sigma+1. Therefore

    3sigma=0 modulo 2m.

The critical-root argument makes 3 invertible modulo 2m, and hence
sigma=0 modulo 2m. In particular sigma=0 modulo m, as proposed.
This argument requires the all-center exact padding identity; a
stationary prefix with no known defined padded center is insufficient.

## 2. A conserved width-normalized residue

For every fixed width n, reversal preserves value modulo m. Hence

    Q(x)=4x+1 modulo m,
    3Q(x)+1=4(3x+1) modulo m.

As m is odd, 4 is invertible. Define

    I(x,n)=4^(-n)(3x+1) modulo m.

Every defined Q step preserves I, including steps whose highest
retained digit is zero. Stripping a surrounding S block leaves the
value unchanged modulo m and reduces retained width by 2L, so it
multiplies I by

    a=4^(2L) modulo m.

This invariant is independent of D4 or D5. Those temporal theorems
are needed to say which residual states belong to the finite graph.

## 3. D4 is a subgraph of a permutation

For q_T=2T(b+1)+1 at width three,

    q_T=4T+1 modulo m,
    I(q_T,3)=4^(-2)(3T+1) modulo m.

Every actual edge T->U therefore satisfies

    3U+1=a(3T+1) modulo m,
    U=aT+(a-1)/3 modulo m.

Division by 3 here means multiplication by its modular inverse. The
m odd labels 1,3,...,2m-1 represent every residue modulo m exactly
once. Multiplication by 3 and addition of 1 are bijective. Consequently
the arithmetic target is a permutation of the actual label set, and
each actual edge must be that permutation edge. In particular the
actual graph is injective as well as functional.

Let z=3T+1, g=gcd(z,m), and d=m/g. Writing z=gu with u a unit
modulo d shows that the permutation orbit length is

    ell(T)=ord_d(a)
          =ord_d(2)/gcd(ord_d(2),4L).

Use ord_1(a)=ord_1(2)=1. There are phi(d) residues with this value
of d, all partitioned into orbits of the displayed length. Thus the
total number of arithmetic orbits is exactly

    sum over d|m of phi(d)/ord_d(a).

Every actual directed cycle must be an entire arithmetic orbit.
Certifying one absent outgoing edge in each orbit excludes all cycles.
If a chosen vertex has an actual outgoing edge, it is necessary to
continue until a missing edge is found or the entire orbit is verified;
testing one arbitrarily chosen vertex is not itself a certificate.

If every orbit is broken, the longest actual path H obeys the sharper
bound H<=ord_m(a)-1. The order modulo a divisor divides the order
modulo m, and a proper subgraph of a cyclic orbit of length ell has
at most ell-1 consecutive edges. The D4 depth bound becomes

    depth <= ord_m(a)+floor(n/(2L-4)).

The modular result alone does not guarantee any orbit is broken.
In particular a=1 leaves m possible self-loops, requiring m separate
edge exclusions; the arithmetic refinement can have no computational
benefit in that case. The fixed-point count in general is gcd(a-1,m).

## 4. D5 gives a quotient permutation with fibers of size at most two

Use the three- and four-digit kernels K3(T) and K4(W) from the D5
note. Their residues modulo m are

    K3(T)=4T+1,
    K4(W)=8W+5.

The latter is independent of the piecewise carry delta. Scale the
invariant I by the unit 32, obtaining the especially simple labels

    z(3,T)=2(3T+1),
    z(4,W)=3W+2 modulo m.

Every actual mixed-width edge satisfies z_target=a*z_source. This
also follows directly from its duration 2L+e-d; the width correction
in I removes the extra e-d factor.

The width-three vertices represent every residue. The width-four
labels W=1,3,...,2m-3 omit only W=2m-1=-1 modulo m, and therefore
represent every residue except z=-1. Each residue fiber contains two
vertices except the fiber at -1, which contains one.

Thus D5 is not generally a subgraph of a permutation on its 2m-1
vertices. Distinct width states can merge. Rejecting one vertex per
arithmetic orbit does not exclude a cycle using the other width state.
Rejecting every outgoing edge in one complete fiber per arithmetic
orbit is sufficient. More generally, select one fiber and inspect the
partial first-return map on its one or two vertices after one complete
arithmetic lap. All cycles over that arithmetic orbit correspond
exactly to cycles of this partial map.

A simple directed cycle over an arithmetic orbit of length ell has
length ell or 2ell: it visits each fiber the same number of times and
no fiber has more than two vertices. On the orbit containing -1 only
length ell is possible. If the graph is acyclic, any path confined
to such an orbit has at most 2ell-1 edges, or 2ell-2 for the orbit
containing -1. In particular the uniform bound H<=2ord_m(a)-1 is
valid. This yields the D5 consequence

    depth <= 2ord_m(a)+floor(n/(2L-5)).

These are conditional depth estimates. They do not show universal
acyclicity, termination of Q paths avoiding S, or an ordinary Lychrel
construction.

## 5. Independent finite controls

The companion
[arithmetic review script](../scripts/review_odd_center_return_arithmetic.py)
checks the quotient permutations, divisor-order orbit count, mixed-width
fibers, and the conserved invariant using independently implemented
fixed-width reversal. It does not replay historical large root or
inverse-prefix products, or claim new actual center-return edges.
Its report records the precise bounded domains separately from the
unbounded proofs above.

The independent run checks 2672 pairs (m,L), covering 669328 permutation
labels and 81244 complete arithmetic orbits. It exhausts 12755
retained-width inputs in bases 3,7,11,15,19 and widths one through
three: 6435 defined Q steps satisfy the invariant; the remaining 6320
fail the first-sum domain condition. Parameters divisible by three are
included in this last check because the Q invariant itself does not
need division by three.

Implementation review confirms that `forced_target` asserts only a
necessary target, `uncovered_cycles` treats supplied absences as caller
premises, and `path_bound` returns an unresolved `None` while a whole
arithmetic orbit survives. Its cyclic scan counts outgoing edges rather
than vertices, so an orbit of length ell with one cut yields ell-1,
and all edges cut yields zero. Independent direct geometric iteration
checks the targets over all qualifying odd m from 5 through 101 and
L from 3 through 10. Exhausting every cut subset for m=5,7,11 and
L=3,4,5,6 compares the API's result with literal directed walks.

No mathematical flaw or implementation discrepancy was found. The
parent note correctly limits the simple permutation sieve to D4 and
states the two-vertex-fiber distinction for D5. This review does not
replay or certify the separate seven-base literal center census.
