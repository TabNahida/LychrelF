# A quantitative prefix potential for quaternary plateau dynamics

## 1. Results and precise scope

For retained-width base-four reversal R_m, write

    h=v+R_m(v)+1,
    P(v,m)=(h+R_m(h),m+1), provided h<4^m.

A radial prefix lists sums of opposite disjoint digit pairs, starting
at the exterior. Its symbols belong to 0,...,6. Leading zeros count
toward m; an odd central digit is not a disjoint pair.

The [temporal-limit theorem](quaternary-temporal-limits.md) proves
coordinatewise convergence along every infinite P orbit. The present
result gives a uniform bound on the number of changes, valid even for
finite trajectories, and quantifies how quickly a complementary Q
embedding must move its boundary inward.

Define

    A_0=0, A_1=3, A_2=7, A_3=9,
    A_r=A_(r-1)+A_(r-3)+2, r>=4.                       (1)

**Prefix potential theorem.** Every radius-r radial prefix has a
computable nonnegative integer potential at most A_r. Along every
successful P map whose source contains r disjoint pairs, the potential
is unchanged if the prefix is unchanged, and strictly decreases if
the prefix changes. Hence that prefix changes at most A_r times during
any finite or infinite trajectory segment for which the pairs exist.

The initial bounds are

    r:    0  1  2  3   4   5   6   7   8    9   10
    A_r:  0  3  7  9  14  23  34  50  75  111  163.

These are proved upper bounds, not claimed optimal ranks. For example,
the complete relaxed radius-two graph has strict rank five, whereas
A_2=7. Correlations discarded between successive first-symbol blocks
explain the slack.

**Moving-head bound.** Consider distinct selected successful P source
times whose words contain a designated block

    H_j 44...,       h_j=length(H_j).

Let N(L) count selected times with h_j<=L, and let m0 be the initial
retained width of the orbit. Then

    N(L) <= A_(L+2)+max(0,2L+4-m0).                    (2)

Only two consecutive fours are required. The heads need not repeat or
have monotone lengths, and the selected times need not be consecutive.
If every counted source already has width at least 2L+4, the second
term is omitted. Counting a final undefined source as well requires
an additional allowance of one.

Let lambda be the real root greater than one of

    lambda^3=lambda^2+1,       1.46557<lambda<1.46558.

Then

    A_r <= 9 lambda^(r-2)-2, r>=1.                    (3)

Consequently an infinite sequence of these selected times must have
unbounded head lengths. More quantitatively, for
M_N=max(h_1,...,h_N),

    N <= 9 lambda^(M_N)-2+max(0,2M_N+4-m0),            (4)
    liminf_(N->infinity) M_N/log(N) >= 1/log(lambda).  (5)

The coefficient in (5) is approximately 2.616 with natural logarithms.
Equation (5) concerns the largest head among the first N observations;
it is not a pointwise lower bound on h_N for nonmonotone heads.
For nondecreasing heads M_N=h_N, so it does become a pointwise
asymptotic lower bound. In particular a schedule whose every late head
is o(log N) is impossible, even when observations are arbitrarily
widely separated in actual P time.

These results constrain the unbounded-head route left open by the
earlier theorem. They do not exclude all unbounded heads, decide P
survival, construct an infinite P seed, or prove an ordinary Lychrel
existence or nonexistence claim.

## 2. Complete local relations and weighted symbol paths

The five complete carry classes and their symbol relations are:

| Class | Complete symbol relation | Self-loop inward classes |
| --- | --- | --- |
| R | 0->{1,2}; 1->{1,3,4}; 2->{2,3}; 3->{3,4} | 1->B, 2->E, 3->T |
| T | 0->{4,5}; 1->{6}; 3->{6} | none |
| B | 3->{0,1}; 4->{1,2}; 5->{0,1,3}; 6->{2,3} | none |
| E | 0->{2,3}; 1->{1,2,4}; 2->{3,4}; 3->{5} | 1->F |
| F | 3->{3}; 4->{4,5}; 5->{3,6} | 3->F, 4->R |

The actual exterior carries always belong to R. Each self-loop's
complete set of inward states is exactly the indicated class, even
when carry choices vary with time and with the omitted interior.
The new independent validator reconstructs all 56 local carry edges
from the two additions rather than importing producer arithmetic.

For a fixed class X, remove the self-loops from its seven-symbol graph.
The result is acyclic. Suppose a length-(r-1) suffix in class Y has
potential at most K_Y(r-1). Give each symbol s the weight

    w_X(s)=K_Y(r-1) if X has the self-loop s with inward class Y,
    w_X(s)=0 otherwise.

A temporal word may remain at a symbol while its suffix changes. The
weight bounds that number of suffix changes. A strict first-symbol
edge costs one additional change. Thus a first-symbol path
s_0,...,s_l has upper cost

    l + sum_(i=0)^l w_X(s_i).                         (6)

The coefficient vectors of all such paths have the following exact
componentwise-maximal envelopes; the child bounds are arbitrary
nonnegative numbers:

    K_T(r) = 1,
    K_B(r) = 2,
    K_E(r) = 3+K_F(r-1),
    K_R(r) = 3+K_T(r-1)+max(K_B(r-1),K_E(r-1)),
    K_F(r) = 2+K_R(r-1)+K_F(r-1),      r>=1,           (7)
    K_X(0)=0 for every class X.

For example, R's maximal weighted paths are 0,1,3,4 and 0,2,3,4.
F's maximal weighted path is 4,5,3. Every other path cost is dominated
coefficientwise by these or by the corresponding displayed envelope.
The certificate stores these symbolic coefficient vectors, so (7) is
checked for arbitrary child values, not inferred from a finite list
of radii.

## 3. Constructing the potential and proving strict decrease

For each class X and radius r>=1 define

    D_X,r(s) = maximum over strict symbol paths starting at s of
               [number of edges + sum of weights after the first vertex].

The empty path has value zero. Equivalently, since the graph is acyclic,

    D_X,r(s)=max(0, max_(s->t, t!=s) [1+w_X(t)+D_X,r(t)]).  (8)

For a word sV of length r set

    Phi_X,r(sV)=D_X,r(s)+Phi_Y,r-1(V)
        if s has a self-loop whose inward class is Y;
    Phi_X,r(sV)=D_X,r(s) otherwise;
    Phi_X,0(empty)=0.                                  (9)

Taking the maximum over all words in (9) gives exactly the weighted
path envelope K_X(r). No finite-center realization is needed: all
seven-symbol words are allowed in this maximization.

Induct on r to prove decrease for every complete relaxed carry path.
If its first symbol changes from s to t, (8) gives

    Phi_X,r(source) >= D_X,r(s)
                    >= 1+w_X(t)+D_X,r(t)
                    >= 1+Phi_X,r(target).              (10)

If its first symbol stays s, that local edge is a self-loop. Its
inward carry belongs to the single complete class Y. The two suffixes
therefore form an allowed class-Y path. The induction hypothesis in
(9) gives equality for an unchanged suffix and strict decrease for a
changed suffix. When there is no first-symbol self-loop, this case
cannot occur. These alternatives prove the claim for every radius.

Every actual finite P map is one of the relaxed paths. Dropping center
acceptance conditions only enlarged the relation, so the potential
applies to actual trajectories with either center parity. Width grows
by one at every successful map; once radius r exists it persists.

Set A_r=K_R(r). From (7), for r>=2,

    A_r=7+K_F(r-2).

For r>=3 the F equation becomes

    K_F(r)=9+K_F(r-1)+K_F(r-3).

Substitution proves (1) for r>=5; r=4 is the direct initial calculation
14=9+3+2. This derives the scalar recurrence without a numerical
extrapolation.

Put Z_r=A_r+2 for r>=1. Then

    Z_1=5, Z_2=9, Z_3=11,
    Z_r=Z_(r-1)+Z_(r-3), r>=4.

The proposed upper bound Z_r<=9 lambda^(r-2) holds in all three
initial cases: lambda<9/5 and lambda>11/9 suffice. The relation
lambda^3=lambda^2+1 then proves it inductively. This proves (3)
exactly; floating-point root approximation is not a proof dependency.

## 4. Counting forbidden observations and moving boundaries

A self-loop of a full radial word must follow the self-loop class
table, even if its terminal class has no continuation. The only
loop labeled 4 is F->R. Class R has no loop labeled 4. Therefore no
self-loop word contains 44, including words ending exactly in 44.

Fix L and r=L+2. Every counted source with h_j<=L and width at least
2r has a radius-r prefix containing 44. Its next successful P map
must change that prefix, and consumes at least one unit of potential.
Distinct selected sources consume distinct map steps, so at most A_r
such observations occur. This also yields a state-dependent bound:
after any source of sufficient width, the number of future counted
successful sources is at most its current Phi_R,r.

Before width 2r is available there are at most max(0,2r-m0) source
times, because width increases by exactly one. Adding this boundary
allowance proves (2). Omitting it would incorrectly use a nonexistent
prefix for short sources. A final state whose next map fails consumes
no potential, which is the reason for the separate final-state +1.

For the first N selected times put L=M_N in (2) and apply (3), obtaining
(4). A bounded M_N would make its right side bounded, so M_N tends to
infinity. Since lambda>1, the logarithm of that right side is
M_N log(lambda)+O(1), proving (5). The conclusion holds in observation
index N; no density assumption on selected P times is used.

Every infinite quaternary auxiliary Q orbit eventually has literal
finite-period growth, by the frozen
[normalization theorem](quaternary-auxiliary-normalization.md).
Its number of exterior radial twos tends to infinity along all
phases. Complementation sends a radial sum s to 6-s, so these become
fours. For a proposed complementary embedding at distinct successful
times in one P orbit, if the Q indices tend to infinity, all
sufficiently late observations satisfy the hypotheses above. If the
Q indices are merely unbounded, the same conclusion applies to an
infinite subsequence whose Q indices tend to infinity. This proves
the quantitative restriction on moving complementary heads.

## 5. Why bounded changes do not bound elapsed time

The potential bounds events, not the lengths of intervening unchanged
runs. The already proved finite family

    V_k=(001)^k 2 (312)^k, width 6k+1,

has a stationary radial prefix (214)^k. The
[buffer lower bound](stationary-plateau-buffers.md) keeps its exterior
symbol equal to 2 through time 3k-1. The
[finite-defect theorem](quaternary-buffer-fronts.md) proves that every
member eventually exits P. An outer sum of 2 always guarantees that
P is defined, so before exit the outer symbol must change. The time
of that change is at least 3k and is unbounded with k, although the
radius-one potential bounds the total number of changes by three.

Independent literal controls for k=1,...,8 give first outer-change
times 11,18,25,32,38,45,52,58. These illustrate the previously proved
all-k argument; no finite fit is used to assert the unbounded delay.
The counterfamily concerns finite trajectories. It does not establish
a delay counterexample among infinite finite-seed P orbits, whose
existence is still unresolved.

Other failed strengthenings are avoided explicitly: a small final
head can follow earlier large heads, so M_N cannot be replaced by
h_N without monotonicity; a rank bound does not control waiting time;
and a logarithmic lower bound does not exclude faster moving heads.

## 6. Independent checks and reproduction

The producer derives weighted-path envelopes by enumerating all
strict symbol paths. The independent validator reconstructs the
column relation with quotient/remainder arithmetic, obtains symbolic
envelopes by iterative coefficient-vector propagation, and computes
weighted ranks with a separate finite path enumeration. It checks all
56 local edges, all six loop-class transitions, and every symbolic
coefficient frontier. These finite local identities support the
all-radius induction in Sections 2--3.

Additional controls reconstruct all relaxed root prefix relations at
radii one through five, compare every edge and potential by exact
digests, verify strict decrease on every changed edge, and exclude
44 from every self-loop. Sixty-five rank-table rows are arithmetic
controls on the closed recurrence. Direct digit-list arithmetic
independently replays the eight delayed-change examples.

The certificate's finite controls do not replace the written
all-radius or moving-head proofs. Focused tests reject incomplete
local edges, incorrect symbolic coefficients, wrong potential
offsets, omitted short-width/final-state allowances, and stronger
unsupported claims.

All 1,277 non-overview bindings of
`results/closure_checkpoint_verification.json` remain frozen, pinned
by SHA-256
`8df73a60e3c6976c4323b7decfb5fc1d8bd2edd2b246530556757fe3c26c1980`.
Only new files are added.

```sh
python3 scripts/certify_quaternary_temporal_potential.py
python3 scripts/validate_quaternary_temporal_potential.py
python3 -m unittest tests.test_quaternary_temporal_potential -v
```

Implementation: [quaternary_temporal_potential.py](../lychrelf/quaternary_temporal_potential.py).
Certificate: [quaternary_temporal_potential_certificate.json.gz](../results/quaternary_temporal_potential_certificate.json.gz).
Independent validator: [validate_quaternary_temporal_potential.py](../scripts/validate_quaternary_temporal_potential.py).
