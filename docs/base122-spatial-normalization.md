# A lossless spatial carry quotient and two further temporal periods

## 1. Results and scope

The base-122 broad-center carry relation admits a lossless normalization
from 1952 raw rows to 984 reduced rows. Its two exterior roots become
one. For a prescribed source/output radial pair `(x,y)`, the reduced
transition is deterministic, including the omitted source carry. Every
nonempty finite paired word from the reduced exterior root has at most
two raw lifts; they differ only
at the terminal row. Every infinite reduced paired path has exactly one
raw lift. These statements hold at arbitrary spatial depth, with no
bound on a temporal period and with every exceptional column retained.

The resulting temporal-ring quotient has complete spatial graphs for
periods **1 through 9, 11, and 12**. Each has exactly one live spatial
cycle, emitting

    S=(199,109,129,116,43,133,113,126)

at every temporal phase. Combining this with the frozen finite-center
padding-rank theorem excludes coordinatewise eventually periodic radial
exteriors of these periods for every hypothetical infinite broad orbit
from a finite seed. Period ten is an explicit gap: its new normalized
scout reached its stated cap and supplies no classification. Arbitrary
periods, aperiodic exteriors, and broad termination remain unresolved.

The quotient is an equivalence of exterior carry paths. Finite-center
closure and ordinary Lychrel existence are not inferred from it.

## 2. The endpoint defect is completely determined

For a base b>=2, use the raw column notation

    u=x+a-bA, v=x+D-bd, s=u+v,
    low=s+e-bE, high=s+F-bf,
    r=k+e-f, r'=high+E-F=s+E-bf.

All carries are bits, and u,v,low,high,k are base-b digits. Since
E=floor((s+e)/b) and f=floor((s+F)/b), a mismatch E!=f requires
s=b-1. More precisely,

    E-f=+1  iff  r'=b,
    E-f=-1  iff  r'=-1,
    E-f= 0  iff  0<=r'<=b-1.                       (1)

To verify the converses, if E=f=0 then r'=s and legality gives
0<=s<=b-1. If E=f=1 then r'=s+1-b and legality gives
0<=r'<=b-1. If E=1,f=0 then s=b-1 and r'=b; if E=0,f=1 then
s=b-1 and r'=-1. This exhausts all four bit cases.

Define the involution tau_b on {-1,0,...,b} by exchanging -1 and b
and fixing the other values. Equation (1) says exactly

    tau_b(r')=r'-(b+1)(E-f).

Consequently the uncomplemented radial output low+k is
`r+tau_b(r')`. The complemented output is

    y=2b-2-r-tau_b(r'),
    r'=tau_b(2b-2-r-y).                            (2)

The second equation is allowed only when its argument belongs to
{-1,...,b}. Thus the second-carry exception is an endpoint exchange,
not an independently chosen defect. This is an algebraic lemma for
all b>=2; the remainder of this package concerns base 122.

The frozen [carry-normal-form certificate](base122-carry-normal-form.md)
retains the exceptional source symbols 60,121,182. They are all retained
here as well. No assertion about A=d is required by (1) or (2).

## 3. A deterministic paired-label transducer

Replace q=(a,d,e,f,k) by

    Q=(a,d,e,r), r=k+e-f,
    code(Q)=a+2d+4e+8(r+1).

For a fixed e, there are 123 possible r: -1,...,121 for e=0 and
0,...,122 for e=1. Hence there are 2*2*2*123=984 legal Q states.
Its raw fiber is exactly

    f in B(Q)={0,1} intersect {f:0<=r-e+f<=121},
    q=(a,d,e,f,r-e+f).                             (3)

B(Q) has one or two members. Both broad roots `(1,1,0,f,9+f)` have
Q=(1,1,0,9), code 83.

Given Q and paired label (x,y), first determine r' from (2). Then
A=floor((x+a)/122) and u=x+a-122A are fixed. For each candidate D
in {0,1}, require v=x+D-122d to be a digit, and put

    s=u+v, E=floor((s+e)/122),
    f=(s+E-r')/122.                               (4)

Accept this candidate precisely when f is a bit, k=r-e+f is a digit,
and B(Q') is nonempty for Q'=(A,D,E,r'). This last requirement retains
all pending-digit restrictions, including the two endpoints.

There is at most one accepted D: increasing D from zero to one
increases s by one and increases E by zero or one. Therefore s+E
increases by one or two, which cannot be a nonzero multiple of 122.
Both candidates cannot make (4) integral. Once D is fixed, E and f
are fixed too. This proves paired-label determinism. The same argument
works for b>=3; base two is deliberately not covered by this uniqueness
argument because an increment of two can be divisible by b.

For the accepted candidate, every F in B(Q') gives

    high=r'-E+F=s+F-122f.

This is a digit by definition. The first two digits and low are already
legal by construction. Equation (1), now applied to these legal digits,
turns (2) back into the required literal output y=242-low-k. Thus the
procedure is sufficient as well as necessary. Its complete raw targets
are **all** F in B(Q'), with no further restriction depending on the
source or paired label.

Complete independent reconstruction gives 238632 reduced labelled
transitions. Exactly 235704 have two terminal F choices and 2928 have
one. Their lifted total is

    2*235704+2928=474336,

the full raw-column count. Each reduced transition records its selected
source f, so this equality is backed by equality of complete relations,
not merely by matching totals.

## 4. Why paths lift, including exceptional and all-121 words

Consider a nonempty path Q_0 -> ... -> Q_h with its paired labels.
Each edge j determines the raw source q_j through its selected f_j.
The preceding edge allows every member of B(Q_j), so it always admits
this selected q_j as its target. The final q_h may be any member of
B(Q_h). These choices produce every raw lift and prove that the fiber
has exactly |B(Q_h)|, hence one or two, elements. The two possible lifts
differ only at q_h. In particular the initial broad branch f_0 is
uniquely recovered from the first paired label, even though the two
roots were merged.

For an infinite path, every row is a source of a following edge, so
every f_j is fixed. The preceding full-target-fiber property makes
these choices compatible. This proves existence and uniqueness of the
infinite raw lift. No assumption about infinitely many non-121 symbols
is needed. An initial attempt to reconstruct the first high carries
backward from a free terminal D suggested a four-lift bound and an
all-121 exception. The forward paired-label determination in (4)
removes both artifacts of that weaker reconstruction.

These are statements about a prescribed paired-label path. They do
not say a source word determines its output word, or that arbitrary
source/output words are accepted. Central closure is also not part of
the assertion.

## 5. Temporal rings and cyclic rotation

For any p>=1 a reduced spatial vertex is a tuple (Q_0,...,Q_(p-1)).
A spatial edge consists of p reduced columns with labels

    (x_0,x_1), (x_1,x_2), ..., (x_(p-1),x_0).

The root is the single tuple (83,...,83). The finite/infinite lifting
proof applies separately in each temporal phase, and its target-fiber
choices are independent between phases. It therefore proves exact
projection and lifting of temporal-ring spatial paths for **every** p.
No uncorrelated collection of temporal symbols is substituted for the
ring condition. Initial branch masks are recovered from the first edge.
A fixed oriented finite period-p strip has the product of its p terminal
fibers, hence at most 2^p raw lifts. Its infinite lift is unique. The
one-or-two bound in Section 4 is for a single paired radial word.

Rotate temporal coordinates and identify tuples under this cyclic
symmetry. Use the lexicographically least rotated tuple, with the least
rotation offset in a tie. Store every edge's phase word in its source
orientation and its target rotation. Paths lift through this rotation
quotient by rotating the next representative edge to the actual current
orientation. A quotient cycle may require up to p repetitions to restore
orientation; infinite-path existence and finite remaining path lengths
are nevertheless preserved. The complete graph construction retains
all labels and offsets. The carry normalization preserves labelled
paths from the whole projected root set; it need not preserve the
remaining rank of an individual raw representative whose omitted f
was already fixed. In particular a dead raw row can project to a live
reduced row. The rotation quotient itself preserves remaining path
lengths for each rotation class.

This normalization changes the representation of the older periodic
search. It does not resume, reinterpret as complete, or overwrite any
of its capped raw graphs.

## 6. Complete graphs and finite return bounds

The certificate stores every reachable vertex, every labelled edge,
its target rotation, every rank, and every depth-four prefix-mask layer.
The final counts after exact reconstruction are:

| p | Reduced quotient vertices | Labelled edges | D_p | Rank-zero return radius R_p |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 8 | 8 | -1 | 4 |
| 2 | 10 | 12 | 0 | 4 |
| 3 | 18 | 26 | 2 | 4 |
| 4 | 16 | 36 | 0 | 4 |
| 5 | 1216 | 1248 | 28 | 30 |
| 6 | 558 | 634 | 11 | 13 |
| 7 | 180 | 324 | 7 | 9 |
| 8 | 154 | 454 | 4 | 6 |
| 9 | 394 | 998 | 6 | 8 |
| 11 | 922 | 3102 | 6 | 8 |
| 12 | 38754 | 44216 | 30 | 32 |

A vertex is live when it has an infinite spatial continuation. Each
completed graph has exactly eight live vertices and eight edges between
live vertices. These edges form a cycle through the root and emit S,
with identical symbols in every phase. Dead ranks are zero at sinks
and one plus the largest successor rank elsewhere. D_p is the largest
dead rank, with D_p=-1 if the graph has no dead vertex. Strict decrease
along every dead edge excludes hidden cycles and paths back into the
live graph. Live vertices can have edges into dead vertices.

If a path has R>=h+D_p+1 edges, its first h edges have live endpoints:
a dead vertex at depth j<=h would leave at least D_p+1 edges, exceeding
its rank. Therefore those h symbols equal the first h symbols of S.

The frozen [padding-rank theorem](base122-padding-rank.md) gives the
exact image language L, nonincrease of padding rank nu under every
defined broad map, and membership of every actual output in L. An L
source of rank r cannot recover its first

    R=4(r+1)+D_p+1

radial pairs after p defined broad maps when its width is at least 2R.
Such a return would force r+1 initial alternating P,Q blocks, contrary
to its rank. The normalization is not a replacement for these
finite-center premises.

For rank zero, every temporal phase must fail to start with P. Start
the root mask with all p bits, intersect it at each of the first four
columns with phases matching that P symbol, and rotate the mask with
the target tuple. Select mask zero at depth four. All selected vertices
are dead; if their largest rank is d_p, set

    R_p=max(4,5+d_p),

with d_p=-1 for an empty selected layer. A return through R_p pairs
would overrun that remaining rank. These finite-return bounds need not
be optimal for actual centers.

Finally, a hypothetical infinite orbit from a finite seed has its first
image in L with some finite rank r, and all later ranks are at most r.
Its widths tend to infinity. For a classified p, the fixed radius
4(r+1)+D_p+1 eventually becomes available. Coordinatewise eventual
p-periodicity would then give a return at this radius and contradict
the preceding bound. Different radii may have different stabilization
times; no uniform convergence time or finite-center compactness
converse is assumed.

## 7. The period-ten cap and remaining obstruction

The new period-ten scout used an explicit 100000-state cap, checked
after completing each source expansion. It stopped with 100025
discovered and 95409 processed vertices. Overshoot is due to the last
completed expansion. This is an unfinished graph and is not included
in any live-cycle, finite-return, or periodic-limit theorem. Its record
is exploratory metadata, not a mathematical premise. The certificate
producer reruns this same bounded normalized scout solely to reproduce
its terminal status; it never starts an uncapped period-ten search.

The exact quotient reduces the arbitrary-period problem to a smaller
binary-carry representation but does not prove a uniform classification
of its reachable graphs. The exceptional endpoint exchanges remain in
the reduced relation and can occur at inner columns. The earlier failed
unconditional contraction argument remains failed; determinism in a
paired label is not spatial contraction and does not determine the
labels themselves.

## 8. Reproduction and evidence

```sh
python3 -B scripts/certify_base122_spatial_normalization.py
python3 -B scripts/validate_base122_spatial_normalization.py
python3 -B -m unittest tests.test_base122_spatial_normalization -v
```

The producer generates reduced columns directly without target F,
uses recursive cyclic-column enumeration, and computes ranks by sink
removal. The checker imports the frozen independent sixteen-Boolean
raw-column enumerator, groups every raw column by normalized states,
and reconstructs all terminal fibers. Its complete graph construction
uses iterative temporal products and a stack traversal. The checker
compares the entire saved vertex and labelled-edge relation and checks
rank recurrences and the live cycle directly. Prefix masks use explicit
bit-coordinate rotation independently of the producer's integer shifts.

For periods one through nine, the normalized vertex sets are also
compared against the projection of every vertex in the frozen raw
rotation-quotient artifacts. The new graphs, rather than those projected
counts, prove completeness of the normalized labelled relation.

The predecessor is `results/threshold_checkpoint_verification.json`,
SHA-256 `333022587057aa022c5bda66d4a7a4e6668c5b26d3651663d0ae5a085c385dda`.
All 3606 non-overview bindings are preserved. This package adds seven
files and changes no frozen source, result, proof, paper, or overview.
Source, tests, proof and exact prerequisites are hash-bound. The focused
commands do not rerun the repository-wide suite.
