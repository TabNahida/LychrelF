# At most four intermediate words in the rigid odd-base case

## 1. A uniform reduction of the temporal-depth problem

Let b=2m+1>5 be stationary-positive, with m even, and let S be its
stationary Q root word of L radial pairs. Let q<=2 be the number of
critical reference sites. Pre denotes the necessary prefix predecessor
relation, with unrestricted terminal carries; it does not require a
compatible finite center.

Consider every complete chain W2 -> W1 -> S of length-L prefix words.
The possible intermediate words W1 form an explicit set of exactly 2^q
words, hence at most four, independently of b and L. At a chosen critical
A site i, subtract m from S at positions i-1 and i. At a chosen critical
D site i, add m at those positions. Choose any subset of the critical
sites. These and only these words can occur as W1.

Equivalently, Pre(S) intersected with the image of the prefix relation
has exactly 2^q elements. This is a statement about the projected
intermediate words, not a bound on the much larger collection of W2
words or on the number of nondeterministic paths.

The corresponding second-layer height h is zero except for isolated
pulses: h_i=-1 at a selected critical A site, or h_i=1 at a selected
critical D site. Each pulse is preceded and followed by zero. This is
an all-parameter theorem, extending to critical bases such as 65. The
infinite subfamily b=20t+9 is already noncritical and covered by the
frozen noncritical growth theorem; it is not the new part of this result.

The result reduces a proposed uniform third-avoidance theorem to the
double predecessors of at most three nonstationary pulse words. It
does not prove those double-predecessor languages empty, give a uniform
temporal entry bound, establish general termination, or construct an
ordinary Lychrel number.

This reduction is exact: a nonstationary pulse word has no predecessor
equal to S. Thus avoiding S at the second intermediate layer imposes
no additional condition once the first intermediate word is a
nonstationary pulse. Here the third avoiding language consists of W3
in chains W3 -> W2 -> W1 -> S with W1!=S and W2!=S; the outer input
W3 is not separately removed.

## 2. Frozen input and a sharper normalized range

The frozen even-half rigidity theorem gives reference first carries
(c,d) on every complete second-predecessor path, no second-carry
switches, and the exact lift

    rho_i=r_i+m*h_i,       h_i in {-1,0,1}.             (1)

If beta_i is the first predecessor's bit at position i, then

    W1_i=s_i+m*(beta_i+d_i-1),
    h_(i+1)=beta_i+d_i-1-h_i.                          (2)

The reference first carries advance from (c,d) to (d,d'). Their
pending and normalized digits satisfy

    k'=b*(1+d)-2k-1+c-2d',
    r=k+d-c,                 r'=k'+d'-d,
    s=r+r'.                                          (3)

The reference ranges are A:0<=k<=m, B:m<=k<=2m-2,
C:2<=k<=m, D:m<=k<=2m, with first carries 00,01,10,11.
The root and final reference state are A(k=1).

Although arbitrary carry states allow -1<=rho<=b, an edge with aligned
second carries E=f actually has 0<=rho'<=b-1. Indeed, writing u,v for
the first-sum digits,

    u+v=rho'+(b-1)*f,
    low=rho'+e-f,       pending'=rho'-f+F.             (4)

For rho'=-1, f=0 makes u+v negative, while f=1 makes low=e-2 negative.
For rho'=b, f=1 makes u+v=2b-1 exceed 2b-2, while f=0 makes pending'
at least b. Both endpoints are impossible. The initial rho=1 also lies
in the sharper interval.

## 3. Four spatial modes and why only pulses complete

Use the following modes; U and N may have arbitrary second carry bits
subject to actual digit legality.

| Mode | Reference class and height |
| --- | --- |
| U | Any reference class, h=0 |
| N | B with h=-1, or C with h=1 |
| P | Critical A(k=m) with h=-1, or critical D(k=m) with h=1 |
| T | A(k=0) with h=1, or D(k=2m) with h=-1 |

Starting in U, a nonzero next height from (2) has sign 2d-1. The next
reference first low carry is d. In an unequal-carry next class this is
mode N. In A or D, the sharper range in (4) forces r'=m, so this is
mode P. Thus U can only lead to U, N, or P.

In N, equation (2) and the frozen bound |h'|<=1 force a nonzero height
of the opposite sign. The target can be N, or apparently a critical P.
The latter is impossible for even m: a critical A target has predecessor
A(k=m/2), whereas a C predecessor would need k=(m+1)/2; a critical D
target has predecessor D(k=3m/2), whereas a B predecessor would need
k=(3m-1)/2. The alternatives are not integers. Hence N can only persist
as N or lose all legal successors. It cannot reach the final A(k=1)
state and therefore cannot occur on a complete path.

From P the reference successor is A(k=0) or D(k=2m). Equation (2)
allows U or T. A P entered on a complete path came from U at its
noncritical equal-carry predecessor. Write c=0 for critical A and c=1
for critical D. The bit on the edge entering P is beta_(i-1)=c.
Choosing T would require beta_i=1-c. The frozen critical triple rule
then fails regardless of beta_(i+1): at A, a middle bit 1 requires both
neighbors 1; at D, a middle bit 0 requires both neighbors 0.
Thus T has no allowed next edge.

Critical sites and their immediate successors are internal to the root
word. In particular, T cannot evade this rejection by being a final
state. Consequently a complete path contains neither N nor T. Every
P is an isolated signed pulse between U states, proving necessity.

The argument is about complete paths. Reachable prefixes can contain N
and T; discarding those modes without the completion argument would be
incorrect. They occur in the retained exact control graphs.

## 4. Every subset is realizable in the necessary relation

Choose any subset of the critical sites and set h to the corresponding
isolated pulses. Equation (2) determines beta. A pulse of sign sigma at
i changes beta+d-1, and therefore W1, at exactly i-1 and i by sigma.
All remaining symbols equal S. Critical neighborhoods are disjoint,
and these beta words satisfy every critical triple rule. Therefore the
frozen first-preimage theorem supplies W1 -> S.

An explicit path W2 -> W1 sets all second carries e=f=E=F=1 and
keeps the reference first carries. Put rho=r+m*h at each phase. It
lies in [0,2m]: a selected A pulse gives zero, a selected D pulse gives
2m, and every other phase gives r. For an edge define

    x=(rho'-c-d'+2b*d+b-1)/2,
    u=(rho'+c-d')/2+m,
    v=(rho'-c+d')/2+m.                              (5)

The numerators are even because m is even and r'=c+d' modulo two.
The reference ranges and the critical-target conditions imply
0<=x<=2b-2 and 0<=u,v<=b-1. The latter follows directly from the
range of rho' and parity at its endpoints. The input bound is also
checked in the unbounded affine obligations described below.
Equation (4) gives low=rho' and pending'=rho', so every digit is legal.
The emitted sum is rho+rho'=s+m(h+h'), exactly the desired W1 symbol.
The path starts at (0,0,1,1,1) and permits all final carries. This
constructs a witness for each subset at every permitted base.

Different subsets change disjoint pairs of positions, so their words
are distinct. Necessity and construction give exactly 2^q words.
For example, base 65 has four possible intermediates even though its
complete second-avoidance input language has 144,115,188,075,855,872,000
words. Those are different objects and different counts.

For any second path, not just the constructed one, first-carry rigidity
gives its input symbol in terms of its second high carry f:

    W2_i-s_i=(m/2)*h_(i+1)+m*(d_i+f_i-1).          (6)

Immediately before a selected pulse, h_(i+1)=1 or -1. Dividing the
right side by m/2 gives an odd integer, which cannot be zero. Hence
W2 differs from S for every predecessor of a nonstationary pulse word.
The third avoiding language is therefore exactly the union of
Pre(Pre(P)) over the at most three nonstationary pulse words P.

## 5. Independent unbounded checks and finite language controls

Write m=2t, t>=2. The reference expressions and every digit constraint
are integer affine expressions in t,k. The producer and validator
independently build 28 mode-transition cases and 12 constructive cases.
They exclude 126 systems expressing a forbidden target, an incorrect
critical successor, or a failed constructive digit/input inequality.
The producer eliminates k after a finite residue split of t. The
independent validator eliminates t after a finite residue split of k.
Neither method uses a numerical upper bound on either integer.
The four forbidden critical triples are also checked explicitly.
These local checks support the spatial completion argument in Section 3;
that global argument is written out rather than replaced by a census.

Finite controls revisit all 189 favorable stationary-positive bases
through 1001 and add the targeted base 1205. The producer projects the
complete second-preimage NFA onto W1 and compares its exact canonical
language to the pulse family. The validator rebuilds the lower graph
from raw columns, independently checks its projected language, verifies
every live height, and replays every constructed witness.

## 6. A failed exact third-height lift and the remaining obstruction

The preceding fixed-depth theorem gives, with t=m/2,

    rho_3=r+t*H_3 modulo b+1,        K_3=0.           (7)

In controls through 1001, the reachable odd H_3 states suggested the
stronger equality rho_3=r+t*H_3. That proposed reachable-prefix invariant
is false. A targeted base-1205 path reaches spatial phase 602 with

    t=301, r=300, H_3=-1,
    rho_3=1205,       r+t*H_3=-1,
    (rho_3-r-t*H_3)/(b+1)=1.                        (8)

The certificate retains the complete root-to-state third-layer prefix
and a full compatible second-layer path ending in an accepted avoidance
state. The third prefix itself does not extend to a complete accepted
third path, and no compatible finite center is asserted. This rejects
the stronger prefix invariant; it does not refute a statement restricted
to complete third paths. The full base-1205 third-avoidance language is
still empty in the independently reconstructed finite control.

The example was sought through the endpoint switch equation. A second
carry switch with target rho=b and current quotient zero forces
r'+t*H'=-1. Odd heights give candidate normalized reference levels
r'=t-1 or 3t-1; the opposite switch gives t+1 or 3t+1. Their modular
reference landmarks suggested testing bases whose critical root orbit
also visits the additional quarter-height landmarks. The first tested
new controls were 1073,1085,1133,1205, and the fourth supplied (8).
This was a targeted counterexample search, not evidence for a universal
rank bound. The earlier seven-height observation also remains unproved.

A weaker local attempt allowing arbitrary legal third carry states with
odd H and quotient zero already admitted spurious switch cases; adding
one predecessor did not remove them. The real path (8) explains why
prefix reachability alone cannot rescue that equality. Any complete-path
proof must retain completion information or allow these transient lifts.

The next concrete problem is to decide, uniformly over even m, whether
Pre(Pre(P)) is empty for each nonstationary pulse word P. A third avoiding
chain necessarily contains such a P as W1. The reduction to at most three
P words is proven; their uniform double-preimage emptiness is not.

## 7. Reproduction and preservation

```sh
python3 scripts/certify_odd_rigid_depth_pulses.py
python3 scripts/validate_odd_rigid_depth_pulses.py
python3 -m unittest tests.test_odd_rigid_depth_pulses
```

The frozen predecessor is results/boundary_checkpoint_verification.json,
SHA-256 3015e952fde13693880779869aa6381cdb5f0268879d6986c647f6eff1a4a2bf.
All 3,122 non-overview bindings are preserved. Only new package files
are written. No novelty claim is made.
