# Fifth-entry residuals and a mixed-width stationary return graph

**English** · [简体中文](odd-valuation-three-five-step-center-graph.zh-CN.md) · [Topic index](topics.md)

## 1. Result and exact hypotheses

The D4 return graph has an extension that uses the weaker D5 prefix
theorem. It does not assume that every complete fourth predecessor of
P1 is absent. In particular, its hypotheses apply to the genuine
fourth-predecessor exception in base 224691.

Fix an odd base b=2m+1 with m odd and m>=3, and a stationary radial
word S of L>=3 pairs. Assume the frozen single-critical valuation-three
interval classification, the exclusions

    Pre^2(P2)=empty, Pre^3(P3)=empty, Pre^5(P1)=empty,

the exact center parity/reflection lemmas, and stationary padding.
Equivalently for the temporal part, it is enough to have the following
consequences: every complete six-edge chain into S has penultimate S;
first entry from width at least 2L takes at most five maps, conditional
on entry; and loss followed by recovery is impossible. These are the
D5 facts supplied for base 224691 by the
[exceptional-depth theorem](odd-valuation-three-exceptional-depth.md).

From a source of width 2L-1, the only possible first entry horizons are
four and five, both through P1. Horizon four leaves the reviewed
three-digit residual family

    K3(T)=2T(b+1)+1, T odd in [1,2m-1].                 (1)

Horizon five leaves the new four-digit residual family

    K4(W)=2W(b+1)^2+(2-delta)b^2+3+delta,              (2)
    W odd in [1,2m-3], delta=0 if W<=m, delta=1 if W>m.

The widths in (1)-(2) are retained widths, even when the leading digit
is zero. There are exactly m local three-digit residuals and m-1
local four-digit residuals. Every value in (2) is locally attainable
in the last two center calculations. This does not assert complete-root
reachability, actual fifth entry, or a full fifth-entry boundary gate.
The earlier rows and their centers remain separate obligations.

The union has 2m-1 vertices. An edge from a width-d vertex to a width-e
vertex records its first S entry, with exact duration

    tau=2L+e-d, d,e in {3,4}.                          (3)

The graph is functional. A directed cycle exists if and only if some
finite-seed Q orbit has unbounded outside S-depth. If the graph is
acyclic, with longest path H edges, then c=2L-5>0 gives

    depth <= H+1+floor(n/c),
    depth>=H+2 implies n>=2L+c*(depth-H-2).             (4)

No acyclicity claim is made for an uncomputed base. These results do
not prove termination of Q orbits that avoid S, or an ordinary Lychrel
construction.

## 2. Re-deriving the short horizons from D5

Put M=2L-1. The first image of a width-M source has width 2L, so the
D5 entry bound permits only initial horizons one through six.

Horizons one and two are excluded by the frozen short-boundary lemmas.
At horizon three, the penultimate interval is P1, P2, or P3. The P2
choice has a double predecessor and is excluded. The P1 and P3 choices
have odd terminal first-carry parity, while their actual source has
width 2L and an empty center. The required equal first carries cannot
close that center.

At horizons four and five, the P2 and P3 predecessor exclusions leave
only P1 as a nonstationary penultimate word. These horizons are not
excluded merely by terminal first-carry parity, because the relevant
source center has positive width. At horizon six, reflect the initial
middle digit into a synthetic final radial pair. The resulting complete
six-edge necessary chain would have S already at its penultimate word,
contradicting first entry at six.

Thus D5 permits exactly the two horizons as possibilities. It does not
assert that either is realized. This argument replaces the D4-specific
exclusion of horizon five; it never imports that exclusion into D5.

## 3. Exact two-digit closure into P1 at horizon five

Write a possible chain as X0->...->X5, with width(Xj)=2L-1+j,
prefix(X4)=P1 and prefix(X5)=S. The source X3 of the row into P1 has
a remaining center of width two. Let its digits be [x,y], least
significant first, and let t=x+y. The terminal raw state of this
prefix row has the frozen form

    (a,1-a,e,f,1-e+f), a,e,f in {0,1}.                 (5)

To close the first addition, start with carry a and end with carry
1-a. If a=1, the sum t must be in [0,b-2]; its first digits are
[t+1,t]. If a=0, the sum must be in [b,2b-2]; its first digits are
[t-b,t-b+1]. To see that these are exhaustive, the middle first carry
is floor((t+a)/b). For a=1, any t>=b-1 makes the outgoing high carry
one, which is forbidden. For a=0, any t<=b-1 makes that outgoing
carry zero, also forbidden. No choice of the split x+y=t changes this.

Define

    r=t-b(1-a), 0<=r<=b-2=2m-1.

The first digits are [r+a,r+1-a], of sum 2r+1. The second addition
has incoming carry e and outgoing carry f. Since 2r+1 and b are
both odd, its middle and outgoing carries agree and equal

    f=0 if r<m, f=1 if r>=m.

The boundary 2r+1=b-1, which could distinguish these carries, is
impossible by parity. Set

    W=2r+1-2mf.

The digits produced by this second addition are [W+e-f,W]. After
appending the pending digit from (5), the complete center of X4 is

    C(W,e,f)=[W+e-f, W, 1-e+f].                       (6)

Here W ranges over every odd digit in [1,2m-1]. Conversely, for any
such W and any a,e,f, choose

    r=(W-1)/2+mf, t=r+b(1-a),                         (7)

and split t into two legal source digits. This realizes (6) locally.
Both possible a branches and both f branches in (7) need not be
reachable in a complete prefix path.

## 4. Closing P1->S and eliminating the final parameter

The final P1->S prefix has terminal state (0,0,1,F,F). The fixed low
second carry one follows from its unchanged final symbol and the
one-step encoding, as in the reviewed fourth-entry calculation. Thus
its remaining center is transformed by literal retained-width Q.

The outside digit sum of (6) is W+1; its middle digit is W. These
quantities are independent of both e and f. Its first addition has
digits

    [W+1, 2W-b*delta, W+1+delta],
    delta=0 if W<=m, delta=1 if W>m.                  (8)

The low carry is zero. The middle carry is delta, and the high carry
is zero precisely when W+1+delta<b. For m>=3, the largest allowed
odd digit W=2m-1 has delta=1 and violates this inequality. Every
smaller odd W, namely 1<=W<=2m-3, satisfies it. This is the only
new exclusion from the final first addition.

Adding (8) to its reverse and adding the incoming one gives

    (2W+2+delta)(b^2+1)+(4W-2b*delta)b+1
      =2W(b+1)^2+(2-delta)b^2+3+delta,

which proves (2). The outgoing second carry is unrestricted and is
exactly the final retained digit F, so it imposes no further condition.
Equations (6)-(8) therefore give a necessary and sufficient local
description of these last two center closures.

There are 8(m-1) accepted tuples (a,e,f,t): every W permits all eight
bit triples, with t determined by (7). If actual source digit splits
are counted, there are 4b(m-1) choices (a,e,f,x,y). Indeed, for fixed
r, the a=1 sum r has r+1 splits and the a=0 sum b+r has 2m-r
splits. Their sum is b; the two e and two f choices give 4b per W.

The m-1 residual values are distinct. Within each delta branch, raising
W by two raises K4 by 4(b+1)^2. Across the switch from W=m to W=m+2,
the increase is 4(b+1)^2-b^2+1>0. A branch that has no such switch
does not require a separate comparison.

The hypothesis m>=3 matters. A literal check at m=1, outside the
intended positive stationary valuation-three scope, allows W=1:
the base-three center [1,1,1] maps to [2,2,2,1]. Here W=m, so delta
is zero and the proposed largest-W exclusion would be false. The
proof and checker do not extend that exclusion to m=1.

## 5. Exact unbounded arithmetic checks

The companion writes m=2h+1, W=2k+1, with h>=1 and 0<=k<=2h-1.
Let C,J,F be the three successive carries of the final second
addition. The complete affine partition is

| delta | C,J,F | Additional restrictions |
| ---: | --- | --- |
| 0 | 0,0,0 | k<=h-1 and h>=2k+1 |
| 0 | 0,1,0 | k<=h-1 and h<=2k |
| 0 | 1,1,1 | k=h |
| 1 | 1,0,1 | k>=h+1 and 2k<=3h |
| 1 | 1,1,1 | k>=h+1 and 2k>=3h+1 |

The first two rows partition $`k<h`$, the third covers $k=h$, and the
last two partition $`k>h`$. The final low carry is $C=0$ when $`W<m`$ and
$C=1$ when $W\ge m$. The final high carry is always $F=C$. Combining the
five cells with the eight choices of a,e,f gives 40 affine cases.
Every source-sum bound, every digit bound, and every column equality
is checked on its entire unbounded parameter domain. Exact
Fourier-Motzkin elimination proves 1040 integer affine inequalities;
polynomial arithmetic checks the full residual identity in each case.

Literal controls separately exhaust all source digit pairs and carry
triples for m=3,5,7,9,17,33,73. They compare the proposed necessary
and sufficient conditions with four actual digit-by-digit additions,
including first-sum failure in the final map. Counts and every
residual agree. These finite controls supplement the unbounded proof.
The endpoint reviewer independently checked the local formulas in
m=3,5,9,17 and identified the m=1 exception recorded above.

## 6. Defining the mixed-width graph without duplicate entry edges

A vertex is the retained-width state (3,T) or (4,W), with value (1)
or (2). Width belongs to its identity. A repeated numerical parameter
label, for example T=W=1, is not a repeated vertex.

For a vertex of width d in {3,4}, follow its actual Q trajectory.
Its width reaches M=2L-1 after M-d maps. Section 2 proves that any
first S occurrence is at one of the two times

    tau3=2L+3-d, tau4=2L+4-d.                         (9)

Test tau3 first. If S occurs, strip it, decode the width-three
residual using (1), record that single edge, and stop. If S is absent,
attempt the one additional map and test tau4; an occurrence there
must decode to (2). If a map is undefined before the relevant horizon,
or S is absent at both horizons, there is no edge and no future first
entry. A genuine S occurrence with an invalid decoded residual is an
error, not permission to omit the edge.

This procedure explicitly records first entry. When S is present at
the earlier horizon, its persistence at the next map must not be
treated as a second alternative first-entry edge. The deterministic
procedure gives each vertex at most one outgoing edge.

The four possible durations are

| Source width | Target width | Duration |
| ---: | ---: | ---: |
| 3 | 3 | 2L |
| 3 | 4 | 2L+1 |
| 4 | 3 | 2L-1 |
| 4 | 4 | 2L |

Every listed duration is positive because L>=3. A missing edge does
not mean the trajectory necessarily terminates; it means that it
never acquires S. Local completeness of (2) is not used to assert
global reachability of an earlier five-map history.

## 7. Variable durations, repeated vertices, and cycle equivalence

Suppose a path has r edges and successive vertex widths d_0,...,d_r.
Its exact elapsed time is

    sum tau_i=2Lr+sum(d_(i+1)-d_i)=2Lr+d_r-d_0.        (10)

Exact stationary padding lifts each next edge inside all previously
acquired blocks. For a directed cycle, the final vertex equals the
initial vertex, including its retained width and literal center, so
d_r=d_0. Equation (10) becomes 2Lr, and the actual padded trajectory
satisfies

    Q^(2Lr)(K)=S^r[K].                                (11)

All intermediate maps are defined. Repeating this finite lifted return
gives an indefinitely defined Q orbit with unbounded outside S-depth.
The exterior digit split may change; the preserved radial sums and
literal center are exactly the data required by padding.

Conversely, suppose a finite-seed trajectory has unbounded S-depth.
After its first S occurrence, an inner first-sum overflow would destroy
the outside S. No recovery would then prohibit every later positive
outside depth. Thus the segments leading to later depth strip to
actual defined residual Q trajectories.

If a residual initial width is n>=2L, its first entry has j<=5,
allowing j=0, and stripping gives

    n'=n+j-2L<=n-(2L-5).

The decrease is positive. Repeating it eventually reaches initial width
below 2L. The next entry then crosses M and has horizon four or five,
leaving one of the graph vertices. Unbounded remaining depth yields an
arbitrarily long walk in a graph with only 2m-1 vertices. Some complete
vertex repeats, so the walk contains a directed cycle. This proves the
reverse implication. Repeated labels with different retained widths
are not enough; a walk longer than the total vertex count supplies a
genuine repeated state.

Time-zero S occurrences are handled by j=0 in the descent. A finite
initial stack of S blocks may therefore be stripped before any waiting
time; it neither evades the width decrease nor creates an infinite
graph walk by itself. At kernel widths three and four, time-zero S is
impossible because both widths are less than 2L.

## 8. Acyclic bounds at every initial width

If the graph is acyclic, let H be its longest number of consecutive
edges. Then H<=2m-2. Every kernel trajectory has S-depth at most H:
the next block corresponds to the first outgoing edge, and no recovery
allows every later block to be accounted for inside the stripped
residual. A later loss of the outside S only reduces the depth.

Every initial width n<2L has depth at most H+1, because its first
entry leaves one of these kernels. For n>=2L, first entry and stripping
reduce the initial width by at least c=2L-5. Strong induction gives
the first inequality in (4). For the sharper bound, depth>=H+2 forces
n>=2L. Each additional depth above H+2 costs another c initial digits,
by applying the same reasoning to the residual of depth one less.
This proves the second inequality in (4), including initial S blocks.

Acyclicity consequently excludes positive-block-growth cycles at
arbitrary initial widths, without requiring an exact minimum width
for first entry. This conclusion is conditional on the finite graph
being acyclic; no finite stopping threshold is substituted for that
graph property.

## 9. Bounded controls and the base224691 parameters

As a new small control, only the 72 width-four kernels in base147 are
evaluated, at possible first-entry times 83 and 84. There are 26
first-sum failures and 46 paths still defined without S at both
horizons; no edge occurs. The already frozen empty width-three graph
is imported without replaying its 73 trajectories or its old raw
product. The mixed graph has 145 vertices and no edges. This checks
the new family and decoder on a base satisfying even the stronger D4
theorem; it does not support universal mixed-graph acyclicity.

For base224691, m=112345 and L=74154, the local union contains

    112345 width-three vertices,
    112344 width-four vertices,
    224689 vertices in total.

The three possible durations are 148307, 148308, and 148309 maps;
the arbitrary-width descent constant is 148303. This package does
not evaluate that large graph. Separate companion notes now exclude
[horizon four](odd-valuation-three-exceptional-fourth-entry.md) and
[horizon five](odd-valuation-three-exceptional-horizon-five-centers.md)
from width 148307. With the D5 short-horizon classification, their
conclusions exclude every entry from widths below 2L, including all
of these kernels. They therefore make a large graph computation
unnecessary in this particular base. Those stronger fixed-base gates
are separate proofs, not inputs to the general local formulas or
mixed-width return theorem above.

The full-root fourth-predecessor survivor does not by itself close
these centers. Conversely, the existence of the local W family does
not establish a fifth-entry witness. These distinctions preserve the
failed attempt to infer actual finite survival from unrestricted
terminal-carry paths.

## 10. Reproduction and preservation

The [companion checker](../scripts/verify_odd_valuation_three_five_step_center_graph.py)
writes the [report](../results/odd_valuation_three_five_step_center_graph.json).
It checks every local affine case and the new bounded controls, but
does not certify an actual short-entry gate or a large-base graph.

```sh
python3 -B scripts/verify_odd_valuation_three_five_step_center_graph.py
```

The frozen predecessor is
results/valuation_three_five_row_checkpoint_verification.json, SHA256
cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439.
All 2346 direct bindings across 2331 distinct non-overview paths are
checked before and after production. All files in this package are
new. No historical producer, inherited test suite, or large old root
or inverse product is replayed. The unbounded temporal and cycle
claims are the written proof above, supported by exact arithmetic
controls, not proof-assistant formalization.
