# A sharp five-row obstruction, finite center returns, and two-critical encounters in odd bases

## Abstract

This continuation studies retained-width auxiliary reverse-and-add in odd
bases. For every stationary-positive base with one critical site and
`v2(b+5)=3`, the complete necessary relation satisfies
`Pre^5(P1)=empty`. The exponent five is sharp for this prefix assertion:
base224691 is the unique base in the class with a nonempty fourth
predecessor of P1. Combining this result with the previously proved
length-two and length-three exclusions gives a conditional first-entry
bound of five from widths at least the stationary word's width, and
excludes loss followed by recovery. The actual sharp entry-time bound
and general finite-center closure remain separate questions.

An exact fourth-entry center filter reduces every short-boundary entry
in the four-row regime to one of m three-digit kernels. A finite
functional return graph on these kernels characterizes unbounded
stationary depth from a fixed finite seed. Its acyclicity would give an
all-width depth bound without first finding an exact minimum entry width.
A complete base147 control has an empty graph; no universal acyclicity
assertion is made.

For two-critical references, a different argument combines all-history
memory control, interval character sums, antipodal folding, and a new
late-phase audit. It proves first-site length-one extinction when
`N>=2^36` and `L>772 sqrt(N)(1+ln N)`, including the infinite family
`N=6661^k, k=7 modulo8`. It does not establish a second-site reset.
All these results concern the auxiliary system. No new ordinary Lychrel
construction follows from this continuation.

## 1. The two dynamical systems and the meaning of a prefix proof

For a base b, ordinary reverse-and-add is

    T_b(x)=x+reverse_b(x),

with canonical integer digits. A Lychrel construction requires a fixed
finite seed whose entire ordinary trajectory avoids palindromes. A long
finite search alone cannot prove this property.

The auxiliary map studied here keeps a width n, including leading zeros.
Let R_n reverse exactly n digits. Its definition is

    v=x+R_n(x),
    Q_b(x,n)=(v+R_n(v)+1,n+1), provided v<b^n.

The first sum must not overflow; the second sum may use the extra digit.
This domain condition is checked at every actual map. An infinite Q
orbit is useful structural information but is not by itself an ordinary
Lychrel proof. An exterior embedding and a separate nonpalindromicity
argument would still be needed.

Write `b=2m+1` and `N=4m+9=2b+7`. A radial symbol is the sum of
opposite digits. In a stationary-positive base the exterior Q root
has a primitive stationary radial word S of L pairs. A critical site
is a specified stationary carry boundary at which the alternative
interval branch can start. The one-critical interval classification
leaves S and three nonstationary words P1,P2,P3, distinguished by the
selected interval length. These are the possible penultimate words
in a complete two-edge necessary chain ending in S.

More explicitly, index pair columns by j=0,...,L-1 and carry boundaries
by j=0,...,L. If the critical boundary is i, put epsilon=-1 for
critical A and +1 for critical D. For an interval length ell, define
h_j=epsilon*(-1)^(i-j) on i-ell+1<=j<=i and h_j=0 elsewhere. Then

    P_ell,j = S_j + m(h_j+h_(j+1)).

For two critical sites, add the two selected height intervals and use
the same output formula, denoting the result by P_(ell1,ell2). Length
zero means that interval is absent. In particular, in A orientation
P1 subtracts m in exactly columns i-1 and i.

`Pre^d(P)` means d coupled necessary inverse-prefix rows over the
entire L-pair word. Each row starts at either legal Q exterior root;
all terminal carries are retained. This relation deliberately does
not impose the center equations of an actual finite integer. Emptiness
therefore excludes actual trajectories, while a nonempty relation
requires a further finite-center check before it becomes an actual
trajectory. All statements below preserve that distinction.

The valuation-three condition is exactly `m=1 modulo8`, or
`N=13 modulo32`. A stationary reference's normalized pending value
is `r=k+d-c`, where (c,d) are its first carries and k is its raw
pending digit. Mixing r and k changes the C/B coordinates by one;
all computations explicitly identify which convention they use.

## 2. The common exact column relation

For a raw inverse row `(a,d,e,f,p)`, let `(A,D,E,F,p')` be its next
state and let x be its input radial symbol. The first-addition digits,
second low digit, next pending digit, and required output y satisfy

    u=x+a-bA,             v=x+D-bd,
    low=u+v+e-bE,         p'=u+v+F-bf,
    y=low+p.

The input must be in [0,2b-2], and p,u,v,low,p' must be digits. All
sixteen choices of target carry bits are tried. Eliminating x gives

    2x=y-p-a-D-e+b(A+d+E).

The independent reconstruction instead determines the first digits from

    u+v=y-p-e+bE,
    u-v=a-D+b(d-A).

Both forms keep exact integrality and all digit inequalities. The input
of each inner row becomes the output requested by the next row. A
columnwise existence test without this coupling would be insufficient.

The reset lemma at the first critical site, oriented as A, places any
d-row complete predecessor at relative boundary -3 in the superset

    reference=(0,0,(m-9)/8),
    row=(0,0,e,f,(m-9)/8-e+f).

Here e=1 for each of the first d-1 rows; the outer e and every f
are free. There are `2^(d+1)` stacks. This is a containing set, not
a claim that every stack has an exterior-root history. Its proof uses
the unchanged noncritical prefix and precedes any local complementation.
The [local-window theorem](odd-valuation-three-local-windows.md) already
proves `Pre^2(P2)=empty` and `Pre^3(P3)=empty`, including the usable
first-site versions with a later critical site.

## 3. Completing the finite remainder without extrapolating the itinerary

The [unbounded four-row theorem](odd-valuation-three-four-row-cutoff.md)
covers every one-critical qualifying m>=786433. Its 32 affine residue
cases end in a strict pending-digit contradiction at relative boundary19.
At boundary18 the first two normalized rows are

    (0,0,1,2m-196606),
    (0,1,1,(3m-393179)/2).

The first row's possible next inputs are196607 and m+196607. The
second pending digit is at least `(3m-393181)/2`; its gap over both
inputs is at least `(m-786395)/2>=19`. These identities were proved
on that unbounded domain and cannot simply be reused at smaller m.

The new [finite-remainder theorem](odd-valuation-three-finite-remainder.md)
uses an adaptive reference on the adjacent band

    25<=m<=786425, m=256u+r, r=1,9,...,249.

For a current stationary state (c,d,k) and next high carry D, it computes

    k'=b(1+d)-2k-1+c-2D,
    r'=k'+D-d,           stationary output=r+r'.

Both next high carries are retained whenever their raw stationary column
and containing ordinary range are legal. P1 changes just the outputs
of columns -1 and0 by subtracting m. Every exact integer interval of u
is propagated through all four rows. Domains merge only when adjacent
or overlapping, and singleton states are specialized to constant keys.

The stopping rule is essential. A branch stops at either A(k=1) or
its complement D(k=2m-1), retaining every terminal stack. One of these
is the actual root after orienting the critical site. Stopping only at
A could continue past an actual complemented root and yield a false
emptiness proof. A later critical site also stops the branch: it either
violates the one-critical hypothesis or returns to a critical cycle
before reaching either root. Neither possibility discards a qualifying
single-critical complete root path.

The complete certificate has1402 layers and12723312 state/domain
records. All nonstopped frontiers are empty by boundary58. Four
parameters reach a stopping root:

| m | b | Root boundary | Raw stacks | Arithmetic disposition |
| ---: | ---: | ---: | ---: | --- |
| 25 | 51 | 9 | 344 | Two critical sites |
| 217 | 435 | 12 | 256 | Root orbit meets traps |
| 7633 | 15267 | 21 | 5824 | Root orbit meets a trap |
| 112345 | 224691 | 21 | 448 | Positive, exactly one critical site |

The small omitted m=1,9,17 are also disqualified: m1 and17 meet traps;
m9 has no critical site. Thus base224691 is the only possible fourth-
predecessor exception in the entire one-critical valuation-three class.
The compact layer hashes commit to complete states and domains. Their
role is comparison against a separate reconstruction; hashes or matching
aggregate counts alone do not prove completeness.

## 4. The exception is real, and the fifth row dies

The [exceptional-depth package](odd-valuation-three-exceptional-depth.md)
settles the remaining reachability obligation. At base224691,

    m=112345, N=449389, L=74154,
    critical A index=74133, reset index=74130.

The modular root starts at224697 and follows multiplication by -2.
It returns after exactly74154 steps, meets no trap, and has the stated
single critical site. The witness's first three rows follow the stationary
raw path throughout the prefix. The outer row differs at only two
boundary states:

    q_outer(74129)=(0,0,1,0,105323),
    q_outer(74130)=(0,0,0,0,14042).

At column74129 its input is7021 instead of119366; every other prefix
input is stationary. The two changed columns obey the forward digit
equations in Section2. All four rows start at `(0,0,1,1,1)`, an actual
permitted exterior Q root. A saved24-column coupled tail then reaches
the final root boundary. This proves `Pre^4(P1)!=empty` over the full
word, rather than merely from a hypothetical reset stack.

The corresponding complete five-row reset product has layer counts

    64,960,3904,1120,3840,2624,1920,2560,2176,1664,0.

It dies at relative boundary7, before the root returns at21. Every
complete fifth predecessor must pass through this reset superset;
therefore `Pre^5(P1)=empty`. The proof needs no assertion that the
64 incoming stacks are themselves reachable.

Combining this exception with Section3 and the frozen unbounded theorem
gives the sharp universal prefix result:

**Theorem 1.** Every stationary-positive, one-critical valuation-three
odd base has `Pre^5(P1)=empty`. Exactly one base in this class,
base224691, has `Pre^4(P1)!=empty`.

Sharpness here concerns the complete necessary P1 relation. The witness
has unrestricted terminal carries. It is not a finite integer chain,
and does not establish an actual five-map first entry.

## 5. Temporal consequences and the remaining center question

Consider a six-edge necessary chain into S. Its penultimate word is
one of S,P1,P2,P3. Each nonstationary option would have five incoming
edges; the last five, two, or three of them contradict Theorem1 or
the frozen P2/P3 exclusions. The penultimate word is therefore S.

Every actual map from width at least2L gives one of these necessary
edges. A first entry later than five would contain a final six-edge
chain with nonstationary penultimate word. This is impossible. Loss
followed by recovery is also impossible: if a putative recovery segment
is too short, prepend stationary self-edges in the necessary relation.
This use of self-edges makes no claim about finite-center realization
of the prepended segment.

For every base except224691, the same argument using four incoming
P1 edges gives the stronger bound four. At width2L-1 reflection of
the center gives one necessary edge into the first image. In the
four-row regime, all possible first entries reduce to horizon four:
horizons one and two fail by the short-boundary lemma; horizon three
fails by the odd-interval/empty-center carry parity; later horizons
fail by the unrestricted chain conclusion. The final penultimate word
must be P1.

In the exceptional five-row regime, the existing argument only reduces
the short-boundary possibilities to horizons four and five. It would
be invalid to import the horizon-four-only center graph there. The
actual center equations at the fifth horizon remain a separate target.
The two horizons leave retained residual widths three and four,
respectively, since (2L-1)+h-2L=h-1. The existing three-digit graph
therefore cannot cover the additional horizon by changing only a bound.
The universal temporal theorem alone supplies neither a general minimum
entry width nor an all-width depth coefficient.

## 6. Exact fourth-entry centers

The [center-filter theorem](odd-valuation-three-fourth-entry-center-filter.md)
replaces free target-center enumeration by exact terminal gates on three
full-root P1 predecessor rows. They encode a reflected outer last
column with even input, an empty middle center, and the actual inner
one-digit center followed by the two-digit P1-to-S closure. These are
necessary and sufficient gates for the width2L-1, horizon-four language.
Full-root reachability remains part of the test.

For the inner terminal row write

    (a,1-a,e,f,1-e+f),
    u=2z+a-b(1-a),

where z is its actual source center digit. The complete local condition is

    u odd, 1<=u<=2m-1,
    f=0 for u<m, f=1 for u>=m,
    u=m requires e=1; otherwise e is free.

After the following map and stripping S, the width-three residual is

    q_T=2T(b+1)+1,       T=2u+1-2mf,
    T odd, 1<=T<=2m-1.

Its low-first retained digits are

    [2T+1,2T,0]                 when T<m,
    [2(T-m),2(T-m),1]           when T>=m.

All odd T occur locally. This does not mean each passes the complete
root language. There is also a useful literal predecessor identity:
`q_T=Q_b(T,2)`, where the width-two source is `[T,0]`. The base3507
witness specializes to T3487 and residual `[3468,3468,1]`.

## 7. A finite graph equivalent to unbounded stationary depth

Assume the four-row regime, its horizon-four boundary theorem, the
center filter, exact stationary padding, and L>=3. The
[return reduction](odd-valuation-three-center-return-reduction.md)
uses m vertices, the odd T in [1,2m-1]. There is an edge T->U exactly
when all2L literal Q maps from `(q_T,3)` are defined and their final
radial exterior and literal residual are `S[q_U]`.

A vertex has at most one outgoing edge. The horizon is forced: width3
reaches2L-1 after2L-4 maps, and the short-boundary theorem permits
first S entry only four maps later. Thus any first S occurrence from
q_T is exactly at time2L. If no edge exists, the kernel never acquires
S, even if its Q trajectory stays defined much longer.

A cycle of r graph edges yields the exact radial identity

    Q_b^(2Lr)(q_T,3)=S^r[q_T].

Stationary padding composes the next edge inside every acquired block,
so repetition gives an infinite Q orbit from a fixed finite seed. Equal
radial exteriors are sufficient because each next addition depends on
opposite-digit sums and the literal center.

Conversely, suppose a trajectory from one finite seed has unbounded
outside S-depth. No recovery permits stripping each first-acquired S
block from the subsequent trajectory. An inner overflow would change
S and prevent any later recovery, so each stripped map is defined.
At initial width n>=2L the conditional bound four leaves a residual
width at most

    n+4-2L=n-(2L-4).

Repeated stripping must reach an initial width below2L. Its first entry
then leaves a q_T. Unbounded remaining depth forces arbitrarily many
graph edges, hence a directed cycle in the finite graph.

**Theorem 2.** Under these explicit four-row hypotheses, the finite graph
has a cycle if and only if some Q trajectory from a fixed finite seed
has unbounded S-depth. If the graph is acyclic with longest path H,
then H<=m-1 and every initial width n satisfies

    S-depth <= H+1+floor(n/(2L-4)).

A sharper equivalent-use implication is

    depth>=H+2 => n>=2L+(2L-4)(depth-H-2).

The inequalities follow by induction using the positive width decrease;
widths below2L have depth at most H+1. They include an S occurrence at
time zero. They do not exclude infinite trajectories that avoid S.

The complete base147 control has L42 and73 vertices. Twenty-five
kernels become undefined before horizon84,48 survive that horizon,
and none has exterior S. Thus its graph is empty. A separate complete
raw four-row control empties at absolute boundary17. This example is
a control of the reduction; older work already excluded stationary
growth in the small-base range. Base3507's graph is empty by its frozen
minimum entry width1391, without a new exhaustive graph replay.

## 8. A usable first-site encounter with two critical sites

The one-critical finite classification does not apply when two critical
sites are present. The [two-critical encounter theorem](odd-valuation-three-two-critical-encounter.md)
uses the first-site two-row length-one seed and all-history memory
instead. Put `g=-2`, `P=L/2`. Critical coordinates are opposite units,
so `g^P=-1`. The Jacobi symbols at N=13 modulo32 force P even;
therefore

    ord_N(4)=P,          4^(P/2)=-1.

If the first critical index is i1, both critical sites fit inside the
root word at i1 and i1+P. Hence i1<P and the next actual exterior
root is at relative time `L-i1>P`. A complementary-root coordinate
inside this arc is not the end of the word.

The exact deletion domain remains interior from phase2 through P.
The second selected interval, of any length up to three, can first
modify output column P-3. Consequently safe even starts for a four-
column killing window are

    2,4,...,P-8.

The last window ends at boundary P-4. Starting at P-6 would already
use a possibly changed column and is not justified.

The reviewed memory theorem retains every earlier exceptional history
on this nonrepeating segment. For N>=2^36 it gives
`|s_j|<(N-105)/36`. Substitution in the parity-free window yields the
exact C-coordinate interval

    I=[ceil((25N+111)/144), floor((103N+57)/576)].

The reflected interval -I works by digit complementation. If U counts
the units in I, inclusion-exclusion and the fact that every prime
dividing N is at least seven give

    U/phi(N)>=1/192-321/(192N)-1/sqrt(N)>1/193.

For every nonprincipal character modulo N, the inherited conductor
argument bounds an interval sum by `B=2 sqrt(N)(1+ln N)`. Averaging
character extensions from `K=<4>` retains the principal contribution,
with normalization `1/[G:K]`. Thus the complete coset count satisfies

    F=#{h in K: -3h in I} >= P U/phi(N)-B.

Because K is antipodal, the indicator of `J=I union (-I)` has time
period P/2. The even spatial phases2 through P contain exactly F
visits to J. This is an exact folding identity, not a uniform-spacing
assumption on an arbitrary short orbit prefix.

## 9. The four discarded phases and the infinite application

The only late even starts are P-6,P-4,P-2,P. At phase P-2h their
coordinate is `3/4^(h+1)` modulo N. For h0 through3, the normalized
coordinate is `(A+e/N)/256` with

| h | Possible A | e |
| ---: | --- | ---: |
| 0 | 64 | 192 |
| 1 | 16 | 48 |
| 2 | 68,196 | 12 |
| 3 | 17,49,81,113,145,177,209,241 | 3 |

Meanwhile J/N is contained in
`[44,46]/256 union [210,212]/256`. Every listed open unit cell misses
these intervals; even the coefficient209 stays strictly below210.
Thus none of the four omitted starts contributes a visit. Every visit
counted by F is safe.

The strict inequality

    L>772 sqrt(N)(1+ln N)

makes F positive and therefore forces extinction before the second
modification. This proves `Pre^2(P_(1,ell2))=empty` for every
`ell2=0,1,2,3`. A full-frequency prefix argument is also valid but
gives the weaker bound
`L>1544 sqrt(N)(1+ln N)(2+ln N)+16`. Its zero-frequency term must
not be dropped. The complete-count improvement specifically uses the
proved two-critical symmetry and the terminal audit.

The simpler sufficient conditions are `N>=2^38` and `L>=N/16`.
At2^38, the logarithmic upper bound `ln2<7/10` gives

    772(1+ln N)/sqrt(N)<13317/327680<1/16.

The ratio decreases thereafter. The all-exponent arithmetic theorem for
p6661 gives positivity, exactly two critical sites, and order
`L=2220*6661^(k-1)` for every k>=1. This arithmetic theorem precedes
and is independent of the older valuation-two local-window application.
Modulo32, precisely `k=7 modulo8` gives valuation three. Such k start
at seven, so N>2^84 and `L/N=2220/6661>1/16`. These yield an explicit
infinite family covered by the new encounter theorem.

## 10. Failed routes retained in the record

Several tempting shortcuts were rejected during this continuation.

* Extending the large-base frontier identities to all smaller parameters
  would miss base224691. The first finite producer's final assertion
  that every stopping-root parameter was disqualified failed, prompting
  the explicit reachability investigation.
* A local448-stack survivor did not initially prove a full-root witness.
  The sparse prefix and complete tail close that particular gap. A
  discarded scratch probe had confused normalized and raw pending values.
* Stopping at only the A root would mishandle references complemented
  from critical D. Both root orientations are retained in the finite proof.
* Fourth-predecessor nonemptiness does not prove actual five-map entry:
  its terminal carries have not been closed by finite-center equations.
* Every q_T has a short predecessor, but it does not follow that its
  forward orbit terminates quickly. At base3507,1689 of1753 kernels
  remain defined after128 maps. The64 early failures cannot decide the
  other trajectories. The graph is empty there for an independent
  minimum-width reason.
* A small-memory theorem does not guarantee a usable window visit.
  The two-critical result additionally proves an exact orbit count and
  excludes every unsafe late phase. Its argument cannot be transferred
  unchanged to a shorter single-critical tail without antipodality.
* First-site two-row extinction is not a second-site reset after arbitrary
  earlier history, and is not an all-width growth theorem.

## 11. Verification, reproducibility, and remaining work

The [integration audit](odd-valuation-three-five-row-integration-audit.md)
records the final review roles, exact evidence counts, source bindings,
and checkpoint commands. The finite-band proof is reconstructed by
independent sum/difference columns; the exceptional witness is checked
by direct forward digit equations and its complete local layers by the
separate inverse engine. The center and encounter theorems have their
own written reviews and exact arithmetic controls. A separate
[composition review](odd-valuation-three-five-row-paper-review.md) checks
the implications in this synthesis. Its reviewer authored the finite
remainder and exceptional packages; the independent authorship review
of those components is attributed to the endpoint reviewer. Neither
this synthesis nor those reviews are proof-assistant formalizations.

The frozen predecessor contains2300 direct non-overview bindings over
2292 distinct paths. Its2295-file inventory remains intact; only the
two inherited overview documents are updated. Every other addition is
a new file. Historical test suites and producers are not rerun as a
substitute for the focused proof checks.

The next finite-center target is the exceptional base's two possible
short-boundary entry horizons. For the other one-critical valuation-three
bases, a symbolic invariant or exact evaluation of the m-vertex return
graph could settle stationary growth without a full minimum-width census.
The two-critical route still needs the missing later-history reset and
coverage outside the sufficient order/size conditions. Other valuations
and unrestricted auxiliary persistence remain open in this continuation.
The research goal remains active.
