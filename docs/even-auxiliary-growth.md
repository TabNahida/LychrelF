# Even-base auxiliary growth: complete padding branches and finite searches

## 1. Results and distinctions

This investigation targets actual finite-seed persistence for the
retained-width auxiliary map

    s=c+R_m(c),
    Q(c,m)=(s+R_m(s)+1,m+1), provided s<b^m.

No new infinite finite seed is proved in a base other than four. The
new all-index results are instead:

* Every even-base stationary Q root-return block has an exact
  two-branch center identity, including inner overflow.
* Among the selected stationary root-cycle rays, base four is the only
  even base in which an orbit can eventually agree with the entire
  stationary radial ray at every time. A finite center defect is not
  covered by this exclusion.
* An eventually periodic sequence of pure repdigits, gaining one
  retained digit per Q map, exists only for the base-four all-ones
  family.
* Critical-tail rays reduce finite-center persistence to a partial map
  F, with exact padding and source-domain equivalence. Explicit Q-to-F
  heads are recorded for bases 6, 122, and 140. A further exact
  conjugacy identifies this persistence problem with the raw core;
  the change of coordinates alone does not simplify the open problem.

The new searches find genuine finite growth edges in bases 14 and 34,
but no cycles in the declared bounds. Base 122 receives a separate
survival investigation because another research branch has found a
stationary outer head capable of transporting Q into P. A long-lived
base-122 candidate is explicitly continued to failure; survival beyond
an initial cap is not treated as evidence of a theorem.

The frozen predecessor is `results/auxiliary_checkpoint_verification.json`,
SHA-256 `659f70e8a32e23fd2cd4cdf484853e726942db2f8413aa9f71354f9c306be8c1`.
Its 1,169 non-overview bindings must remain unchanged. All results here
are new files and do not revise that checkpoint.

## 2. Completing the root-padding identity

Take an even base b>=4 and any stationary carry cycle that returns to
the Q root (0,0,1,1,1). Let its radial word be S of length L. The
frozen stationary-padding proof gives, with K=b^L,

    U=sum S_i*b^i,       V=sum S_i*b^(L-1-i),
    0<=U,V<K,
    U+R_L(V)+1=K+D,      0<=D<K,
    V+R_L(U)=bJ,         0<=J<K.

The opposite digit sums of D and J are S. A final returning carry edge
forces

    S_(L-1)=b/2.                                           (1)

Here is an argument independent of any bound on the period. Write the
state before that edge as (c,d,e,f,k), its input pair sum as u, and its
two first-sum digits as z,Z. The target first carries are both zero, so

    z=u+c,             Z=u-bd.

Both are legal digits. This forces d=0: if d=1 then u>=b, contradicting
z<b. The target high second carry and pending digit are both one,
which gives z+Z=bf. The target low second carry is one; hence f cannot
be zero. Thus 2u+c=b. Since b is even and c is a bit, c=0 and u=b/2.

Consequently V has low digit b/2 and adding one does not propagate:

    R_L(V+e)=R_L(V)+e*b^(L-1),  e=0,1.

Also the highest digit of D is at most b/2, by the last radial sum
(1). Therefore D+b^(L-1)<K. Both additions are controlled for the
overflow branch as well as for the already proved nonoverflow branch.

For an arbitrary center (c,m), let M=b^m and put

    e,h=divmod(c+R_m(c),M).

The enclosing Q map always exists, and its exact radial description is

    Q(S[c]) = (S_0,...,S_(L-2),b/2+e)
                [h+R_m(h)+1+eM].                          (2)

The new center has width m+1. Its maximum is 3M-1, which fits bM for
b>=4. Empty centers have e=0,h=0 and output center one. Equation (2)
is independent of exterior digit splits, since the first sum depends
only on opposite sums and the literal center.

In particular the output padding equals S **if and only if** the
inner Q is defined. The outer source domain remains larger than the
inner domain. This is output-pattern equivalence, not source-domain
equivalence. The proof applies to every even-base stationary root
return, not only the finite selection tested in the certificate.

The finite control set uses all 32 selected root cycles through base
150, at center widths zero through two, with both endpoint exterior
splits. It checks 16,200 literal cases covering both branches. These
checks supplement the all-parameter last-edge and block argument.

## 3. Why completely stationary radial orbits stop outside base four

Let S be the root-cycle word selected by the frozen even-base modular
classification. Consider the restricted architecture in which, from
some time onward, **every** opposite pair of every finite word agrees
with the corresponding position of S repeated forever. There is no
unspecified residual defect in this hypothesis; an odd central digit
is the only unpaired position.

Word width increases by one at every Q map, so eventually it is a
multiple 2kL. At such a time the entire word is radially S^k with an
empty center. Applying (2) twice gives

    Q^2(S^k[empty])=S^k[Q^2(empty)].                       (3)

Both center maps exist: Q(empty) is the one-digit word 1, and the next
value is 5 at width two. In every even base b>=6 those two retained
digits are (5,0), so their opposite sum is five. Continued agreement
with the stationary ray would require S_0=5.

For a selected root cycle at b>=6, the frozen modular construction
takes the root coordinate b+6 to 2b+2, the ordinary state
(0,1,1,0,b-5). The stationary column formula therefore gives

    S_0=b-3.

The required equality S_0=5 would force b=8. But base eight is an
obstruction case, since 10,20 are 10,-3 modulo 23; it has no selected
stationary root cycle. Thus the restricted architecture is impossible
for every selected root-cycle base other than four.

At b=4 the selected word is S=(2), and Q^2(empty)=11 in base four has
pair sum two. The known all-ones orbit realizes the exception.

This argument excludes agreement from any sufficiently late time, not
merely agreement from the initial seed. It does not exclude a bounded
or changing center defect, temporal changes of the outer ray, or the
more general S-growth-cycle construction. The positive finite edges
in Section 6 are compatible with this distinction.

The stronger base-nineteen depth obstruction does not transfer to
these even bases. A concrete counterexample is available already in
base 34. Take a width-seven source whose three radial sums are
(15,20,42) and whose middle digit is 8. Its first Q output has width
eight and full radial word S=(31,38,24,17). Its second output is
radially S[1] at width nine. Thus at time two a seven-digit source
already contains an eight-digit S block, contradicting the analogous
source-width bound. The finite center closure that failed in base
nineteen can succeed here. The certificate records the exact source
and both outputs, so this unsuccessful attempt to generalize that
earlier proof is retained as an explicit counterexample.

In decimal integers with retained widths, the exact trajectory is

    (12380299,7) -> (48229722497,8) -> (3323602658916,9).

The source width is seven, strictly less than 2*len(S)=8, while the
second output already has prefix S. This refutes the proposed even-base
depth bound itself, not only one premise in its proposed proof.

## 4. Pure repdigit families

Write R_m=(b^m-1)/(b-1). A nonzero pure repdigit is dR_m, with
1<=d<=b-1. Its first addition fits exactly when 2d<b. In that case
the sum has digit 2d in every position and is unchanged by reversal,
so

    Q(dR_m,m)=4dR_m+1.

For this to equal a repdigit eR_(m+1) at all sufficiently large widths,
comparison of coefficients of R_m gives

    4d=be,       e=1.                                    (4)

If the repdigit value is allowed to vary with a fixed finite temporal
period, (4) still applies on each phase's unbounded subsequence of
widths. Every target phase has digit one, hence every source phase
does too, and b=4. For a single fixed digit this can equivalently be
written (b-4)dR_m=1-d. Zero cannot form a persistent repdigit family,
because Q(0,m)=1 rather than a wider zero word.

Thus the base-four all-ones family is the unique eventual periodic
repdigit architecture. This does not classify repeated blocks of
length greater than one or words with exceptional boundary digits.

## 5. A critical-tail center map for bases 122 and 140

A critical-tail stationary Q ray eventually has state
(0,1,1,0,b-1) and repeated radial sum b-1. Its compatible finite center
has a different partial evolution. Define

    M=b^m,
    h=c+R_m(c)-M,
    F(c,m)=((b-1)M+h+R_m(h)+1,m+1),

with both domain conditions

    c+R_m(c)>=M,        h+R_m(h)+1<M.                     (5)

The first addition must overflow and the normalized second addition
must not. F is distinct from both P and Q.

Let A be the finite prefix of the selected critical-tail Q ray. For
bases 6, 122, and 140 its lengths are respectively 2, 17, and 23. With
the usual U,V polynomials, the certificate checks the exact constants

    U+R_L(V+1)+1=b^L+D,
    V+1+R_L(U)=bJ+(b-1).

The flanks D,J have radial word A, and all their normalized digits fit.
For every center on the F domain these equations give

    Q(A[c])=A[F(c)].                                     (6)

Thus an actual infinite F seed would give an infinite Q seed in these
bases. This is an implication with two explicit domain inequalities;
the existence of the stationary critical tail alone does not provide
such a seed. Literal radial controls at widths zero through two check
199 defined cases and 605 domain failures across the three bases.

There is a particularly simple F padding theorem, valid for every
base b>=2. Put T=(b-1), a single opposite sum. Then

    F(T[c]) is defined iff F(c) is defined,
    F(T[c])=T[F(c)] on that domain.                       (7)

To prove this, normalize the first sum of T[c]. It overflows precisely
when the inner sum does. On that branch its low flank is b-1, center
is h, and high flank is zero. Its second sum plus one is

    b*(h+R_m(h)+1)+(b-1)*b^(m+1).

It stays below b^(m+2) exactly when the second condition in (5) holds.
The F output has new high digit b-1 and low digit zero, so its exterior
opposite sum is T and its remaining literal center is F(c). Unlike
the Q padding, (7) is an equivalence of source domains.

For another exact description, complement the center: x=M-1-c. Put
v=x+R_m(x)+1. Complementing the F output at width m+1 gives

    x'=v+R_m(v)-M,
    provided v<M and v+R_m(v)>=M.                        (8)

This is the compressed P value with its leading overflow contribution
subtracted, not P itself. Formula (8) is an additional algebraic route
to study F; it makes no ordinary reverse-and-add assertion.

The [fixed-head investigation, Section 8](auxiliary-head-embeddings.md)
identifies the exact relation to the raw core for every base b>=2.
Writing F_raw for that core and I_b(v,m)=((b-1)b^m+v,m+1), it proves

    F(I_b(v,m)) is defined iff F_raw(v,m) is defined,
    F(I_b(v,m))=I_b(F_raw(v,m)).                           (9)

Every F output has leading retained digit b-1 and is therefore in
the image of I_b. Consequently an infinite finite-seed F orbit exists
if and only if an infinite finite-seed raw-core orbit exists. The proof
includes both source-domain inequalities and the width-zero boundary.
F remains useful for expressing the critical-tail carry structure,
but it does not provide an independently easier persistence problem.

## 6. Complete bounded growth searches

For each selected Q padding S of length L, the engine enumerates
every radial center in the declared width range and follows 2L, 4L,
and 6L actual Q maps. It records all edges

    Q^(2Lq)(C)=S^q C',      q=1,2,3,

with unchanged residual width. Each radial code represents all source
digit splits, because Q depends only on opposite sums and the middle
digit. The engine uses digit arrays; growing word values never enter
a fixed-width machine integer.

| Base | Padding length L | Center widths | Inputs | Edges for q=1,2,3 |
| ---: | ---: | --- | ---: | --- |
| 4 | 1 | 0–8 | 4,401 | 565,89,42 |
| 12 | 10 | 0–10 | 10,239,636 | 0,0,0 |
| 14 | 6 | 0–10 | 22,627,122 | 138,0,0 |
| 24 | 5 | 0–8 | 7,531,681 | 0,0,0 |
| 34 | 4 | 0–8 | 30,837,321 | 1,118,0,0 |

The total is 71,240,161 radial inputs. Base four supplies known
positive controls, including empty-center and all-ones growth cycles.
The other four bases have no directed cycles, even in the union of
the three return relations. Every recorded edge in bases 14 and 34
has no outgoing growth continuation in the declared graph; maximum
path length is one. This is finite evidence, not an all-width exclusion.

The F engine uses (7) with two, four, and six maps. It covers base-six
center widths 0–8 and base-122 widths 0–6, for 21,666,835 radial inputs.
Neither union graph has a directed cycle. Their maximum accumulated
block counts along paths are four and three, respectively. These
finite graphs neither establish nor disprove infinite F persistence.

All reported edges are replayed using literal Python integers and the
partial domain conditions. This is not a second independent complete
census of nonedges. Larger widths, other blocks, other durations, and
nonperiodic finite-center evolution remain outside the searches.

## 7. Long finite trajectories in bases 122 and 140

A separate complete census at retained widths zero through four uses
a cap of 1,024 successful Q maps. Counts of cap survivors are:

| Base | Width 0 | Width 1 | Width 2 | Width 3 | Width 4 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 122 | 0 | 0 | 1 | 189 | 390 |
| 140 | 0 | 0 | 0 | 4 | 6 |

The base-122 width-two survivor has radial code 23 and literal retained
word (23,0), least significant digit first. Continuing it exactly gives
1,236 successful maps, after which the first sum fails the Q domain.
The base-140 width-three example with radial code 2,250 similarly
fails after 1,265 successful maps. Both failures are independently
replayed with Python integers. Their intermediate words use most or
all base digits and did not reveal a short repeated-word pattern in
the inspected checkpoints.

The remaining cap survivors are unresolved finite experiments. A cap
is not a stopping-time upper bound or an infinity proof. In particular,
the first candidate's continuation demonstrates why the cap table
cannot be promoted to infinite persistence.

## 8. Reproduction and next mathematical targets

The implementation is `lychrelf/even_auxiliary_growth.py`. The three
engines are `scripts/even_auxiliary_growth.cpp`,
`scripts/even_auxiliary_critical_growth.cpp`, and
`scripts/even_auxiliary_lifetime.cpp`. The first two take base, maximum
center width, maximum block count, minimum center width, and a
comma-separated radial padding. The lifetime engine takes base,
maximum initial width, and a finite step cap.

The certificate producer can reuse the completed census without
repeating the large search:

```sh
python3 scripts/certify_even_auxiliary_growth.py --input-results /tmp/even_auxiliary_growth_inputs.json
python3 scripts/validate_even_auxiliary_growth.py
python3 scripts/crosscheck_even_auxiliary_engines.py
python3 -m unittest tests.test_even_auxiliary_growth tests.test_even_auxiliary_growth_validation -v
```

Running the producer without the cached-input argument recompiles and
repeats the declared census ranges. The certificate binds the source
files, predecessor checkpoint, all exact block constants, controls,
edge lists, graph results, and explicit finite-evidence limits.

The temporary cached-input file is a convenience for this run, not a
required repository input. The same census inputs are embedded in
the certificate under `census_inputs` and can be extracted to a new
JSON file when regeneration of source bindings is needed. Final
verification reads the saved certificate directly.

The [independent validator](../scripts/validate_even_auxiliary_growth.py)
imports no new producer arithmetic. It reconstructs block constants
from the frozen carry witnesses, checks both root-padding branches and
the critical complement identity, and replays the base-34 counterexample.
It independently follows all 1,952 recorded Q edges and 47,096 recorded
F edges, using topological elimination and longest-path dynamic
programming to check the graph conclusions. It also follows 56 recorded
lifetime examples and the two explicit failures after 1,236 and 1,265
successful maps. Lifetime cap totals and the large absence census are
not independently enumerated a second time. The all-index implications
remain written proofs, supplemented by these finite checks.

Eighteen corruption and boundary tests check the independent verifier,
in addition to ten producer-focused tests. They reject altered block
constants, false source-domain equivalence, changed counterexample
values, incorrect edge targets or weighted path bounds, false cycle
witnesses, altered stopping times, and unsupported infinity claims.

An additional [engine cross-check](../results/even_auxiliary_engine_crosscheck.json)
compiles all three C++ engines and compares their entire small-scope
JSON outputs with standalone integer arithmetic. It covers Q bases
4,12,14,24,34 at widths 0--4, F bases 6,122 at widths 0--3, and
lifetimes in bases 122,140 at widths 0--2 with cap 32. All 39 output
rows, 43,239 inputs, and 91 growth edges agree, including failures,
survival counts, ordered edge lists, and lifetime examples. The
[reproduction script](../scripts/crosscheck_even_auxiliary_engines.py)
imports no producer arithmetic. Its report binds every compiled source
and the checker itself, and verifies unchanged bytes across execution.
This is complete enumeration within the small scopes only.

For base 122, an infinite F center would solve the raw-core persistence
problem by (9). A different Q family with a persistent finite defect
may offer a different route, but must retain a fixed finite source. The
root-cycle bases require a center architecture more flexible than a
completely stationary radial word. The two-branch identity now states
exactly how an inner domain failure changes the last padding pair,
which is useful information for tracking such defects rather than
assuming they disappear.
