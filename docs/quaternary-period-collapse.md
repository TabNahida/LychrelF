# Every infinite quaternary Q orbit eventually has two-map growth

## 1. Result

Retain leading zeros and define

    h=c+R_n(c),
    Q(c,n)=(h+R_n(h)+1,n+1), provided h<4^n.

A radial word consists of opposite-digit sums followed by an odd central
digit when present. Put S=(2), and let N remove every initial S pair.
The [normalization theorem](quaternary-auxiliary-normalization.md) proves
that every infinite finite-seed Q orbit eventually enters a finite cycle
of normalized two-map states. The present theorem resolves its remaining
period question.

**Period-collapse theorem.** Every finite cycle of N(Q^2) is fixed.
Consequently every infinite finite-seed Q orbit eventually enters the
exact two-map growth language

    L_1={C : radial(Q^2(C))=S radial(C), both maps defined}.

For every positive integer p, the all-width growth languages satisfy

    L_p={C : radial(Q^(2p)(C))=S^p radial(C), all maps defined}
       = L_1.                                         (1)

In particular all longer normalized periods are excluded at once,
including periods that were not covered by the earlier p=2,3,4 proofs.
No source-width or temporal-period cutoff is used. The finite certificate
has 26 recurrent interface profiles with 2,070 saved carry arcs. Its
closure is in spatial interfaces; it does not enumerate temporal periods.

After a sufficiently late actual Q term E, the literal orbit has the
form

    Q^(2j)(E)   = 1^j E 1^j,
    Q^(2j+1)(E) = 1^j Q(E) 1^j,  j>=0.                (2)

This classifies eventual growth of every infinite auxiliary Q orbit.
Q remains different from ordinary reverse-and-add. There is no new
ordinary Lychrel existence or nonexistence claim, no claim that every Q
seed survives, and no claim of a width-independent entry-time bound.

## 2. The exact map on a constant-width normalized cycle

The frozen width argument is needed first. Every state on a cycle of
N(Q^2) is the normalization of an actual Q image, by taking its previous
cycle state and applying two maps. The [frozen image-prefix and small-center
proof](quaternary-auxiliary-normalization.md) makes normalized width
nonincreasing on every infinite orbit of such states. Thus all widths
on a cycle are equal. Since two Q maps add two physical digits, every
cycle edge strips exactly one S pair.

It therefore suffices to exclude nonfixed finite cycles of the partial
same-width radial relation T:

    radial(Q^2(C)) = S radial(T(C)),
    C and T(C) have no initial S pair.                 (3)

Both Q maps in (3) must exist. A word with no disjoint pairs is also
normalized. We consider all normalized radial sources in (3); imposing
the exact normalized-image language is unnecessary for this proof.

For one Q row q=(c,d,e,f,k), the exact local equations are

    s+c = u+4c',        s+d' = v+4d,
    u+v+e = a+4e',      u+v+f' = z+4f,
    output=a+k,        next=(c',d',e',f',z).            (4)

All carries are bits and all digits are in 0,...,3. Roots are
(0,0,1,0,0) and (0,0,1,1,1). Compose two rows: the first output symbol
is the second row's input. Its final output is the next radial pair
of Q^2(C). The roots enforce the first-sum domain in both Q maps.

The output in (3) is shifted by one radial pair. A prefix relation for
T therefore needs one input pair of lookahead. Discarding that pair
was the reason simple prefix-only rank arguments could retain false
temporal cycles. The interface construction below keeps it exactly.

## 3. Interface meaning and the preservation invariant

At spatial depth r, a profile has finitely many vertices V and arcs

    (v,w,s,q_0,q_1).                                  (5)

An occurrence of a profile comes with an injective dictionary assigning
a distinct length-r radial prefix word W_v to each vertex v. The arc
means that the two Q rows can read the r+1 source pairs

    W_v s

and emit the r+1 pairs

    S W_w,

ending in the saved carry stack (q_0,q_1). The source suffix and middle
have not yet been read. The extra source symbol s is indispensable.
Several carry paths with the same source and target are retained.

The profiles may omit arcs already proved irrelevant to temporal
cycles. The invariant required for the proof is one-way:

> For any actual periodic T orbit with sufficiently many source pairs,
> all of its depth-r transitions occur among the arcs of one profile
> occurrence, with a single injective prefix dictionary for that orbit.

No converse realization claim is made. A profile arc need not have a
finite center completion, and a projected cycle need not be an actual
cycle. Dropping such restrictions can only add candidates; the final
center calculation removes them exactly.

At depth zero there is one vertex representing the empty prefix. Read
one source pair s from each of the four pairs of Q roots, and retain
exactly the paths whose final emitted output is two. These are the root
arcs (0,0,s,q_0,q_1). They express precisely the required leading S in
(3). Root arcs are used to build depth one; widths below four are checked
separately in Section 6.

## 4. Spatial extension and safe temporal SCC pruning

Given (5), read one additional source pair a through the saved stack.
If its final output is t and its updated stack is (q'_0,q'_1), create

    ((v,s),(w,t),a,q'_0,q'_1).                         (6)

The child source and target prefix words are W_v s and W_w t. Their
length is r+1, and the source lookahead is now a. This is exactly the
same invariant one spatial level deeper. The child dictionary on pairs
(v,s) is injective because the parent dictionary is injective and the
last symbol is retained.

For the first extension only, reject s=2 or t=2, enforcing that source
and target in (3) are normalized. At later extensions every digit sum
0,...,6 is allowed.

Forget the saved lookahead and carry labels temporarily, obtaining the
directed graph on child prefix vertices. A closed temporal walk lies
entirely inside one strongly connected component (SCC). If the walk is
constant, that vertex has a self-loop; it must not be removed. Therefore
retain every SCC containing a cycle, including every singleton with a
self-loop, and retain **all** labelled arcs internal to that SCC.
Discard only arcs crossing components or attached solely to acyclic
vertices. These discarded arcs cannot belong to any temporal periodic
orbit. Apply this operation after every spatial extension.

Each retained component is relabelled 0,...,k-1 by the lexicographic order
of its child vertices. The complete arc set and k form its profile.
Repeated profiles can be reused because (6) and the terminal equations
depend only on this finite data. Reuse does not identify different words
within a profile occurrence: its prefix dictionary remains injective.
Different occurrences of one profile can have different dictionaries.

This proves the preservation invariant inductively. It also explains why
hidden variation is not lost: a periodic orbit may project to one
self-loop at several successive depths, but those singleton components
are retained and extended. Different full words separate at a later
symbol or at the central digit.

## 5. Complete finite closure of the profile construction

Starting with the root arcs, the first normalized extension yields two
profiles. Exhausting (6) and the SCC operation produces exactly 26
profiles. No new profile is produced by extending any of them.

| Quantity | Exact value |
| --- | ---: |
| Profiles | 26 |
| Saved carry arcs across profiles | 2,070 |
| Sum of profile vertex counts | 120 |
| Largest profile vertex count | 15 |
| Largest saved arc count in one profile | 293 |
| Largest first-discovery spatial depth | 8 |
| Exact parity-specific terminal graphs | 52 |
| Terminal edges across those graphs | 643 |
| Terminal self-loops | 70 |

Depth eight is where the last new profile is discovered, not a source
width bound. Some profile transitions return to earlier profiles, and
can be followed to arbitrary spatial depths. Exact closure of this
finite transition system is what makes the induction unbounded.

The certificate stores every profile arc, every child component's
vertex dictionary, and its target profile index. The checker rebuilds
all local columns and every spatial extension, computes the recurrent
components independently, and compares their complete internal arc
sets. Thus a missing child component, missing carry arc, or premature
closure declaration cannot support the theorem.

## 6. Exact finite centers, and why no hidden cycle remains

Let an actual constant-width periodic T orbit have R>=2 disjoint pairs.
Use the invariant at depth r=R-1. Its profile arc (5) has read every
source pair; s is the last source pair. The target prefix W_w has R-1
pairs and its last pair remains to be produced by the middle closure.

For even source width, an even first-row center closes exactly when
c=d and e=f, yielding its pending digit k. Feed that digit to the second
row's odd closure:

    u=2k+c_1-4d_1,
    a=2u+e_1-4f_1,    0<=u,a<4.

The last target pair is t=a+k_1. This gives a terminal edge

    (v,s) -> (w,t).                                   (7)

For odd source width with middle digit x, close the first row by

    u=2x+c_0-4d_0,
    a=2u+e_0-4f_0,    0<=u,a<4.

It creates a new pair a+k_0. Pass that pair through the second row using
(4), obtaining target pair t and an updated second-row state. Close its
now-empty center by equality of both carry fronts; let its pending digit
be y. The terminal edge is

    (v,s,x) -> (w,t,y).                               (8)

The extra pair in the odd case is processed, not discarded. Equations
(7)--(8) include all domain and center conditions for both finite Q maps.
Every actual periodic orbit therefore projects to a closed walk in the
corresponding exact terminal graph of one profile.

For every one of the 26 profiles, deleting self-loops from each of its
even and odd terminal graphs leaves an acyclic graph. The certificate
stores nonnegative integer ranks which strictly decrease on every
remaining edge. The independent checker also establishes acyclicity
from the rebuilt edge set without relying on those ranks. Thus every
closed walk in every terminal graph is constant.

Unlike an earlier prefix projection, the terminal vertex encoding is
injective on complete radial words at this fixed width. In (7) the
prefix dictionary and last pair recover every pair. In (8) the central
digit is retained as well. A constant terminal walk therefore means that
the actual radial orbit itself is constant. It cannot conceal a cycle
among different finite centers with identical projections.

Widths zero through three have fewer than two pairs. All 35 normalized
radial sources at these widths are checked directly by literal Q
addition and the condition (3). Their only cyclic states are the empty
word and the single digit one; both are fixed. Together with the
unbounded profile argument, this excludes every nonfixed T cycle and
proves the period-collapse theorem using Section 2.

## 7. Consequences for every infinite orbit and for every L_p

The frozen normalization theorem supplies an eventual finite normalized
cycle for every infinite finite-seed Q orbit. The new theorem makes that
cycle fixed. Every edge on it adds exactly one S pair, and stationary
padding gives actual growth-language membership at each sufficiently
late phase. Apply Q once to the radial identity to turn each exterior
sum-two pair into literal digits one and one. Iterating the frozen
padding identity then proves (2).

For completeness, eventual membership alone does not imply L_p=L_1 at
the original source; the following argument handles that distinction.
If C is in L_p, the frozen padding identity supplies an infinite Q
orbit by repeating its p-block growth return. Write C=S^k D with D
normalized. The frozen survival-equivalence of S padding makes D
infinite, so all its inner Q maps exist. Commuting the padding through
2p maps and cancelling the k common initial pairs gives

    radial(Q^(2p)(D))=S^p D.

Hence the normalized sequence beginning at D closes after p two-map
blocks. Every state is an actual normalized image, including D by this
return. The width argument makes its widths constant, and the present
profile theorem makes every state fixed. In particular Q^2(D)=S D
radially. Padding back gives Q^2(C)=S C, so C is in L_1.
The reverse inclusion follows by repeated stationary padding. This
proves (1) for every positive integer p without a period bound.

## 8. Discovery, limitations, and verification

The earlier radius-three counterexamples show that a decreasing
potential depending only on a short prefix is insufficient. The new
construction keeps the omitted source lookahead and both full carry
rows, and repeatedly separates temporal SCCs before reading deeper.
Its intermediate profiles do contain nontrivial projected cycles, with
as many as fifteen prefix vertices. Those cycles are not treated as
real finite cycles: exact terminal graphs are the final argument.

An exploratory additive digit-count rank was also unhelpful. Among
same-width transitions from normalized images through width eleven,
opposite count-change vectors force every radial-symbol weight to be
equal. This was a search heuristic, not a premise of the proof. No
additive-potential impossibility theorem is asserted here.

The producer uses the frozen quotient/remainder Q columns and Tarjan
SCC decomposition. The independent validator enumerates all four inward
carry bits, uses a different SCC traversal, rebuilds all child profiles,
and uses reverse-topological elimination on each terminal non-self
relation. Direct integer-digit controls cover the small-width boundary
and complete functional graphs through width ten (26,411 normalized
radial states). The bounded controls
check implementation; the closed profile system and injective terminal
argument prove the all-width, all-period result.

All 1,351 non-overview bindings of
`results/recurrence_checkpoint_verification.json`, pinned by SHA-256
`03a54a053f2753ef27956b10c388971f9250686c4578aab99c2a013be6db6c36`,
remain unchanged. Only new package files are added.

```sh
python3 scripts/certify_quaternary_period_collapse.py
python3 scripts/validate_quaternary_period_collapse.py
python3 -m unittest tests.test_quaternary_period_collapse -v
```

This is a written proof with independently reconstructed finite carry
certificates, not a proof-assistant formalization.
