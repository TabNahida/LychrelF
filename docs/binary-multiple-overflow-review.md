# Independent review of the binary multiple-overflow argument

**English** · [简体中文](binary-multiple-overflow-review.zh-CN.md) · [Topic index](topics.md)

The review found **no conceptual defect** in the two stated theorem
languages, the two-pulse corollary, or the restriction on remaining
periodic schedules. The distinction between necessary conditions and
existence is maintained. In particular, diverging isolated-pulse gaps
are not asserted to occur, and mixed singleton/double clusters are not
asserted to be realizable.

The reviewed argument is
[Binary pulse languages with unbounded spacings and pulse counts](binary-multiple-extra-overflows.md).
The review also reads the invoked all-width lemmas and eventually-one
evolution in [One extra binary overflow](binary-single-extra-overflow.md),
the pulse implementation, generator, independent validator, tests, and
saved certificates. Exact reviewed versions are bound by SHA256 in
`results/binary_multiple_overflow_review.json`. Author-owned files were
read without modification. This review adds a separate reproducible
audit in `scripts/review_binary_multiple_overflows.py`.

## 1. Exact closure of every positive ordinary-pair gap

With $A=01$ and $D=11$, the intended macro relation is
$D^rA^+$, with chronological composition. Let $F=D^r(s)$. Starting
with $A(F)$, rather than $F$, correctly excludes the zero gap. The
monotone iteration

```math
C_0=A(F),\qquad C_{j+1}=C_j\cup A(C_j)
```

satisfies $`C_j=\bigcup_{i=1}^{j+1}A^i(F)`$ by induction. Each strict
iteration adds a state to a finite space. At stabilization the set is
closed under $A$, so it contains all positive powers; the inductive
description also shows it contains no other states. This proves equality
with $D^rA^+(s)$, including gaps that traverse an ordinary-pair cycle
arbitrarily many times.

`pulse_layer` implements this exact least closure with a work queue. The
validator reconstructs it with repeated set enlargement and a separately
written positional-arithmetic step. Neither procedure has a gap cutoff.
The checks of `after_D`, the whole positive closure, and the resulting
candidate-to-candidate edges prevent silently losing a long gap. The
width-seven return first occurring at gap four is a useful regression
control, but the all-gap justification is the closure proof itself.

The code also handles $r=0$ as a positive control: its relation is
$A^+$, not the reflexive closure of $A$. This matters when determining
which states actually lie on a directed cycle.

## 2. Why lifting only recurrent endpoints is complete

Write $B=2^m$ and extend a width-$`m`$ state by

```math
\widetilde X=X+aB,\qquad \widetilde Y=2Y+z.
```

The fixed-width reversal identities are

```math
R_{m+1}(\widetilde X)=2R_m(X)+a,
\qquad R_{m+1}(\widetilde Y)=R_m(Y)+zB.
```

Consequently the lifted high sum is

```math
\widetilde V=2\bigl(Y+R_m(X)\bigr)+(a+z+h).
```

With $\widehat h=\lfloor(a+z+h)/2\rfloor$, its projection is the
width-$`m`$ high sum $V=Y+R_m(X)+\widehat h$. The two overflow bits
coincide, because $\widetilde V\ge2B$ exactly when $V\ge B$.
The low output projects by reduction modulo $B$, and the high output
projects by division by two:

```math
\left\lfloor\frac{\lfloor\widetilde V/2^\delta\rfloor}{2}\right\rfloor
  =\left\lfloor\frac{V}{2^\delta}\right\rfloor.
```

Thus every lifted individual step projects to a valid lower-width step
with the same overflow label. A $D^rA^k$ macro edge projects with the same
$r$ and the same finite positive $k$, regardless of the intermediate
states. Every macro cycle projects to a closed walk; every vertex of a
closed walk lies on a directed cycle.

It is therefore safe to extend only lower-width cyclic **endpoints**.
It would be unsafe to require all intermediate ordinary-pair states to
be pulse candidates. The implementation makes the correct distinction:
it computes $D^r$ and all of $A^+$ in the full state space and filters
only completed macro targets. Its candidate membership test occurs after
reachability has finished. All outgoing alternatives remain available
during a gap.

The infinite-path version needs an additional quantifier observation.
An infinite path in a finite directed graph eventually remains in a
cyclic strongly connected component: its visits between distinct
components follow a finite acyclic condensation graph. Hence, for each
fixed lower width, all sufficiently late actual pulse endpoints lie in
the retained set. The corresponding higher-width endpoints then belong
to the lifted candidates, and their tail is an infinite path in the
computed higher-width graph. Repeating this argument is legitimate even
though the time threshold changes with width. No uniform threshold over
all widths is needed or asserted.

An actual positive reverse-and-add trajectory has unbounded numeral
length, since each step adds a positive reversed numeral. Its fixed-width
exterior blocks are therefore eventually disjoint, and their middle
carry is among the two free carries admitted by the local relation.
This supplies the link from actual trajectories to the local graphs.

### Direct full-space check of the lifting claim

The review constructs the whole even-low space separately at each width
three through seven. It uses no previous-width candidates or recurrence
pruning. It builds the two pair relations directly, computes positive
$A$ reachability with integer-bitset transitive closure, then computes
the cyclic vertices of each complete macro graph. All fifteen resulting
cyclic sets agree exactly with the lifted certificate, not merely in
cardinality.

| Width | Full states | Full $DA^+$ edges | Cyclic vertices | Full $D^2A^+$ edges | Cyclic vertices |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 16 | 54 | 4 | 31 | 4 |
| 4 | 64 | 223 | 6 | 125 | 4 |
| 5 | 256 | 1231 | 5 | 635 | 2 |
| 6 | 1024 | 7243 | 3 | 4083 | 1 |
| 7 | 4096 | 41667 | 1 | 26017 | 0 |

The full width-seven double-cluster graph has many transient edges even
though the lifted candidate graph has none. Its absence of cyclic
vertices, independently verified above, is exactly the property needed
for the theorem. This distinguishes an empty recurrent graph from an
incorrect claim that every possible finite double-cluster segment is
impossible.

The alternating control has $2,3,3,3,3$ cyclic vertices, as recorded by
the author. The review also checks the projection identity on 87,296
individual lifted transitions, including both low parities and both
incoming carries. These finite checks support the implementation; the
displayed algebra proves the projection at arbitrary width.

## 3. The isolated-pulse induction is independent of gap length

The complete width-seven $DA^+$ graph has one cyclic vertex,
$S_7=(122,95)$. Hence every sufficiently late isolated pulse of an
infinite actual path has that width-seven prefix.

Assume the corresponding conclusion at width $m-1$. At a sufficiently
late pulse, its width-$`m`$ prefix is one of the four extensions
$T_{a,z}$ in the single-extra proof. Because the gap preceding the pulse
is positive, its final pair is $A$. The individual step immediately
before this pair is the second step of either $D$ or another $A$; in
either case it starts from odd low digit and is a compulsory overflow.

Lemma 1 of the single-extra proof therefore gives the required bound
on the input of this last $A$. Lemma 2 says that every predecessor of
a bad extension has sum exactly one below that bound. Only

```math
S_m=(2^m-6,\ 3\cdot2^{m-2}-1)
```

remains. The induction starts at width seven, so every invocation of
the inverse lemma is within its stated domain $m\ge4$.
The reasoning uses only the final $A$ and its immediately preceding
step; it does not assume a common gap, a maximum gap, or a periodic
sequence of pulse vertices. This is the essential extension beyond the
fixed single-extra schedule.

## 4. The diagonal argument has the necessary fixed-length quantifier

Fix one finite $k\ge1$ and suppose that gap occurs infinitely often.
For each width $m$, the induction gives a time after which both
endpoints of such a late segment have prefix $S_m$. Among infinitely
many occurrences, arbitrarily late ones satisfy any finite collection
of these endpoint conditions. Numeral lengths also eventually exceed
any specified exterior width.

Every selected segment has exactly $2k+2$ individual steps. At a fixed
width, only finitely many exterior digits and carries at those finitely
many temporal phases are possible. Repeated subsequence selection gives
compatible choices at widths $1,2,\ldots$. Taking the diagonal
subsequence produces infinite exterior words at every phase and carries
satisfying every finite column equation. Both endpoint pairs are
the coherent limit of $S_m$, namely $(-6,-3)$ in endpoint-inward 2-adic
coordinates. The proof does not require any single finite numeral to
have all those prefixes.

Uniqueness of the limiting evolution is justified, rather than assumed.
The two input words are eventually one. Their sufficiently deep column
sums are two, and the high carry equation forces carry one regardless
of the still deeper carry. This determines every shallower high carry.
The resulting high word and the 2-adic low sum are again eventually one,
so the argument continues for the fixed finite number of phases.
The chosen eventually-one representation also removes the alternative
terminating expansion of a dyadic real.

The single-extra formulas give

```math
(-6,-3)\xrightarrow{D}(-24,-3),
```
```math
(-3\cdot2^s,-3)\xrightarrow{A}(-3\cdot2^{s+1},-3),\quad s\ge3.
```

Their overflow labels do not sit at a critical real sum of one: the
initial sums are $9/8$ and $3/2$, while each later ordinary pair has
first sum $`3/4+3/2^{s+2}<1`$ and second sum $3/2$.
After $DA^k$, the low endpoint is $-3\cdot2^{k+3}$, which is zero
modulo four, whereas the next pulse endpoint requires $-6$, which is
two modulo four. This contradicts the selected fixed-gap subsequence.
The review independently checks the finite-prefix versions of these
segments for every $0\le k\le64$; the symbolic formulas, not that
range, give the all-$`k`$ implication.

Each fixed positive gap therefore occurs finitely often. A finite union
of the occurrence sets for gaps $1,\ldots,K$ is finite, proving
$k_i\to\infty$. The proof correctly fixes $k$ before taking the
diagonal limit. It makes no unsupported compactness claim for segments
whose temporal length also tends to infinity.

For growth, a prefix of $P$ complete pairs has length increase
$P+d(P)$, where $d(P)$ counts optional overflows. Diverging gaps imply
$d(P)/P\to0$; finitely many optional overflows give the same result.
An unmatched individual step changes length by at most one. Thus the
stated digit-growth limit is $1/2$ per addition under the theorem's
eventual isolated-pulse assumption. It is not an unrestricted binary
growth theorem.

## 5. Double clusters and the combined two-pulse statement

If a tail is exactly
$`D^2A^{k_0}D^2A^{k_1}\cdots`$ with every $k_i\ge1$, its cluster starts
would give an infinite path in the width-seven $D^2A^+$ graph. That
graph has no cyclic vertices, so no such path exists. Unbounded or
nonperiodic gaps do not alter this contradiction. The theorem concerns
tails whose maximal $D$ runs are all double runs. It does not exclude a
mixed tail merely because infinitely many of its runs have length two.
The precise displayed hypothesis in the reviewed document makes this
scope explicit.

For the repeating word $DA^kDA^l$, the three cases are exhaustive:

* If $`k,l>0`$, every pulse is isolated and the gap sequence is periodic
  and bounded, contradicting the isolated-pulse theorem.
* If exactly one gap is zero, a cyclic rotation groups the adjacent
  pulses, including those across the displayed period boundary, into
  $D^2A^j$ with $`j>0`$. The double-cluster theorem applies.
* If both gaps are zero, the word is all $D$, contradicted by the exact
  width-three relation $D^3=\varnothing$.

These arguments constrain infinite local paths, not paths of an imposed
exact digit period. Arbitrary digit periods sharing the overflow word
are therefore included. The returning-family conclusion uses the stated
stabilization assumption to take a coherent exterior limit along the
family parameter; it does not infer finite-word stabilization merely
from a repeating overflow schedule.

## 6. What the mixed-periodic conclusion does and does not say

For a nonalternating eventually periodic pair schedule, a $D$ run cannot
have length at least three. If all runs have length one, the periodic
gaps contradict the isolated-pulse theorem. If all have length two, the
double-cluster theorem applies. An all-$`D`$ tail is separately excluded.
Therefore any remaining periodic candidate must contain both singleton
and double runs, requiring at least three optional overflows per
repeating pair word.

This is a necessary condition only. It neither constructs an actual
mixed trajectory nor claims every mixed word survives at all widths.
The union $DA^+\cup D^2A^+$ cannot be analyzed by independently pruning
the two languages and intersecting their surviving states: a union may
create a cycle using edges from both relations even when neither
subrelation has that cycle.

The width-seven witness demonstrates exactly this issue. Its sixteen
individual steps are independently checked by the author validator. The
review additionally checks that its canonical cyclic word is
`0101010111011111`, locates the matching earlier fixed-schedule
certificate, and independently replays that record through its empty
width-27 recurrent graph. Thus the witness is a valid local obstruction
to the proposed union shortcut, and is not an example of an infinite
reverse-and-add trajectory. The proof's description of the remaining
mixed class is appropriately limited.

## 7. Audit record and reproducibility

The review reruns the existing independent payload checker without
rewriting its output. Its separate direct full-space algorithm checks
all three macro languages at five widths, using strict positive
transitive closure without reflexive initialization. It also checks
87,296 projected individual steps, 65 forced finite segments, and the
earlier fixed-schedule certificate for the mixed witness.

Run:

```sh
python3 scripts/review_binary_multiple_overflows.py
```

This writes only `results/binary_multiple_overflow_review.json`. The
record contains the exact cyclic sets, full-space edge counts, checked
source hashes, the existing validator's returned audit, the mixed-word
cross-check, and the conceptual conclusions. Finite checks are explicitly
separated from the all-width projection algebra, last-pair induction,
and fixed-phase diagonal argument above.
