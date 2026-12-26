# Independent mathematical review of the period-twenty block induction

**English** · [简体中文](exterior-block-period-twenty-review.zh-CN.md) · [Topic index](topics.md)

This review checks the proof in
[the period-twenty block note](exterior-block-period-twenty.md), its
implementation, and its independent validator. No mathematical gap was
found in the projection, temporal pruning, affine induction, or
arbitrary-boundary contradiction. The conclusion remains specific to
base-six one-constant-run boundary cycles of period twenty. It is not a
termination theorem for arbitrary base-six trajectories.

The review was performed separately from the construction of that
certificate. The full independent validator was rerun successfully.
Additional literal-column, explicit-walk, and digit-list checks are
recorded below. Their role is to check the implementation against
different formulations; the infinite conclusion uses the algebraic
arguments, not extrapolation from these additional finite checks.

## 1. Projection preserves both overflow and the correct carry

Let the old width be $m$, put $B=b^m$, and write a wider state as

```math
\widehat X=X+uB,\qquad \widehat Y=bY+v.
```

The fixed-width reversal identities give

```math
R_{m+1}(\widehat Y)=R_m(Y)+vB,
\qquad R_{m+1}(\widehat X)=bR_m(X)+u.
```

Consequently the low sum is

```math
\widehat X+R_{m+1}(\widehat Y)
 =X+R_m(Y)+(u+v)B.
```

Reducing the wider low output modulo $B$ therefore gives exactly the
old low output. For the high sum, write $u+v+h=b\kappa+r$ with
$`0\le r<b`$. Then

```math
\widehat S=b(Y+R_m(X)+\kappa)+r,
\qquad \kappa=\left\lfloor\frac{u+v+h}{b}\right\rfloor.
```

Thus $\widehat S\ge bB$ if and only if
$Y+R_m(X)+\kappa\ge B$: the overflow bits agree. If there is no
overflow, projecting the high output means dividing $\widehat S$ by
$b$ and taking the floor, which gives the old sum. If there is an
overflow, the wider high output is already
$\lfloor\widehat S/b\rfloor$; projecting once more gives the old
overflowing output. This proves the claimed transition projection in
both branches. In particular, using the new carry $h$ as the old carry
would be incorrect; the required carry is $\kappa$.

The block graph deliberately allows both middle carries. This may
admit states that are not realizable by an entire integer, but cannot
exclude an actual trajectory. That direction is sufficient for the
negative theorem.

## 2. Exact-period edge pruning is lossless and idempotent

An edge $s\to t$ belongs to a closed walk of length $p$ precisely when
there is a path of length $p-1$ from $t$ to $s$. Each edge on the
resulting closed walk also has such a return path, obtained by rotating
the same walk. Therefore all edges of a witnessing walk survive
simultaneously. Removing the other edges cannot destroy any witness
for a retained edge, so repeating the pruning has no further effect.

This argument concerns closed walks, not simple cycles or primitive
periods. A shorter cycle repeated to length $p$ remains valid. Parallel
carry labels with the same endpoints have identical admissibility for
this particular pruning and must all remain available afterward.

At the next radial width, every edge of an actual closed walk projects
to an edge of a smaller closed walk of the same length. Consequently,
restricting candidate vertices and edges to the previously retained
graph is necessary and loses no actual twenty-step walk. Strongly
connected-component pruning in the generator and degree trimming in
the validator are harmless preliminary deletions; the exact-length
return test is the decisive condition.

## 3. Affine comparison has no exceptional-width loophole

The symbolic transition checks prove quotient stability throughout
$Q\ge36$, not only at the sample point $Q=36$. Each lower residual
has nonnegative slope and is nonnegative at 36. Each upper gap likewise
has nonnegative slope and is strictly positive there. These are the
two inequalities required to keep the chosen quotient constant.

For high overflow, the slope is divisible by six. Hence dividing the
affine value and flooring is valid even when its constant is negative:

```math
\lfloor(AQ+C)/6\rfloor=(A/6)Q+\lfloor C/6\rfloor.
```

The essential target-membership argument is two-sided. Every matching
coefficient pair gives an actual target at every allowed $Q$. For
necessity, all candidate and output slopes lie in $6^6\mathbb Z$.
The low candidate constants lie in $`[-6^6,6^6)`$ and the high candidate
constants in $`[-6^7,6^7)`$. The verified output bounds are respectively
$`[-2\cdot6^6,2\cdot6^6)`$ and
$`[-2\cdot6^7,2\cdot6^7)`$. Thus every output/candidate constant
difference has absolute value strictly less than $3\cdot6^7$.

If a slope differs in either coordinate, its contribution has absolute
value at least $`36\cdot6^6>3\cdot6^7`$ for every $Q\ge36$ and cannot
be cancelled. If both slopes agree, equality requires equality of
both constants. The symbolic dictionary therefore recognizes exactly
all numeric targets for every integer parameter $n\ge2$. It does not
silently discard targets appearing at a single later width.

## 4. The insertion class and edge labels survive the induction

Each width-twelve state selects its insertion digits from its two
outer six-digit blocks. Both appending a new innermost digit and
inserting immediately after the outer six digits preserve these
blocks. A retained candidate and its inverse-mapped width-twelve
insertion ancestor therefore select the same class. The code now
asserts this equality explicitly, in addition to the coefficient
identity $A'=6A$, $C'=C$.

There are two maps to distinguish. The ordinary projection of a
candidate gives its parent at the previous radial width; the inverse
insertion map gives the width-twelve template representing the new
retained state. These templates need not be the same state, but their
outer blocks, and hence their insertion classes, agree. This is why
the retained coefficient identity uses one consistent insertion digit.

The finite graph comparisons include the overflow and high-carry
labels. Thus the induction identifies complete labelled graphs, not
only vertex sets or their sizes. Combined with exact target matching
and exact-period pruning, the width-fourteen base case proves the
description at every subsequent width.

## 5. The contradiction covers arbitrary fixed finite boundaries

For any fixed block width, take a sufficiently long member of the
putative family so the two blocks are disjoint at every phase. The
twenty-step family return makes its block states a closed walk. The
growth-ten condition puts its one-digit projection in the tight
endpoint graph used to start the induction.

Now fix one recurring phase with boundary words $U,V$. Choose
$`j\ge\max(6,|U|,|V|)`$, increase it if needed to be inside both bulk
regions, and choose $m\ge\max(14,j+7)$. Take the run parameter large
enough for both depth-$`j`$ digits to lie in the common constant run and
for the block conditions above to hold. The two digits are equal.
The proved width-$`m`$ graph instead forces complementary unequal
digits at every depth from 6 through $m-7$, including $j$.

All choices are finite after the boundaries are given. There is no
uniform boundary-width cutoff, and no assumption that the twenty-step
walk has primitive period twenty. A finite preperiod is removed by
starting at the first recurring phase. None of this rules out families
with two complementary growing runs or other bulk languages.

## 6. Reproducible supplementary checks

The review script
[`review_exterior_block_twenty.py`](../scripts/review_exterior_block_twenty.py)
passed:

- 319,408 projection checks using literal digit-column addition in
  bases two through seven, with both carries and old widths one and two;
- 3,180 comparisons of the pruning implementation with explicit
  enumeration of closed walks, over every directed graph on one, two,
  or three vertices and every period from one through six, including
  parallel labels;
- 2,712 literal digit-list insertion checks and 4,296 labelled-edge
  insertion checks for widths thirteen and fourteen;
- 1,356 explicit checks that a retained candidate's projected parent
  and inverse insertion ancestor select the same insertion class.

The existing full validator was also rerun: all fourteen finite graphs,
48,816 affine candidates, 77,328 candidate edges, and 195,264 uniform
carry checks passed. Its source checksum is required to match the
certificate when running the supplementary review.

```bash
python3 scripts/validate_exterior_block_twenty.py
python3 scripts/review_exterior_block_twenty.py
```

The additional result is stored in
[`exterior_block_twenty_review.json`](../results/exterior_block_twenty_review.json).
