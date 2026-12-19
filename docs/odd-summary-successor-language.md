# An exact one-step relation for odd-base carry summaries

Fix `b=16t+3`, with integer `t>=1`, and put `m=(b-1)/2=8t+1`.
Retained widths include leading zero digits. The result concerns the
auxiliary map `Q`, whose first reverse-sum must fit its retained width;
it does not assert anything about ordinary reverse-and-add termination.

Every defined `Q` output has one of six carry summaries at odd width,
or seven at positive even width. The relation between the summary of
an arbitrary source word and its next defined `Q` output is also exact:
there are 20 edges across all positive even source widths and 24 across
all odd source widths. Several rows have forced outputs. These are
unbounded statements in both base and width, with uniform affine
witnesses for all permitted edges.

The relation is set-valued. Restricting it to the image alphabet gives
a necessary graph for actual trajectories, with 39 edges on 13 parity
labelled vertices. It is not a proof that every path, or even every edge
of that restricted graph, has a preceding `Q` history. The graph still
contains infinite abstract paths.

## 1. Definitions and prior spatial facts

For a retained word `C` of positive width `w`, put `B=b^w` and define
`R_w` by reversing exactly those `w` digits. For `alpha,beta` in `{0,1}`,

    C+R_w(C)+alpha = epsilon_alpha B + V_alpha,
    0 <= V_alpha < B,
    eta_alpha,beta = floor((V_alpha+R_w(V_alpha)+beta)/B).

Write the summary as the six-bit string

    Phi(C) = (epsilon_0,eta_00,eta_01,epsilon_1,eta_10,eta_11).

The map is defined precisely when `epsilon_0=0`; in that case

    Q(C,w) = (V_0+R_w(V_0)+1, w+1).

In particular, its retained width always increases, even when its new
leading digit is zero. We use the proved spatial wrapper theorem in
[the inner carry summary note](inner-carry-summary-monoid.md). Across
all positive even widths its possible summaries are

    E = {000000,000011,001011,011000,011011,011100,
         100100,100101,100111,111100,111111}.

Across all odd widths in these bases they are

    O = {000000,000001,000011,011000,011001,011011,011100,
         100100,100111,101100,101111,111100,111111}.

The empty inner word has summary `001101`. A wrapper with exterior
radial sum `A` acts on `(e0,p0;e1,p1)`, where the `p` entries are two-bit
rows, by one of nine actions. The only actions needed explicitly below
are

    A <= m-2:  constant 000000;
    A = m-1:   L- = 000000 if e0=0, otherwise (0,00;0,p0);
    A = m:     L+ = (0,p0;0,11) if e0=0, otherwise 011011;
    m+1 <= A <= b-2: constant 011011;
    A = b-1:   N = (e0,p0 if e0 else 11; e1,00 if e1 else p1);
    b <= A <= 3m-1: constant 100100.

The other three actions apply at larger radial sums. Their complete
formulas are used by the checker to audit all preimage assertions in
the proof. The width-one seed partition for `b=4q+3`, `q=4t`, is

| Digit | Summary |
| :--- | :--- |
| `0..q-1` | `000000` |
| `q` | `000001` |
| `q+1..2q` | `011011` |
| `2q+1` | `011100` |
| `2q+2..3q+1` | `100100` |
| `3q+2` | `101111` |
| `3q+3..4q+2` | `111111` |

## 2. The image language

Define

    J_odd  = {000000,000011,011000,011011,100100,111100},
    J_even = J_odd union {001011}.

**Theorem 1.** Every `Q` output belongs to `J_odd` at odd retained
width and to `J_even` at even retained width. Every listed summary is
attained by a `Q` output for each base `b=16t+3`, `t>=1`, when width is
allowed to vary within the stated parity.

The exclusion part holds for the larger class

    Y = U+R_n(U)+1, retained width w=n+1, n>=1,             (1)

without requiring that `U` itself be a first reverse-sum.

**Proof of the exclusions.** Since `b` is odd, reversal preserves
integer parity, so `Y` is odd. Its leading digit is zero or one;
consequently its exterior radial sum is at most `b`. If `w` is odd,
then `n` is even, and

    Y = 1 mod (b+1),                                      (2)

because `R_n(U)=-U mod (b+1)`.

Only the six wrapper actions displayed above can apply to `Y`.
At even width the inner width is even or zero. Applying them to `E`
and the empty summary gives exactly

    {000000,000011,001011,011000,011011,011100,100100,111100}.

At odd width the inner width is odd, so applying them to `O` gives

    {000000,000001,000011,011000,011001,011011,011100,
     100100,101100,111100}.

These two finite calculations are exhaustive by the spatial theorem.

First exclude `011100`. Its first carries differ, so it implies

    Y+R_w(Y)=b^w-1.                                       (3)

Equation (3) forces every radial digit sum to equal `b-1`: starting
with low incoming carry zero, a column emitting `b-1` can have no
outgoing carry, and induction gives the claim. If `w` is even, the
digit sum of `Y` is `(w/2)(b-1)`, which is even. This contradicts
the oddness of `Y`. If `w` is odd, (2) and reversal modulo `b+1`
instead give `2=-2 mod (b+1)`, impossible since `b+1>=20`.

At odd width the remaining extra strings `000001`, `011001`, and
`101100` have a neutral second row. In the first two use `alpha=1`
and `epsilon_alpha=0`; in the third use `alpha=0` and
`epsilon_alpha=1`. In all three cases

    V_alpha = 2Y+alpha+epsilon_alpha = 3 mod (b+1),
    V_alpha+R_w(V_alpha)=b^w-1.

The latter identity gives `6=-2 mod (b+1)`, again impossible since
`b+1>=20`. This leaves precisely `J_even` and `J_odd` as upper bounds.
Their attainment follows from the explicit witnesses in Section 5.
The small bases 3 and 7 are deliberately outside this theorem: the
divisibility contradictions cannot simply be reused there.

## 3. The exact one-step relation

Put

    K = {000000,011000,011011,100100,111100}.

**Theorem 2.** Fix any one base `b=16t+3`, `t>=1`. As the positive
source width ranges through a specified parity, the possible ordered
pairs `(Phi(C),Phi(Q(C)))` with `Q(C)` defined are exactly these rows.

| Source summary | Even source width: possible successors | Odd source width: possible successors |
| :--- | :--- | :--- |
| `000000` | `J_odd` | `J_even` |
| `000001` | unavailable | `{011011,111100}` |
| `000011` | `K` | `K` |
| `001011` | `{000000}` | unavailable |
| `011000` | `{100100}` | `{100100}` |
| `011001` | unavailable | `{100100}` |
| `011011` | `J_odd` | `J_even` |
| `011100` | `{100100}` | `{100100}` |

All other source summaries have first carry one and no defined next
`Q`. The even column has 20 edges and the odd column has 24.
The table is not a claim of attainment at every individual width.

For the `000000` and `011011` rows, Theorem 1 already proves the
upper bound. The remaining rows follow from the next four exact
arguments. Section 5 proves that every edge in the table is attained.

### 3.1. The power collapse

If `Phi(C)=001011`, then the first sum fits and its residue satisfies

    V_0+R_w(V_0)=B-1.

Consequently

    Q(C)=B,                                               (4)

exactly, at retained width `w+1`. This source table occurs only at
even width, hence `w>=2`. The output has exterior radial sum one,
so its summary is `000000` because `1<=m-2`.

### 3.2. Three forced terminal successors

For a source of width at least two, the complete nine-action formulas
show that each of `011000`, `011001`, and `011100` can arise only from
the neutral wrapper `A=b-1`, with the inner first carry `epsilon_0=0`.
The first sum's low and high outside digits are therefore both `b-1`.
In the second addition with incoming one, the low digit is `b-1` and
the final carry is one, regardless of the actual inner second carry.
Thus the output has exterior radial sum `b`, and its summary is the
constant `100100`. At width one, only `011100` is a possible source
among these three; its digit is `m`, and direct addition gives the
same conclusion. Moreover, for every `011100` source,

    C+R_w(C)=B-1,  Q(C)=2B-1.                             (5)

The successor `100100` has first carry one, so it admits no further
defined `Q` step.

### 3.3. The five successors of 000011

This summary is not a width-one seed. The full nine-action formulas
give exactly two possible exterior configurations:

* `A=m-1`, with inner first carry one and inner second row `11`;
* `A=m`, with inner first carry zero and inner second row `00`.

In the first case the first sum's exterior digits are `m-1,m`.
The second low column emits `b-1`, sends carry zero inward, and the
second high column emits `b-1` with final carry zero. Hence the next
word has outside digits `b-1,0`: its radial wrapper is neutral.
The image of `N` on all summaries is

    {011000,011001,011011,011100,100100,101100,111100}.

Intersecting this with either image alphabet leaves

    {011000,011011,100100,111100}.

In the second case the first outside digits are both `m`. The second
low column emits zero and sends carry one inward. The inner second
row is `00`, so the high column emits `b-1` with final carry zero.
The next word's outside digits are `0,0`, forcing summary `000000`.
Together the two cases give exactly the upper set `K`. In particular,
`000011` cannot succeed itself, and cannot have successor `001011`.

### 3.4. A width-dependent exact collapse for 000001

If `w>=3` and `Phi(C)=000001`, the nine-action formulas force
`A=m-1`, inner first carry one, and inner second row `01`.
For the actual first residue `V` of that inner word of width `w-2`,

    V+R_(w-2)(V)=b^(w-2)-1.

The outer first digits are `m-1,m`. The second low column emits `b-1`
and sends zero inward; the entire inner second result consists of
`b-1` digits with outgoing carry zero. The next high digit is `b-2`,
and the new leading digit is zero. In least-significant-first order,

    Q(C) = [(b-1) repeated (w-1) times, b-2, 0],
    value Q(C) = b^w-1-b^(w-1).                           (6)

At `w=1`, the unique seed is `C=(b-3)/4`, and (6) still holds.
Its width-two output has exterior sum `b-2` and summary `011011`.

For odd `w>=3`, the output's exterior wrapper is neutral. Its inner
word has width `w-1>=2` and digits

    [(b-1) repeated (w-2) times, b-2].

For incoming first carry zero, this inner word's first sum overflows,
with residue outside digits `b-3,b-2`. Their sum `2b-5>=b` forces
both second outgoing carries to one. For incoming first carry one,
the first sum also overflows, with residue outside digits `b-2,b-2`.
Thus both first branches overflow, and the second row for branch zero
is `11`. Applying the neutral wrapper yields `111100`, regardless of
the branch-one second row. This proves the sharper statement

    Phi(Q(C)) = 011011 if w=1, and 111100 if odd w>=3.     (7)

No arbitrary interior carry was inserted in any of these arguments.
Each carry belongs to the actual source word and the indicated branch.

## 4. Consequences for actual trajectories

After the first defined `Q` map the current summary must belong to
`J_even` or `J_odd`, according to its retained width. Both `100100`
and `111100` are terminal: there is no further defined map. A current
`011000` permits exactly one further map, whose output is terminal
`100100`. These statements concern remaining defined maps, not the
number of future tests before failure is detected.

An even-width `001011` permits a map and then has the exact power
output (4). A current `000011` cannot be followed by another
`000011`; at odd source width it also cannot be followed by `001011`.

Intersecting Theorem 2's source labels with the appropriate image
alphabet gives 19 edges from the seven even-width vertices and
20 edges from the six odd-width vertices. This 39-edge graph contains
every actual post-image trajectory. Its two parity copies of
`000000` can alternate forever, as can its copies of `011011`.
These abstract paths do not assert the existence of any infinite
actual trajectory. Likewise, the full table's source witnesses do
not establish predecessor-image provenance for each induced edge.

The resulting reduction is stronger than a generic nonclosure example:
it excludes summaries from every image, forbids specified temporal
adjacencies, and identifies exact collapses and forced terminal gates.
It does not furnish a universal short-kernel obstruction or replace
the actual center and its history.

## 5. Uniform attainment and reproducible certificate

The checker lists 44 explicit source words, one for each edge. Every
digit is affine in `t`; the pair `(a,c)` denotes `a*t+c`. The word
widths are at most six for even sources and at most five for odd
sources. The resulting output digits and all first and second carry
traces are recorded in the report.

This is an unbounded affine certificate, not interpolation from
sample bases. For each addition column the proposed carry is `k`
and the total is `L(t)`. The checker proves

    D(t)=L(t)-k(16t+3) >= 0,
    16t+2-D(t) >= 0,                                     (8)

for every real `t>=1`. Each expression is affine, so this is
equivalent to checking its nonnegative slope and nonnegative value
at `t=1`. The inequalities prove that `k` is the exact carry at every
integer parameter. Induction through all columns proves each source
summary, the absence of first overflow in its ordinary `Q`, its
literal output word, and that output's summary. Every source digit
is separately checked by the same criterion.

For example, with `b=16t+3`, the even-width source

    [8t,16t+2,16t+2,4t,8t+2,0]

has summary `000011` and output

    [16t+2,0,8t+1,8t,0,16t+2,0],

whose summary is `011011`. The odd-width source

    [12t+1,0,14t+2,0,0]

has summary `011011` and output

    [8t,2,8t-1,2,8t-1,1],

whose summary is `001011`. The full certificate covers all remaining
edges and proves that the union of output labels is exactly each
image alphabet. In particular, Theorem 1's upper bounds are attained
by actual `Q` outputs, not merely by the larger language (1).

Run from the repository root:

    python3 -B scripts/verify_odd_summary_successor_language.py

The independent controls enumerate all radial profiles through source
width six in base 19, width four in base 35, and width three in base
51. Choosing one split of each radial sum is complete for this check:
both the summary and the actual `Q` output depend on `C` only through
the radial sums and any center digit. The same profiles also test the
larger image language (1). Further integer checks evaluate every
affine witness at seven parameters, including `t=10^18`. These finite
controls are separate from the proof of the unbounded inequalities.

Files:

* [Exact certificate and checker](../scripts/verify_odd_summary_successor_language.py).
* [Recorded proof audit and independent controls](../results/odd_summary_successor_language.json).

No older report or checkpoint is regenerated by this checker.
