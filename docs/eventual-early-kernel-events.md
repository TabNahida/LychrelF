# Eventual periodicity and an exact eight-map kernel classification

For each fixed early horizon, the K3 event filters can be upgraded from
necessary residue sets to exact event classifications on finitely many
unbounded parameter half-lines. The key point is to put the modulus in
a fixed power-of-two residue class. Every candidate label then becomes
affine in one integer parameter, and every carry eventually becomes
constant. Explicit linear inequalities certify where that happens.

This is a uniform early-time result for the retained-width auxiliary
map Q. Stationary-root existence is not assumed, and the graph return
horizon is not checked. No infinite ordinary Lychrel orbit follows.

## 1. General eventual-periodicity theorem

Fix H>=3. Let m>=3 be odd, b=2m+1, and consider every odd legal label
1<=T<=2m-1 of the retained-width-three kernel

    K3(T)=2T(b+1)+1.

The two events are first undefined Q map and first acquisition of
the numerical outside pair sum b-3, both through H maps. The
[sparse-label theorem](odd-kernel-early-labels-review.md) and the union
calculation in the [preceding continuation](odd-kernel-temporal-constraints-continuation.md)
show that every event label belongs to

    T=-1/2-2^(-H)e modulo m,
    2^(H-2)<=e<=2^H.                                      (1)

Put D=2^H and P=2D. Fix an odd residue r with 1<=r<P and write

    m=Pq+r.

For each e in (1), choose the unique integer 1<=k<=P satisfying

    kr=3D/2+e modulo P.

Then the unique legal odd representative, for every sufficiently large
q, is

    T_e(q)=2kq+(kr-D/2-e)/D.                              (2)

The constant is an odd integer, since kr-D/2-e=D modulo 2D.
Equation (2) gives DT_e+D/2+e=km, hence (1). Once m exceeds the
interval length, its 3*2^(H-2)+1 labels are distinct. Positivity and
the upper bound 2m-1 are also affine inequalities and can be certified.

**Theorem.** For each fixed H and odd r modulo P, there is an explicitly
computable Q_r such that, on every integer q>=Q_r, each T_e(q) has
one fixed first-failure time and one fixed first-head time through H,
with absence of the event allowed. All other labels have neither event.
Consequently the two event counts are eventually periodic functions of
m, with a period dividing 2^(H+1), restricted to odd moduli.

The same method can classify any finite list of digit or radial-pair
equalities with affine targets along those candidate trajectories.
Such additional equalities are complete for all labels only when their
event implies one of the two events covered by (1).

## 2. Exact affine carry certificate

The base is B(q)=2Pq+2r+1. Normalize the raw polynomial digit expression

    [2T+1, 2T, 0]

to obtain K3's three actual low-first digits. Its value is exactly
2T(B+1)+1, including the carry into the third retained position.

Inductively every digit is affine, A(q)=aq+c. To divide an affine
column total F(q) by B(q), choose the limiting integer quotient h.
It is floor(slope(F)/slope(B)), except that an exact limiting integer
with negative constant remainder requires subtracting one. The proposed
remainder D(q)=F(q)-hB(q) is certified by

    D(q)>=0, B(q)-1-D(q)>=0.                              (3)

Both left sides have nonnegative slope. A zero-slope expression must
have nonnegative constant; a positive-slope expression aq+c is
nonnegative exactly when q>=ceil(-c/a). Taking the maximum of these
integer bounds certifies every digit and every carry on an unbounded
half-line. The quotient of a true addition column is zero or one.

Each Q step uses this construction twice, first with incoming carry
zero and then with incoming carry one, preserving the appended leading
digit even when it is zero. An overflowing first addition supplies the
first undefined map, so no later state is evaluated for that label.

A head test compares the affine outside sum with B-3. An identically
zero difference is a permanent equality. A nonzero constant is never
zero. A nonconstant affine difference has at most one root; raising the
half-line threshold strictly above that root excludes any isolated
exception. This step is essential: stable carries alone do not guarantee
stable event membership. The second-pair comparison with B+4 is handled
in the same way whenever the head matches.

There are finitely many candidates and finitely many columns through H,
so the maximum threshold is finite. This proves the theorem. The method
does not guess a threshold from a large numerical sample and does not
extrapolate numerical trajectories.

## 3. Complete eight-map result for m=1 modulo eight

The [certificate producer](../scripts/certify_eventual_early_kernel_events.py)
sets H=8, D=256, and P=512. It certifies all 64 permitted residues r
and all 193 candidates per residue. The largest required q is 81.
Therefore the following table applies to every

    m>=41473, m=1 modulo 8, b=2m+1.

Counts are numbers of distinct labels whose **first** event occurs at
the indicated time. A zero means that no label has that first event.

| m mod 64 | First failure at map 2 | First failure at map 7 | First head at time 2 | At time 4 | At time 6 | At time 8 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 3 | 1 | 2 | 1 | 6 |
| 9 | 1 | 2 | 1 | 2 | 0 | 0 |
| 17 | 1 | 4 | 1 | 2 | 0 | 1 |
| 25 | 1 | 2 | 1 | 2 | 0 | 0 |
| 33 | 1 | 3 | 1 | 2 | 1 | 0 |
| 41 | 1 | 2 | 1 | 2 | 0 | 0 |
| 49 | 1 | 2 | 1 | 2 | 2 | 1 |
| 57 | 1 | 2 | 1 | 2 | 0 | 0 |

There are no first failures or first head acquisitions at other times
through eight. A head acquired earlier may persist through an odd time;
the table concerns first acquisition, not every head occurrence.
All labels that acquire the first reference pair still fail to acquire
both first reference pairs (b-3,b+4) at any time through eight.
For stationary-positive bases in this class these are the first two
stationary root pairs; otherwise this is simply a pair of numeric targets.

The map-two failure is the known endpoint T=2m-1. The map-seven
failures are new unbounded families after the previously classified
six-map regime. For example, on m=1 modulo 512 above the same threshold,
three additional labels first fail at map seven:

    T=(m-33)/32, (7m-39)/32, (15m-79)/64.

These are legal odd labels on that residue class. The complete report
stores every affine event label for every residue, including the
head-acquisition families. Event counts simplify to period 64 even
though the proof and individual label parametrization use period 512.
This smaller count period is certified by comparing all eight lifts of
each residue modulo 64; it is not inferred from the displayed examples.

## 4. Verification and scope

The [saved report](../results/eventual_early_kernel_events.json) records:

- 12,352 complete affine candidate trajectories;
- 2,696,128 exact linear nonnegativity checks and 89,632 nonconstant
  event comparisons, with isolated roots excluded;
- 37,056 independent whole-integer trajectory controls: all candidates
  at each class's certified boundary, one integer above it, and one much
  larger integer parameter;
- exact equality of the generated candidate labels with the preceding
  sparse API at each control parameter.

Each candidate record includes its threshold, affine label, first-event
times, and a hash of its full digit and carry trace. The producer can
recreate those traces and all inequalities. Its affine proof checks
establish the unbounded statement; the integer controls help detect
implementation mistakes and are not substituted for that proof.

The bounded region below each certified tail is not classified by this
new report. The uniform threshold is sufficient, not claimed optimal.
H=8 remains fixed in the displayed theorem: this is not a statement
through a stationary-root length or a graph return horizon. The general
eventual-periodicity proof gives a method for each finite H, with no
uniform constant threshold in H. Short-kernel jumps at much later times
and universal return exclusion remain unresolved by this result.
