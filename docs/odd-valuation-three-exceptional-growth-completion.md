# Exact minimum width and stationary growth bounds in base 224691

## 1. The completed fixed-base theorem

Let b=224691 and let S be its primitive stationary radial word with
L=74154 pairs. Work with the retained-width auxiliary map Q, retaining
leading zeros and requiring that its first addition does not overflow.
An outside S-block consists of the first L opposite-digit sums equal
to S; outside S-depth counts consecutive copies of that block.

The following statements now hold together.

1. The exact minimum initial retained width that ever acquires S is
   B=148308=2L. A stationary source attains it at time zero.
2. Conditional on entry, every source first acquires S within five maps.
   An explicit width-148308 source first acquires it at exactly time
   five, so this temporal bound is sharp for actual Q trajectories.
3. Once S is lost it cannot return. Every defined iterate of outside
   S-depth at least d>=1 from initial width n satisfies

       n >= 148308 + 148303(d-1).                       (1)

4. There is no compatible positive stationary-block growth cycle at
   any retained width in this base.

Only the minimum width and the conditional temporal bound are asserted
sharp. Equality in (1) at every depth has not been established. These
statements concern S-growth, not arbitrary Q termination. No new
ordinary Lychrel construction follows from this continuation.

## 2. Dependencies and the unrestricted temporal conclusion

The frozen [five-row theorem](odd-valuation-three-five-row-research-continuation.md)
proves the full necessary exclusions

    Pre^2(P2)=empty, Pre^3(P3)=empty, Pre^5(P1)=empty.

Together with the complete single-critical interval classification,
they imply that every six-edge necessary chain ending in S has
penultimate word S. Indeed, a nonstationary penultimate word is one
of P1,P2,P3 and has five predecessors, contrary to the corresponding
exclusion after discarding any unnecessary early rows.

Actual Q maps from widths at least 2L give necessary edges. A first
entry later than time five would provide six final edges with a
nonstationary penultimate word, a contradiction. This deduction uses
the unrestricted relation, including both exterior roots and all
terminal carries; an avoiding-only bound would not suffice.

The same unrestricted statement excludes loss followed by recovery.
If a recovery segment has fewer than six edges, prepend stationary
necessary self-edges to its S source. Its penultimate word at first
recovery is still not S, contradicting the six-edge conclusion. These
prepended edges are used only in the necessary relation. Their centers
need not form a prepended actual finite trajectory.

## 3. Why the short boundary has exactly two remaining possibilities

Put M=2L-1=148307. The first actual image of a width-M source has
width 2L. Applying the temporal bound there leaves first-entry times
one through six for the original source. Reflecting its middle digit
into a synthetic pair supplies a necessary first edge. A first entry
at time six would then contradict the same six-edge theorem.

The frozen short-boundary lemmas exclude times one and two. At time
three, P2 has an impossible double predecessor. P1 and P3 have odd
first-carry parity at their terminal boundary, while the source of the
row into them has width 2L and an empty center. Equal incoming and
outgoing first carries are necessary for an empty center, so these
options also fail. Thus every hypothetical width-M entry first occurs
at time four or five, through P1.

Both horizons must be excluded. Pulling back only the time-five target
would miss a source that first enters at four and whose next map is
undefined or loses S. There is no assumed continuation from an earlier
entry to a later chosen horizon.

## 4. The two complete center contradictions

At horizon four, the complete containing three-row product has 320
terminal stacks. Of these, 96 close the middle row's empty center.
They force inner first carries (1,0) and the one-digit center 168506.
The first central addition is 337013=224691+112322, with actual carry
one where carry zero is required. The
[fourth-entry package](odd-valuation-three-exceptional-fourth-entry.md)
retains all 25 layers, 2688 stack records, and 928 last edges. Its
[separate review](odd-valuation-three-exceptional-fourth-entry-review.md)
reconstructs the complete product and verifies the contradiction.

At horizon five, the four-row frozen product has 448 terminal stacks.
The relevant center lengths, after reflecting the short source, are
zero, one, and two in the three inner actual rows. The filters give

    448 -> 64 -> 16 -> 0.

The last 16 candidates force the two-digit center [224252,168506]
and inner first carries (1,0). The opposite-digit sum is 392758.
Both first-addition positions propagate carry one; the required high
carry zero is impossible. The
[fifth-entry package](odd-valuation-three-exceptional-horizon-five-centers.md)
checks every terminal and all 1152 final edges. The contradiction
already holds before imposing outer reflection, hence on a containing
set of all possible actual chains.

These exclusions use local reset supersets in the safe direction.
No claim that every terminal stack is reachable from exterior roots
is required. Their union, together with Section 3, proves that the
complete ever-entry language E_M is empty.

## 5. Exact minimum width and actual sharpness of time five

Every source of width n<M must cross width M before it can contain
the 2L-digit block S, because each defined map increases retained
width by exactly one. If it ever entered, its width-M state would
belong to E_M, which is empty. Width M itself is excluded as well.
Thus n>=2L is necessary for any eventual S occurrence.

Conversely, take any legal opposite-digit split of S around an empty
center. It is already an S source of width 2L at time zero. This
establishes B=2L without requiring it to remain stationary forever.
For this base S begins with radial sum 224688, so the balanced split
has nonzero leading digit 112344 and canonical width 2L as well.

The [actual fifth-entry construction](odd-valuation-three-actual-fifth-entry.md)
is a stronger independent attainment statement: a different source
of that same width enters S for the first time at time five. It is
specified by S with 25 explicit radial changes and the balanced digit
split. All five Q domain conditions and all six full digit words have
been checked, using 1483100 digit-addition columns. Its S flags are
false,false,false,false,false,true.

The selected frozen four-row prefix witness originally had terminal
high second carries that failed finite-center closure. Changing only
those carries in rows one and three, and the corresponding pending
digits, preserves the raw last-column equations. The new center trace
closes and the full literal computation establishes existence. This
is why necessary-prefix sharpness did not suffice, and why the new
attainment statement is stronger than the frozen baseline.

## 6. The all-width induction

Let c=2L-5=148303>0. Suppose a trajectory from width n has an iterate
with S-depth at least d>=1. For d=1, Section 5 gives n>=B. For higher
depth, let j be the first S occurrence, allowing j=0 when the initial
word already has S. Section 2 gives 0<=j<=5. Strip this first block;
the residual initial width is

    n'=n+j-2L <= n-c < n.                             (2)

The exact [padding identity](auxiliary-stationary-rays.md) says
Q(S[C])=S[Q(C)] on the domain of the inner Q map. It also specifies
what happens when the inner first sum overflows: the exterior last
pair changes by one, so S is lost. Because recovery is impossible,
that overflow cannot occur before the selected later S-depth event.
Consequently the segment from first entry to that event strips to a
defined residual Q trajectory, with eventual depth at least d-1.

Strong induction on the initial width applies because n'<n. It gives
n'>=B+c(d-2). Combining this with (2) yields (1). If all requested
blocks are present at first entry, the residual event occurs at time
zero; the same reasoning includes that case. No source-domain
equivalence for padding is assumed.

For a fixed finite n, (1) bounds outside depth by

    0,                                      if n<B;
    1+floor((n-B)/c),                        if n>=B.

A compatible positive-block return Q^t(C)=S^r[C], r>=1, could be
lifted repeatedly by padding, yielding unbounded depth from the fixed
finite seed C. The finite bound contradicts this. This argument also
excludes compatible cycles with different positive block counts on
their edges. It says nothing about infinite Q trajectories whose
outside S-depth stays bounded or zero.

## 7. Verification boundary and continuation

The exact composition audit is reproducible with

```sh
python3 -B scripts/verify_odd_valuation_three_exceptional_growth_completion.py
```

It binds the frozen temporal theorem and the new center and witness
reports, checks the arithmetic parameters and scope flags, and records
the proof obligations in Sections 2-6. It does not replace those
arguments by finite depth sampling, rerun historical products, or
claim proof-assistant formalization. See the
[composition report](../results/odd_valuation_three_exceptional_growth_completion.json).

The general mixed-width graph remains useful in other settings where
short entries survive. Here both short horizons are empty, so every
vertex in that graph has no S-entry edge; evaluating its 224689 local
vertices is unnecessary. The outstanding odd-base questions include
finite-center closure in other valuation-three bases, later critical
sites, and auxiliary behavior outside growing stationary blocks.
