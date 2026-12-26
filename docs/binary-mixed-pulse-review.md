# Independent conceptual review of alternating binary pulse clusters

**English** · [简体中文](binary-mixed-pulse-review.zh-CN.md) · [Topic index](topics.md)

No conceptual defect was found in the mixed-language theorem, its
arbitrary positive gaps, the phase-preserving recurrent lift, or the
periodic three-optional-overflow corollary. This review preserves every
existing source and certificate. It neither reruns the producer nor
replaces the standalone full certificate validator.

## 1. Free middle carries give the correct exclusion direction

For a fixed exterior width w, every sufficiently long actual binary
word supplies a legal local state and one of the two allowed middle
carry bits. Enumerating both bits therefore enlarges the set of actual
steps. A local cycle could be spurious, but proving that no local cycle
exists rules out an actual infinite trajectory with the specified
macro language.

At a pair boundary the low digit is even. A binary reverse-and-add step
toggles that parity because the high digit is one. The next, odd-low
word must overflow: it and its reverse both have leading digit one.
Thus the pair relations A=01 and D=11 cover exactly the two possible
overflow patterns at these boundaries, with their interior carries
allowed independently. All intermediate high blocks remain canonical.

## 2. Positive closure covers independently varying, unbounded gaps

Starting from all results of the required D cluster, the first A step
must be taken before reachability begins. This ensures a positive gap,
rather than accidentally admitting zero. The work queue records every
new A-reachable state and expands it once. Since the local state space
is finite, emptying the queue proves closure under A and exhausts all
positive finite path lengths. Encountering an A cycle does not require
or justify stopping at a fixed gap bound; it is handled by visited-state
reachability.

The producer and checker restrict only macro endpoints to the lifted
candidate set. Their intermediate D and A states range over the full
legal local state space. Restricting those intermediate states would
have been an unsound pruning, but it is not done here.

Each macro edge means that some positive gap realizes that transition.
An actual trajectory's independently chosen gaps are included edge by
edge. Neither the gap lengths nor the macro cycle length need be
periodic. The phase bit enforces the alternating singleton/double
cluster order and does not identify or constrain the numeral's period.

## 3. The projection identity preserves phase and overflow

Write a higher-width state as

```math
\widetilde X=X+aB,\qquad\widetilde Y=2Y+z,
\qquad B=2^w,\quad a,z\in\{0,1\}.
```

Its low-column sum is

```math
\widetilde U=X+R_w(Y)+(a+z)B,
```

so projection to the lowest w bits gives precisely the lower-width low
update. Its high sum is

```math
\widetilde V=2(Y+R_w(X))+(a+z+h).
```

Let `h_hat = floor((a+z+h)/2)`, which is a bit. Then

```math
\lfloor\widetilde V/2\rfloor=Y+R_w(X)+\widehat h.
```

It follows that `V_tilde >= 2B` exactly when the projected high sum is
at least B. Thus the overflow bit is unchanged. After either possible
high normalization, projecting the updated high block gives

```math
\left\lfloor\frac{\widetilde V}{2^{\delta+1}}\right\rfloor
=\left\lfloor\frac{Y+R_w(X)+\widehat h}{2^\delta}\right\rfloor.
```

The identity applies at every individual step, including odd-low
intermediate states. It consequently preserves the entire cluster,
its gap length, and the phase change of a macro edge.

Every higher-width directed cycle projects to a closed walk. Each
vertex of that walk lies on a directed cycle, so all projected vertices
survive lower-width recurrent pruning. All four higher-width digit
extensions are then generated. Complete intermediate reachability
recovers the higher cycle edges. Induction proves that recurrent
lifting loses no cycle of the full phase-labelled graph.

This argument establishes more than absence of cycles in the stored
candidate subgraph: an omitted full-graph cycle would have survived
all lower projections and hence would occur in that subgraph. Therefore
the empty width-27 recurrent set proves full local acyclicity.

## 4. From finite acyclicity to the infinite-language exclusion

Positive reverse-and-add values strictly increase, so any infinite
trajectory eventually has at least 54 binary digits. Width-27 exterior
blocks are then disjoint throughout its tail. If the tail has the
specified infinitely many alternating singleton and double clusters,
its macro boundaries form an infinite path in the finite full graph.
Every infinite path in a finite directed graph repeats a vertex and
therefore supplies a directed cycle. The proved acyclicity contradicts
that path, without requiring the actual numeral digits to repeat.

There are `2 * 2^26 * 2^26 = 2^53` full phase-labelled width-27
vertices. An acyclic path has at most `2^53 - 1` edges. This justifies
the stated coarse bound on macro transitions for a finite alternating
cluster segment beginning after the 54-digit threshold. The bound is
not a bound on the lengths of the A gaps.

The intermediate width-six argument is also valid. An infinite path
in a finite graph eventually remains within one strongly connected
component. Its eventual vertices are cyclic and hence lie among the
retained candidates. The independent check excludes every same-component
singleton macro with at least two A pairs; all gaps are already positive.
Thus the eventual singleton gaps must be exactly one. The final theorem
retains full positive closures and does not rely on this specialization.

## 5. SCC certification and incomplete runs

The checker verifies that the proposed components partition all
candidates, that each component is strongly connected by forward and
reverse reachability, and that every edge between distinct components
strictly increases a rank. These conditions certify the exact SCC
partition: an omitted merger would require a directed cycle among
components, contradicting the rank condition. Internal-edge endpoints
are exactly the cyclic vertices, including singleton self-loops and
excluding isolated singleton components.

Pair-table arithmetic is independently recomputed, all queried entries
must be present, the full source closures determine every macro edge,
and unused table entries are rejected. The checker is not merely
validating a chosen path or a subset of outgoing branches.

The first capped width-nineteen run remains labelled incomplete. Its
partial layer is discarded, and its completed prefix is compared with
the later complete certificate. A cap is never interpreted as emptiness.
The mathematical exclusion uses the completed empty width-27 layer,
not growth or decline of recurrent counts or the width-seven local
cycle. The later full union language remains outside the theorem.

## 6. The three-pulse corollary has no omitted zero-gap case

For the periodic pair word `D A^k D A^l D A^m`, consider its three
cyclic gaps, not merely the displayed linear word.

- With all three gaps positive, its optional overflows are isolated.
  Periodicity contradicts the earlier theorem requiring isolated gaps
  to tend to infinity.
- With exactly one zero gap, two D pairs form one double cluster and
  the third is a singleton. The other two gaps are positive. A cyclic
  rotation therefore gives precisely the mixed theorem's alternating
  singleton/double order.
- With two zero gaps, the cyclic word contains three successive D pairs.
  With all gaps zero, it is entirely D. Both violate the width-three
  identity `D^3` empty.

The previous pure-double theorem and the `D^3` identity imply that any
remaining periodic candidate uses both singleton and double maximal
runs. The new theorem removes their strictly alternating order. The
smallest remaining cyclic run order is consequently `(1,1,2)`, with
four optional overflows. This is a necessary condition for an unresolved
candidate, not an existence claim or a proof of eventual alternating
overflows for all binary trajectories.

## 7. Bounded review controls and source binding

Run `python3 scripts/review_binary_mixed_pulses.py` to reproduce the
review's source-bound record. It checks the projection formula on all
local states, all extension bits and carries at widths two through
five; recomputes the sixteen-source `D^3` obstruction; checks both edges
of the displayed width-seven mixed cycle; and verifies the isolated
four-A return control. It also verifies the saved layer-extension
bookkeeping and the final recorded empty layer, without regenerating
macro closures or rerunning the expensive producer.

These bounded controls support the conceptual review. The standalone
full arithmetic/closure/SCC validator remains the complete computational
audit of the theorem certificate.
