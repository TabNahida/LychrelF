# Guarded returns and component-specific finite path bounds

**English** · [简体中文](binary-guarded-return-bounds.zh-CN.md) · [Topic index](topics.md)

## 1. Results

Every actual finite binary integer can execute at most **nine consecutive
visible width-seven returns with zero waiting loops**, and at most **57
consecutive visible returns whose waiting counts are chosen independently
from `{0,1}`**. All compatible high carries are allowed. No palindrome
avoidance is assumed, so these conclusions also apply to nonpalindromic
trajectories in this interface.

The bounds replace 30 and 471 from the frozen
[flexible-return package](binary-flexible-returns.md). They are safe upper
bounds, not assertions of attainment. Consequently every block of 58
completed visible returns contains a waiting count at least two. An
infinite sequence of completed returns, if one exists, must contain such
larger gaps infinitely often. No exclusion for gaps two or larger, or for
arbitrary finite gaps, follows.

There are two improvements. First, the
[short-wait padding theorem](binary-short-wait-padding.md) restricts the
middle at every subsequent return boundary to `000 W 000`. Second, a
refined condensation calculation assigns each cyclic component its own
lifted path budget. It avoids charging every component the largest budget
from an unrelated part of the next graph.

The graph widths and candidate budgets do not increase. The new guarded
zero-gap graph closes at inward width nine, within the old limit ten;
the `{0,1}` graph closes at the old limit 21. Both retain the existing
1,000-candidate limit. No new actual-middle width enumeration is used.

## 2. The inherited exact interface and guard implication

A return starts and ends at exterior `S_7=(low,high)=(6,96)`, and follows

```text
PREFIX (L0 P1)^k L0 R1 Z0 F0.
```

Here `PREFIX` is the frozen twenty-operation visible prefix. The operation
word consumes `24+2k` raw additions and increases middle width by `16+k`.
Every individual operation is nondecreasing in width. The final `F0`
retains its whole sum, including either possible high carry.

For each `k` in `{0,1,2,3}`, the short-wait theorem applies even to the
last four prefix phases followed by this wait and recovery. It proves
that every successful completed output has three leading and three
trailing zeroes. Hence in a sequence with gaps in `{0,1}`, every boundary
after the first return has those guards. Every later return in the
sequence is a guard-to-guard return.

The [zero-guard prefix theorem](binary-zero-guard-prefix.md) additionally
forces carry 17 to one on every successful guarded prefix. Together with
the earlier internal-return carry language, it yields the prescribed
carry template on appropriate internal returns. This package does not
need to remove other carry possibilities: its final graph retains all
compatible carries, so the nine and 57 bounds depend only on the proved
output guards and the complete flexible-carry relation.

## 3. Guard-restricted lifts of a frozen graph

At inward width `r`, retain low and high blocks `(u,v)` of `r` bits.
The actual middle must have width at least `2r`. The frozen flexible
relation allows the unretained center to supply either high incoming
carry independently at every operation. It therefore contains every
actual return with an allowed gap, although some relaxed paths may have
no finite-middle realization.

The parent projection is

```math
\pi_r(u,v)=(u\bmod2^{r-1},\lfloor v/2\rfloor).
\qquad\text{(1)}
```

Start at width zero with the zero vertex and its self-loop. At widths
one, two, and three, the guard condition allows only `(u,v)=(0,0)`.
At each later width, lift every retained parent vertex in all four ways:

```math
(u+a2^{r-1},2v+z),\qquad a,z\in\{0,1\}.
\qquad\text{(2)}
```

Retain an edge between candidate vertices exactly when it is an edge of
the frozen complete flexible-return relation and its projection is an
internal edge of a cyclic parent strongly connected component. Record
all edges of this candidate graph, including transient ones. Only its
internal cyclic edges and their endpoints are used to construct the
next layer.

Each new candidate is present in the corresponding frozen layer. This
follows inductively: restricting vertices and edges cannot create a new
cycle, so each new retained component lies inside a frozen retained
component. The producer records the frozen index of every new vertex
and takes the exact induced edge set with the new parent projection
filter. The independent validator also recomputes every new edge using
full exterior blocks and ordinary binary addition.

The restriction is sound for finite path bounds. A path segment staying
inside a cyclic component at width `r` has its actual lifted vertices
among (2), and all its lifted edges survive the required parent filter.
Thus that segment is a path in the next candidate graph. A finite path
may enter or leave cyclic components; those transitions must be counted
separately, as in the next section. No infinite-path inference is used
as a substitute for this finite-path argument.

## 4. A separate lifted budget for every cyclic component

Let `G_r` be a candidate graph, and let its condensation graph have
components `C`. Every edge of `G_(r+1)` projects to an internal cyclic
edge of `G_r`. It follows that every connected path in `G_(r+1)` lies
over a single cyclic component of `G_r`. In particular, each component
`D` of `G_(r+1)` has a unique parent component `p(D)`.

Suppose the deeper layer has already supplied a bound `d_(r+1)(D)`
for the length of any supported path ending in its component `D`.
Assign the width-r component cost

```math
c_r(C)=
\begin{cases}
\max\bigl(\{0\}\cup\{d_{r+1}(D):p(D)=C\}\bigr),
   &C\text{ is cyclic},\\
0,&C\text{ is an acyclic singleton}.
\end{cases}
\qquad\text{(3)}
```

Then process the condensation DAG in topological order:

```math
d_r(C)=c_r(C)+
\max\bigl(\{0\}\cup\{d_r(P)+1:P\longrightarrow C\}\bigr).
\qquad\text{(4)}
```

At the final layer, all components are acyclic, so their costs are zero;
(4) is exactly the longest directed-path calculation in that DAG.
Proceeding outward determines every cost in (3).

To justify (3), a path segment internal to `C` lifts to the deeper graph,
all of whose relevant components have parent `C`. If its terminal deeper
component is `D`, its length is at most `d_(r+1)(D)`. Taking the maximum
only over those `D` therefore bounds every internal segment. For (4), a
path can visit each condensation component at most once. Each transition
between components costs one return, and the internal segment at its
new component costs at most (3). These two facts prove (4) by induction
on topological order. Finally, `max_C d_r(C)` bounds any supported path
at that width.

The previous formula assigned every cyclic component the same global
deepest-layer maximum. That remains sound but can count mutually
unrelated large costs repeatedly along a condensation path. Formula (3)
retains which parent each deeper path actually belongs to. It still may
overestimate compatible realizations, so the result is an upper bound.

As a control, applying (3)--(4) directly to the **unchanged** unrestricted
frozen graphs gives supported bounds 21 and 68, improving their old
global-component bounds 29 and 469. The guard restriction then gives
eight and 55, as recorded below.

## 5. Complete guarded graphs and finite path budgets

For zero gaps, the complete layer counts are:

| r | Candidates | Edges | Retained vertices | Component-specific bound |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 | 8 |
| 2 | 1 | 1 | 1 | 8 |
| 3 | 1 | 1 | 1 | 8 |
| 4 | 4 | 12 | 3 | 8 |
| 5 | 12 | 33 | 3 | 7 |
| 6 | 12 | 72 | 6 | 6 |
| 7 | 24 | 162 | 9 | 5 |
| 8 | 36 | 174 | 6 | 4 |
| 9 | 24 | 0 | 0 | 0 |

Thus a zero-gap sequence whose boundaries have three guards and whose
initial middle has width at least 18 contains at most eight returns.

For gaps independently chosen from `{0,1}`, the complete layers are:

| r | Candidates | Edges | Retained vertices | Component-specific bound |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 | 55 |
| 2 | 1 | 1 | 1 | 55 |
| 3 | 1 | 1 | 1 | 55 |
| 4 | 4 | 16 | 4 | 55 |
| 5 | 16 | 90 | 6 | 55 |
| 6 | 24 | 144 | 6 | 54 |
| 7 | 24 | 288 | 12 | 53 |
| 8 | 48 | 1032 | 22 | 52 |
| 9 | 88 | 3962 | 44 | 50 |
| 10 | 176 | 12334 | 86 | 48 |
| 11 | 344 | 25010 | 126 | 46 |
| 12 | 504 | 33027 | 167 | 44 |
| 13 | 668 | 29020 | 97 | 36 |
| 14 | 388 | 9147 | 67 | 26 |
| 15 | 268 | 4749 | 66 | 19 |
| 16 | 264 | 4284 | 68 | 16 |
| 17 | 272 | 4054 | 38 | 14 |
| 18 | 152 | 1003 | 7 | 7 |
| 19 | 28 | 96 | 5 | 5 |
| 20 | 20 | 33 | 1 | 3 |
| 21 | 4 | 2 | 0 | 1 |

The last graph has two transient edges, so its path bound is one,
although its recurrent core is empty. A guarded sequence starting at
middle width at least 42 therefore contains at most 55 returns.
All raw intermediate states and all compatible carries are retained;
only return endpoints and recurrent parent projections are restricted.

## 6. Arbitrary initial widths and the final constants

The frozen exhaustive initial-width lemma examines every middle of
width zero through ten, retaining leading zeroes. It proves that no
zero-gap return can start there. The only `{0,1}` successes in that
range have initial width nine and gap one, at values 28, 52, 88, and 112.
The new validator replays exactly those 4,094 full-integer attempts;
it does not extend their width range.

For zero gaps, any completed first return starts at width at least 11.
Its output has width at least `11+16=27`, exceeds the required width 18,
and has three guards. All subsequent return boundaries remain guarded.
There are at most eight subsequent returns, giving

```math
\boxed{1+8=9.}
\qquad\text{(5)}
```

For gaps zero and one, suppose two returns complete. If the starting
width is at least 11, their output width is at least `11+16+16=43`.
Otherwise the frozen lemma forces initial width nine and first gap one,
so the width after the second return is at least `9+17+16=42`.
The second output and all subsequent outputs have three guards.
The remaining sequence contains at most 55 returns, giving

```math
\boxed{2+55=57.}
\qquad\text{(6)}
```

Sequences ending before these initial allowances already satisfy the
bounds. This proves the claims for every nonnegative initial middle
width, including the empty middle. The argument is about the specified
visible interface and does not constrain a trajectory after it leaves
that interface or waits forever without completing another return.

## 7. Discovery routes and unchanged limits

The first guarded graph experiment used the old global-component
recurrence. It gave supported bounds eight and 232. Keeping individual
parent components, rather than enlarging any graph, gave eight and 55.
The unrestricted frozen-graph controls 21 and 68 isolate the contribution
of this new recurrence from the separate contribution of zero guards.

A second discovery calculation imposed the fully prescribed internal
carry word, using the zero-guard carry theorem and the earlier internal
carry restriction. It closed at the same widths. Its coarse global
component bound for `{0,1}` was 233, which is larger than 232 despite
having fewer edges: coarse SCC-based bounds need not vary monotonically
when removing edges splits components. No stronger result from that
calculation is claimed or used in the certificate. The final package
retains every flexible carry and uses the parent-specific recurrence.

Broader guarded flexible-carry probes remain incomplete at the same
1,000-candidate cap and maximum 21 requested layers:

| Allowed gaps | Last completed width | Last candidates | Last edges | Last retained | Required next candidates |
| --- | ---: | ---: | ---: | ---: | ---: |
| `{0,1,2}` | 12 | 984 | 157492 | 364 | 1456 |
| `{0,1,2,3}` | 11 | 636 | 122785 | 271 | 1084 |

These discovery counts are not independently certified exclusions. The
next layer was not computed. The short-wait theorem makes the guard
restriction mathematically sound for those gap sets, but it does not
force their relaxed graphs to become empty within the declared budget.
There is no argument that every bounded-gap family is excluded, and no
claim that an infinite completed-return sequence must have unbounded gaps.

## 8. Validation, reproduction, and preservation

The producer extracts the restricted graphs from the frozen complete
flexible-return certificate. The independent validator imports no new
producer arithmetic. It reconstructs candidate lifts and inherited edge
sets, then checks **every new graph edge set** against full-exterior
binary addition using the frozen independent arithmetic checker. It
verifies each SCC through forward and reverse reachability and each
condensation rank. It independently recomputes all parent labels and
component costs using incoming-edge dynamic programming, whereas the
producer propagates distances along outgoing edges.

The certificate records all states, edges, frozen vertex indices,
components, parent labels, costs, distances, and final bounds. Targeted
tests reject a missing edge, altered guard lift, understated component
cost, or changed child parent. A deliberately reduced candidate cap
must remain incomplete and emit no return bound. The original
unrestricted reweighting controls and short-width integer controls are
also replayed. Source hashes bind both new files and frozen prerequisites.

```sh
python3 scripts/certify_binary_guarded_returns.py
python3 scripts/validate_binary_guarded_returns.py
python3 -m unittest tests.test_binary_guarded_returns
```

The artifacts are
[`binary_guarded_returns_certificate.json.gz`](../results/binary_guarded_returns_certificate.json.gz)
and
[`binary_guarded_returns_validation.json`](../results/binary_guarded_returns_validation.json).
The frozen guard checkpoint has SHA-256
`cd8bdb5f31f13395dd0383ea4e4a3b375356f410870701a67b03ce12314beae2`.
Its 864 non-overview bindings remain unchanged. No previous source,
proof document, certificate, or validation report is rewritten.
