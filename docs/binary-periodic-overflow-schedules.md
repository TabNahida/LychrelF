# Binary periodic overflow: a restriction independent of digit return period

**English** · [简体中文](binary-periodic-overflow-schedules.zh-CN.md) · [Topic index](topics.md)

## 1. A new restricted all-period theorem

**Theorem.** If an infinite positive binary reverse-and-add trajectory
has an eventually periodic overflow sequence whose least period is at
most 18, that sequence is eventually strictly alternating.

Equivalently, every primitive nonalternating schedule of length at most
18 is impossible. This conclusion does not require the outside digits
to stabilize, the digits to have the same temporal period as the overflow
word, or the trajectory to belong to a returning family.

There is a parallel family statement: a returning binary family with
stabilized exterior digits cannot have any of these nonalternating
overflow schedules, even when its return period is an arbitrarily large
multiple of the overflow word's least period. If that least period is
at most 18, its growth is therefore exactly half its return period.
The [minimum-growth theorem](binary-minimum-growth-boundaries.md) then
forces constant outer growing interiors.

This is a restriction on **overflow-word complexity**, not a proof that
every binary return has minimum growth. Least overflow periods above
18 remain outside this certified theorem. The
[earlier growth-twelve theorem](binary-two-copy-boundaries.md) still
supplies additional exclusions at specified digit periods 20 and 22.

The proof excludes all 126 admissible primitive nonalternating schedules
through period 18. It certifies 166,042 candidate states and 270,033
carry-labelled edges, grouped as follows. Candidate counts include every
successive complete lift, before removing its nonrecurrent states.

| Least overflow period | Schedules | Candidate states | Candidate edges | Largest first empty width |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 18 | 23 | 3 |
| 4 | 1 | 288 | 426 | 7 |
| 6 | 2 | 268 | 366 | 5 |
| 8 | 3 | 760 | 1,068 | 7 |
| 10 | 6 | 2,444 | 3,586 | 11 |
| 12 | 9 | 6,808 | 10,598 | 14 |
| 14 | 18 | 62,204 | 105,874 | 20 |
| 16 | 30 | 53,072 | 86,420 | 27 |
| 18 | 56 | 40,180 | 61,672 | 17 |

## 2. Why the overflow period can be fixed without fixing the digit period

Let $`\delta=(\delta_0,\ldots,\delta_{q-1})`$ be an overflow schedule.
At local width $m$, retain a phase $t\in\mathbb Z/q\mathbb Z$, the
last $m$ digits as an integer $X$, and the first $m$ digits as an integer
$Y$. Thus $`0\le X<2^m`$ and $`2^{m-1}\le Y<2^m`$.
For either incoming high-block carry $`h\in\{0,1\}`$, compute

```math
U=X+R_m(Y),\qquad V=Y+R_m(X)+h,\qquad d=[V\ge2^m],
```
```math
X'=U\bmod2^m,\qquad Y'=\lfloor V/2^d\rfloor.\qquad\text{(1)}
```

Retain the edge
$(t,X,Y)\to(t+1,X',Y')$ exactly when $d=\delta_t$.
These equations are necessary for every actual trajectory whose numeral
has at least $2m$ digits. The blocks are then disjoint, and the unspecified
middle contributes precisely the free bit $h$. The graph also admits
formal paths that might have no consistent middle, which is harmless
for an exclusion.

**Every directed cycle is retained.** In particular, cycles can have
length $2q,3q,\ldots$; they are not filtered to have length exactly $q$.
An arbitrary infinite temporal path is allowed as well. This is why an
empty recurrent graph excludes all digit periods sharing the schedule,
rather than only a return of period $q$.

For example, the schedule `0111` has a nonempty recurrent graph through
width six and an empty one at width seven. At width six its recurrent
part contains the following eight-cycle, in $(t,X,Y)$ coordinates:

```math
\begin{aligned}
(0,2,43)&\to(1,55,59)\to(2,46,59)\to(3,37,44)\\
&\to(0,50,42)\to(1,7,61)\to(2,54,58)\to(3,13,43)
\to(0,2,43).
\end{aligned}
```

One valid incoming-carry sequence is $00000010$. The overflow word
repeats after four edges, while these local block values return only
after eight. The exact four-step radial graph has maximum width five.
Replacing the schedule problem with that exact-period problem would
therefore lose the all-multiples conclusion.

## 3. Complete recurrent lifting and its proof

The width-one graph starts with every $(t,X,1)$ for $`X\in\{0,1\}`$.
For each width remove all edges between distinct strongly connected
components (SCCs). An isolated singleton without a self-loop contributes
no retained vertex. The remaining edges are exactly the edges on cycles.

Suppose the recurrent graph at width $m$ is known. Every candidate at
width $m+1$ has the form

```math
\widetilde X=X+a2^m,\qquad \widetilde Y=2Y+z,
\qquad a,z\in\{0,1\}.\qquad\text{(2)}
```

All four extensions of every retained vertex are generated. A candidate
edge is evaluated directly by (1). Its projection to width $m$ is

```math
\pi(t,\widetilde X,\widetilde Y)
=(t,\widetilde X\bmod2^m,\lfloor\widetilde Y/2\rfloor),
```
```math
\widehat h=\lfloor(a+z+h)/2\rfloor.\qquad\text{(3)}
```

Require the entire projected edge, including $\widehat h$, to belong to
the previous recurrent graph. Then recompute the complete recurrent
part of the lifted graph.

To prove completeness, take any cycle at width $m+1$. Projecting every
edge by (3) produces a closed walk at width $m$. Every edge of a closed
walk lies within one SCC and was retained there. Its source and target
are among (2), and its true carry is included. Thus the lift loses no
cycle. Conversely, every retained lifted edge satisfies the exact local
arithmetic. Induction proves that each saved graph is the full recurrent
graph for this schedule at its width.

For an infinite actual trajectory, fix any width $m$. Its values strictly
increase, so its numeral eventually has at least $2m$ digits. Its local
states then form an infinite path in the finite width-$`m`$ graph. Every
such path eventually remains in an SCC containing a cycle. Therefore an
empty recurrent graph at any finite width contradicts an eventually
repeated schedule. Applying this reasoning at successive widths also
justifies the projection pruning for arbitrary infinite paths, despite
their possible initial transients.

A stabilized-exterior returning family instead supplies a closed local
walk directly: choose the family parameter large enough for both its
initial and final exterior blocks to stabilize. Its digit return period
need only be a multiple of $q$.

## 4. Complete schedule coverage and independent validation

The binary leading digit is always one. Its last digit alternates after
each addition, and an outgoing step from last digit one must overflow.
Consequently one temporal parity class is all ones. If the overflow's
least period $q$ is odd, shifting by $q$ interchanges the two parity
classes, forcing every overflow bit to be one and hence $q=1$.
Otherwise $q$ is even, one parity class is compulsory, and the other
is arbitrary. Removing the strictly alternating word leaves the schedules
in the table. Cyclic rotations are identified; no digit period is reduced.

The generator enumerates the optional parity positions. The independent
validator instead enumerates **every binary word through length 18**,
checks both parity choices over two consecutive repeats, removes words
with a proper period, and canonicalizes rotations. The two enumerations
agree on exactly 126 schedules.

For every layer the certificate saves all candidate vertices, every
carry-labelled edge, the SCC partition, and a strict integer rank between
distinct SCCs. The validator imports no package implementation. It
recomputes each arithmetic edge using positional digit sums, independently
reconstructs the four extensions and projected carries, and checks:

1. The stated components partition all candidates exactly.
2. Each component is reachable from a representative in both its forward
   and reversed internal graph, proving strong connectivity.
3. Every edge between components strictly increases the saved rank,
   excluding a hidden larger SCC.
4. The saved retained set consists exactly of vertices on internal edges.

These checks establish the SCC decomposition without trusting the
producer's decomposition algorithm. Every excluded schedule ends in an
empty recurrent set. The alternating positive control remains alive
through width eight, with retained counts $2,2,4,6,6,6,6,6$, agreeing
with the known all-width six-state classification.

The production limits are width 40, 100,000 candidates per layer, and
30 seconds checked between complete layers. Every certified schedule
closes before these limits; the greatest empty width is 27. An incomplete
run retains a frontier and never receives an exclusion status.

## 5. The analytic route investigated before the schedule proof

The all-period question motivated two exact infinite-word formulations.
They are useful necessary conditions, but neither yields the unrestricted
growth obstruction at this checkpoint. The derivation is retained here
to separate a valid identity from a proposed invariant.

Suppose a period-$`p`$ stabilized exterior has infinite low and high radial
bits $`a_t(j),z_t(j)`$. Write $c_t(j)$ for the low carry entering column
$j$, so $c_t(0)=0$. The low-column relation is

```math
a_{t+1}(j)=a_t(j)+z_t(j)+c_t(j)-2c_t(j+1).\qquad\text{(4)}
```

In the 2-adic integers define
$`x_t=\sum_{j\ge0}a_t(j)2^j`$ and
$`v_t=\sum_{j\ge0}z_t(j)2^j`$. Multiplying (4) by $2^j$ and
telescoping the carries gives

```math
x_{t+1}=x_t+v_t,\qquad \sum_{t=0}^{p-1}v_t=0
\quad\text{in }\mathbb Z_2.\qquad\text{(5)}
```

These are 2-adic values, not nonnegative ordinary real sums. Therefore
the leading one in every $v_t$ does not make (5) contradictory.

For the real reversed-coordinate values define

```math
u_t=\sum_{j\ge0}a_t(j)2^{-j-1},\quad
y_t=\sum_{j\ge0}z_t(j)2^{-j-1},\quad
C_t=\sum_{j\ge0}c_t(j)2^{-j-1}.
```

For the low equation, the shifted carry sum is
$`\sum_{j\ge0}c_t(j+1)2^{-j-1}=2C_t`$, because $c_t(0)=0$.
For the high equation put
$`h_t(j)=a_t(j)+z_t(j)+d_t(j+1)-2d_t(j)`$ with
$`d_t(0)=\delta_t`$. Its real digit value is
$`H_t=u_t+y_t-\delta_t`$. A nonoverflowing output has value
$`y_{t+1}=H_t`$; an overflowing output prepends one and has value
$`y_{t+1}=(1+H_t)/2`$. Thus absolute convergence and these two carry
telescopes give

```math
u_{t+1}=u_t+y_t-3C_t,\qquad
2^{\delta_t}y_{t+1}=u_t+y_t.\qquad\text{(6)}
```

Here $1/2\le y_t\le1$, and the endpoint parity alternates between
$u_t\le1/2$ and $u_t\ge1/2$. Equality cases must be retained: distinct
infinite bit strings can have the same dyadic real value. Summing and
multiplying (6) around the temporal cycle yields

```math
\sum_tu_t=\sum_t\delta_ty_{t+1},\qquad
\sum_ty_t=3\sum_tC_t,\qquad
g=\sum_t\log_2(1+u_t/y_t).\qquad\text{(7)}
```

The real aggregate conditions, even with the immediate endpoint carry
bounds, do **not** imply $g=p/2$. An explicit relaxed two-phase example is

```math
\delta=(1,1),\quad (u_0,u_1)=(2/5,4/5),\quad
(y_0,y_1)=(2/3,8/15),\quad (C_0,C_1)=(4/45,14/45).\qquad\text{(8)}
```

It satisfies (6), the alternating endpoint intervals, and
$0\le C_0\le1/4$, $1/4\le C_1\le1/2$. Its product in (7) is
$(8/5)(5/2)=4$, giving $`g=2>p/2`$. It is not a valid exterior trajectory:
the digits must additionally satisfy every column equation and (5).
Thus an argument based only on these aggregate real constraints fails.

The earlier aggregate radial discrepancy $E_j$ also increases on some
reachable edges and decreases on others; the exact counterexamples and
the discounted sum identity remain in
[the previous investigation](binary-two-copy-boundaries.md#8-evidence-toward-an-all-period-question-and-a-failed-scalar-rank).
No monotonicity or universal contradiction is inferred from either route.

## 6. Further probes, explicit limits, and reproduction

Separate exploratory schedule lifts covered primitive periods 20 and 22.
At period 20, 98 schedules closed and one encountered the 100,000-candidate
cap. The exceptional word was `01010101110111011111`: its last completed
layer was width 29, and the next layer had 104,044 candidates. An explicit
retry with a 1,000,000-candidate cap and width limit 70 reached an empty
core at width 44. All 186 primitive period-22 schedules closed in the
initial probe, with greatest empty width 31.

These larger probes were not independently certified here and are not
part of the theorem. Their summaries, caps, and prototype source are
preserved in [the exploration record](../results/binary_overflow_schedule_exploration.json).
In particular, repeated finite success does not establish the claim for
all overflow periods. The next conceptual target is a symbolic lifting
or ranking rule that works with the schedule itself as a parameter.

```bash
python3 scripts/certify_binary_overflow_schedules.py
python3 scripts/validate_binary_overflow_schedules.py
python3 -m unittest tests.test_binary_overflow_schedule -v
```

The durable outputs are the [complete compressed certificate](../results/binary_overflow_schedules.json.gz),
[summary](../results/binary_overflow_schedule_summary.json), and
[independent audit](../results/binary_overflow_schedule_validation.json).
No new integer-trajectory steps were searched, and no positive returning
family was constructed by this exclusion.
