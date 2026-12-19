# A growth-exact period-twenty-four frontier in base six

## 1. Result and its scope

For base-six one-constant-run returns, earlier work excludes every period
below twenty-four. At period twenty-four, the modular and endpoint bounds
leave only total length growth ten. The present work gives two further
results:

1. Every compatible endpoint walk has exactly four positive-cost edges,
   each of cost one, in a precisely specified fourteen-state graph.
2. There is no period-twenty-four, growth-ten one-run cycle whose left
   and right boundaries, **in every phase**, can each be represented by at
   most thirty-two digits.

The second statement is a finite boundary-width exclusion. It does not
exclude an arbitrarily wide boundary cycle. The complete exterior graph
at width thirty-two remains nonempty, with 8,615 states and 13,496 labelled
edges. A declared candidate-state cap stops the next expansion. No
all-width stabilization, new Lychrel number, or general termination result
is asserted.

An eventual cycle after a finite preperiod is covered if its recurring
phases satisfy the stated boundary-width limit. The finite preperiod
itself need not satisfy that limit.

## 2. Why period twenty-four requires growth ten

The existing [modular obstruction](one-run-reverse-automaton.md) and
[endpoint potentials](exterior-growth-bounds.md) imply

\[
4\mid p,\qquad 5\mid g,\qquad p/3\le g\le p/2.
\]

The [period-twenty induction](exterior-block-period-twenty.md), together
with the preceding exclusions, leaves twenty-four as the next unresolved
period. Substituting \(p=24\) gives \(8\le g\le12\), so \(g=10\).

For an endpoint state \(s=(x,y)\), let \(P(s)\) be the certified upper
potential from the earlier table. Every endpoint edge \(s\to t\) with
overflow \(\delta\) has nonnegative integer reduced cost

\[
\rho(s,t)=1-2\delta+P(s)-P(t)\ge0.
\]

On a closed walk of length twenty-four and growth ten,

\[
\sum\rho=24-2\cdot10=4.                    \tag{1}
\]

Thus at most four edges can have positive cost. Retaining only zero-cost
edges, as was valid for period twenty, would discard every required walk
here: its total cost would be zero instead of four.

## 3. Exact simultaneous period and growth pruning

For a finite directed multigraph with nonnegative integer edge costs,
write \(R_{\ell,c}(u,v)\) when a path of exactly \(\ell\) edges and total
cost exactly \(c\) goes from \(u\) to \(v\). Start with

\[
R_{0,0}(u,v)=[u=v],\qquad R_{0,c}(u,v)=0\ (c>0),
\]

and use the recurrence

\[
R_{\ell+1,c}(u,v)=
\bigvee_{u\xrightarrow{\rho}w,\ \rho\le c}
R_{\ell,c-\rho}(w,v).                       \tag{2}
\]

An edge \(e:u\to v\) belongs to a required closed walk if and only if

\[
R_{23,4-\rho(e)}(v,u)=1.                    \tag{3}
\]

The algorithm stores the destination sets as integer bitsets and tracks
only costs zero through four. Edges between distinct strongly connected
components can be discarded first. This does not change closed walks.

Equation (3) is an exact criterion, including walks that repeat edges or
repeat a shorter cycle. A simple-cycle enumeration would not be enough.
The pruning operation is idempotent: the witness closed walk for any
retained edge consists entirely of other retained edges, so it survives
a second application.

This is also an exact growth criterion. Summing potential differences
around a closed length-twenty-four walk cancels them, so cost four is
equivalent to overflow sum ten, not merely a bound on that sum.

### 3.1 The four endpoint defects

Applying (3) to all thirty endpoint states and sixty labelled edges leaves
fourteen states and twenty-eight edges. Twenty-four edges have cost zero.
The remaining four are:

| Source \((x,y)\) | Target | Overflow \(\delta\) | High carry \(h\) | Cost |
| --- | --- | --- | --- | --- |
| \((2,1)\) | \((3,3)\) | 0 | 0 | 1 |
| \((2,1)\) | \((3,4)\) | 0 | 1 | 1 |
| \((3,3)\) | \((0,1)\) | 1 | 0 | 1 |
| \((3,3)\) | \((0,1)\) | 1 | 1 | 1 |

Consequently every required walk has **exactly four** unit-cost edges,
with zero-cost paths between them. A counting recurrence finds 6,623,232
rooted labelled walks. This count distinguishes the starting vertex and
the complete ordered sequence of twenty-four carry-labelled edges. It is
not a count of distinct overflow words or rotation classes. The
independent validator reproduces this count by tracking growth directly.

The four-defect description is an exact structural compression available
for future work. No claim is made that every such endpoint word can be
completed through the interior.

## 4. Exterior blocks and lossless lifting

At width \(m\), let \(M=6^m\), let \(X\in[0,M)\) be the least significant
block, and let \(Y\in[M/6,M)\) be the most significant block. Let
\(R_m\) reverse exactly \(m\) digits, retaining internal padding zeros.
For an interior high carry \(h\in\{0,1\}\), set

\[
B=X+R_m(Y),\quad S=Y+R_m(X)+h,\quad
\delta=[S\ge M].
\]

The exact block transition is

\[
X'=B\bmod M,\qquad
Y'=\begin{cases}S,&\delta=0,\\\lfloor S/6\rfloor,&\delta=1.\end{cases}
                                                               \tag{4}
\]

The carry remains a label even when both carry choices produce the same
visible target after overflow truncation.

The endpoint projection of a width-\(m\) state is
\((X\bmod6,\lfloor Y/6^{m-1}\rfloor)\). Use its potential in (1).
Every actual block transition projects to an allowed endpoint edge, so
the reduced costs remain nonnegative. Because the initial retained graph
has costs only zero and one, the same is true at every subsequent width.

To lift a width-\(m-1\) state \((x,y)\), enumerate all thirty-six pairs

\[
(X,Y)=(x+u6^{m-1},\ 6y+v),\qquad 0\le u,v<6.
\]

If the new high carry is \(h\), the projected high carry is

\[
\widehat h=\left\lfloor\frac{u+v+h}{6}\right\rfloor.       \tag{5}
\]

It is not generally equal to \(h\). Retain a lifted edge only if its
target is among the candidate states and its projected labelled edge is
in the previous graph, then apply (3).

This procedure loses no required width-\(m\) walk: its projection is a
required width-\(m-1\) walk, so all projected states and labelled edges
survive the previous pruning. Conversely every retained edge is an exact
width-\(m\) block transition and has a witness closed walk of the required
length and growth. Induction therefore identifies the exact edge core of
the full exterior graph at each completed width, without listing the
entire \(6^{2m}\)-scale state space.

## 5. An exact test for closing the boundaries against constant bulk

The nonextreme bulk digit follows

\[
1\longrightarrow2\longrightarrow4\longrightarrow3\longrightarrow1.
\]

For a phase digit \(d\) define

\[
c=\lfloor2d/6\rfloor,\qquad d'=2d-5c.
\]

Consider the literal word \(Y\,d^k\,X\), with both boundary blocks of
width \(m\), and \(k\) sufficiently large. An edge (4) gives the exact
uniform-bulk transition

\[
Y\,d^k\,X\longmapsto Y'\,(d')^{k+\delta}\,X'             \tag{6}
\]

if and only if

\[
\boxed{\left\lfloor B/M\right\rfloor=h=c,
\qquad \delta=0\ \text{or}\ S\bmod6=d'.}                \tag{7}
\]

To prove necessity, the carry from the low block into the first bulk
column must be \(c\): otherwise that column differs from \(d'\) by one.
Every following bulk column has the same stable carry \(c\), so the carry
entering the high block is \(h=c\). When \(\delta=1\), the high sum has
\(m+1\) digits. Its bottom digit is discarded when retaining the top
\(m\) digits and becomes the extra bulk digit in (6), forcing
\(S\bmod6=d'\). When \(\delta=0\), no digit is discarded.

For sufficiency, the low block produces \(X'\) and carry \(c\); each
bulk column then produces \(d'\) and preserves \(c\); the high block
produces \(Y'\), with precisely the required additional bulk digit in the
overflow case. This proves (6) for every positive \(k\).

Implement (7) by expanding each block state to \(((X,Y),i)\), where
\(i\in\mathbb Z/4\mathbb Z\) selects the bulk digit. Every edge advances
\(i\) by one. Applying (3) to this filtered graph finds all twenty-four-step,
growth-ten constant-bulk closures. It finds none at any completed width
from one through thirty-two.

The scope of the width bound requires care. Any one-run cycle with both
boundaries of length at most \(m\) **in every phase** can be written with
both boundaries of length exactly \(m\) by absorbing adjacent bulk digits
into the boundaries. Choose the run parameter large enough to do this at
all phases. The remaining bulk length increases by exactly \(\delta\)
at each step, so the cycle is represented by (6) and (7). It would supply
a closed walk in the filtered graph, contradicting its emptiness.

Bounding only the initial phase's two boundaries by thirty-two does not
by itself guarantee the same bound at all intermediate phases. The
result is deliberately stated with a common bound across all phases.
Extreme bulk digits zero and five are handled by the earlier
[constant-drift exclusion](one-run-boundary-dynamics.md); the present closure graph
uses only the four nonextreme phases.

## 6. Exact finite frontier and stopping rule

| Width | Retained states | Retained edges | Bulk-compatible edges before cycle pruning |
| --- | ---: | ---: | ---: |
| 1 | 14 | 28 | 19 |
| 2 | 145 | 289 | 174 |
| 3 | 970 | 1,843 | 1,131 |
| 4 | 2,338 | 3,824 | 2,096 |
| 5 | 2,575 | 3,977 | 2,157 |
| 6 | 2,319 | 3,541 | 1,914 |
| 7 | 2,596 | 4,048 | 2,318 |
| 8 | 2,007 | 3,121 | 1,749 |
| 9 | 1,593 | 2,455 | 1,303 |
| 10 | 1,510 | 2,335 | 1,267 |
| 11 | 746 | 1,161 | 648 |
| 12 | 900 | 1,405 | 720 |
| 13 | 346 | 511 | 266 |
| 14 | 389 | 608 | 329 |
| 15 | 709 | 1,150 | 631 |
| 16 | 1,453 | 2,455 | 1,408 |
| 17 | 3,343 | 5,576 | 3,178 |
| 18 | 5,471 | 8,821 | 4,899 |
| 19 | 6,405 | 10,027 | 5,473 |
| 20 | 5,650 | 8,871 | 4,865 |
| 21 | 4,614 | 7,081 | 3,869 |
| 22 | 3,398 | 5,332 | 2,934 |
| 23 | 3,784 | 5,942 | 3,258 |
| 24 | 3,037 | 4,750 | 2,632 |
| 25 | 3,172 | 4,965 | 2,719 |
| 26 | 3,640 | 5,751 | 3,214 |
| 27 | 5,041 | 8,081 | 4,573 |
| 28 | 5,509 | 8,720 | 4,921 |
| 29 | 5,937 | 9,424 | 5,245 |
| 30 | 6,801 | 10,997 | 6,134 |
| 31 | 7,525 | 11,906 | 6,539 |
| 32 | 8,615 | 13,496 | 7,391 |

Every row has zero retained edges after the constant-bulk closure test.
The predeclared limits were 300,000 candidate states per lift and 12,000
states after strongly connected component pruning, with requested maximum
width thirty-three. At width thirty-three the next candidate set would
have

\[
36\cdot8615=310140>300000
\]

states. The program stops before constructing it. This is a computational
cap, not a proven maximum possible boundary width.

The generator's SCC cap should not be confused with the independent
validator's degree-trimmed state count. Degree trimming can leave bridges
between cycles; its maximum was 12,484 states, while its exact reachability
step subsequently discards all inadmissible edges.

## 7. Approaches considered and limits learned

The first exploratory request stopped at width fourteen. Counts declined
from 2,596 states at width seven to 346 at width thirteen, but this did not
indicate extinction: they later rose above eight thousand. Extending to
the explicit cap recorded above prevented treating temporary shrinkage as
evidence of an all-width result.

The constant-cardinality insertion used for period twenty is not present
as an adjacent-width stabilization in this recorded profile. No symbolic
insertion hypothesis was certified. The appropriate next structural
target is a description of how the four positive-cost defects interact
with long zero-cost segments, potentially allowing a finite collection
of affine or repeating-block templates. A larger finite scan alone would
still leave the arbitrary-width quantifier unresolved.

A literal-arithmetic test initially compared visible target blocks with
each carry-labelled edge individually. Overflow division can make the
two carry labels share the same target, so visible equality alone does
not identify the actual carry. The test now also verifies the carry
entering the high block. This was a test-oracle correction; the closure
criterion (7) already required the actual carry.

## 8. Reproduction and independent checks

The implementation is
[`exterior_growth_lift.py`](../lychrelf/exterior_growth_lift.py). The full
certificate stores all thirty-two state sets and all labelled retained
edges, with vertex indexes to reduce repeated large integers:

- [`exterior_block_twenty_four_frontier.json`](../results/exterior_block_twenty_four_frontier.json)
- [`exterior_block_twenty_four_validation.json`](../results/exterior_block_twenty_four_validation.json)

The independent validator imports no `lychrelf` implementation. It
reconstructs every candidate block and labelled edge, trims zero-degree
vertices, and uses a Boolean polynomial relation that tracks overflow
counts zero through ten directly. Thus its cycle test does not depend
on the reduced-cost implementation. It verifies the potential
inequalities separately and reconstructs all bulk-compatible edges.

The audit covers 3,381,762 candidate states, 5,363,880 candidate edges,
and 89,974 bulk-compatible phase edges. It reproduces the endpoint walk
count, every complete finite graph, every empty constant-bulk closure,
and the stopping arithmetic at width thirty-three.

Tests compare the cost-pruning operation with exhaustive short walks on
all 256 two-vertex binary-cost graph subsets, including repeated edges
and idempotence. They also compare the closure criterion with literal
reverse-and-add arithmetic across three boundary widths and three bulk
lengths, verify the first three frontier graphs, and check that caps stop
before expansion. A separate conceptual review confirmed both directions
of (7) and the common-width quantifier.

```bash
python3 scripts/certify_exterior_block_twenty_four.py
python3 scripts/validate_exterior_block_twenty_four.py
python3 -m unittest tests.test_exterior_growth_lift
```
