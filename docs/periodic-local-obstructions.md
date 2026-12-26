# Local overflow obstructions with arbitrary exterior boundaries

**English** · [简体中文](periodic-local-obstructions.zh-CN.md) · [Topic index](topics.md)

## 1. Results and scope

Sixteen of the 42 positive-growth nonconstant width-three bulk strongly
connected components in bases two through seven cannot occur in a full
return, **at any exterior-boundary width**. They contain 198 bulk states.
The obstruction uses only the first and last one to four digits of the
numeral, without requiring those digits to reach the periodic interiors.

| Base | Positive nonconstant bulk components | Components excluded here | Bulk states excluded | Local widths used |
| ---: | ---: | ---: | ---: | --- |
| 2 | 2 | 0 | 0 | None |
| 3 | 2 | 1 | 18 | 3 |
| 4 | 15 | 11 | 54 | 1, 2 |
| 5 | 4 | 2 | 114 | 3, 4 |
| 6 | 9 | 2 | 12 | 1 |
| 7 | 10 | 0 | 0 | None |
| **Total** | **42** | **16** | **198** | |

Four of the excluded components already violate the one-digit endpoint
growth bound: their edges all overflow. The remaining twelve require
more than the first exterior digit. There is no temporal-period limit,
total-boundary-width limit, or middle-word-width limit in these selected
component exclusions. Additional inner growing regions are permitted.

This does **not** eliminate all nonconstant width-three families. The
other 26 bulk components remain unresolved by this theorem. A transient
visit to an excluded component also does not imply that the original
integer eventually reaches a palindrome: the bulk might later change
to another component or cease to have the assumed form.

A second consequence concerns actual trajectories without any periodic
interior assumption:

- In base three, starting with at least six digits, at most **seven**
  consecutive reverse-and-add steps can have alternating overflow bits.
- In base four, starting with at least four digits, at most **eleven**
  consecutive steps can have alternating overflow bits.

Either starting parity is allowed. These are certified upper bounds;
attainment by actual integers is not asserted. In particular, eventual
strict alternation is impossible in both bases.

Short exterior blocks also strengthen the earlier universal endpoint
bounds in three selected bases. For any positive infinite trajectory
on which reverse-and-add continues, including after palindromes,

```math
\begin{array}{c|c}
b & \text{interval containing }
 [\liminf\ell(n_t)/t,\ \limsup\ell(n_t)/t]\\\hline
2 &[1/2,\,4/5]\\
3 &[5/9,\,5/8]\\
4 &[1/3,\,3/5]
\end{array} \qquad\text{(4)}
```

These are certified bounds, not claims of convergence or attainment by
actual trajectories. They apply without any periodic-interior assumption.
Section 5.1 gives complete finite-path potentials and their limitations.

## 2. Why a short exterior block constrains arbitrarily wide boundaries

Fix a base $b$ and a local width $m$. In a numeral of length at least
$2m$, let $X$ be its last $m$ digits and $Y$ its first $m$ digits, both
read as conventional base-$`b`$ integers. Thus

```math
0\le X<b^m,\qquad b^{m-1}\le Y<b^m.
```

Let $R_m$ reverse exactly $m$ digits, retaining padding zeros. If $q$ is
the carry entering the leading block from the middle, then

```math
B=X+R_m(Y),\quad S=Y+R_m(X)+q,\quad
\delta=[S\ge b^m],
```

```math
X'=B\bmod b^m,\qquad
Y'=\begin{cases}S,&\delta=0,\\\lfloor S/b\rfloor,&\delta=1.
\end{cases} \qquad\text{(1)}
```

Allowing both $q=0$ and $q=1$ gives a complete necessary local graph.
The middle may constrain $q$ further, but cannot introduce another
possibility. Remove only edges between different strongly connected
components. Call the resulting unrestricted recurrent graph $E_{b,m}$.
Every closed exterior walk survives this operation.

Let $C$ be one complete nonconstant bulk component of the
[periodic carry graph](periodic-bulk-dynamics.md). Form the graph
$`E_{b,m}\times_\delta C`$: a product edge consists of an exterior edge
and a bulk edge with the **same overflow bit**. All other carry labels
remain independent. In particular, the carry $q$ is not equated to a
bulk carry at depth $m$.

**Local product theorem.** If $`E_{b,m}\times_\delta C`$ is acyclic, no
full fixed-boundary growing return can have its recurring bulk in $C$,
regardless of the lengths of its actual exterior boundaries.

**Proof.** Choose the growth parameter large enough that every phase
has at least $2m$ digits and has settled periodic carries in the two
growing interiors. A full return induces a closed walk of its first and
last $m$ digits, and hence a closed walk in $E_{b,m}$. Its bulk phases
induce a closed walk in $C$. Both use the actual length-increase sequence
$\delta_t$, so they give a closed walk in the product. This contradicts
acyclicity. Nothing in this projection locates the start of the bulk at
depth $m$. The actual finite boundary can be shorter or longer. QED.

This is a different quantifier from the earlier
[exact interface exclusions](periodic-boundary-synthesis.md). An empty
graph after requiring a periodic interface at depth $m$ cannot eliminate
larger boundaries. An empty **unrestricted** local product does eliminate
them, because every larger boundary still has the same outer projection.

## 3. Complete exterior graphs and finite certificates

The recurrent exterior graph can be constructed without enumerating
every possible word at every width. Extend a width-$`(m-1)`$ state $(x,y)$
by arbitrary digits $a,z$:

```math
X=x+ab^{m-1},\qquad Y=by+z.
```

An incoming carry $q$ induces the outer projected carry

```math
\widehat q=\left\lfloor\frac{a+z+q}{b}\right\rfloor. \qquad\text{(2)}
```

Keep the exact edge (1) only when its complete labelled projection
belongs to the preceding recurrent graph, and retain its recurrent
edges. Every closed walk at width $m$ projects to a closed walk at width
$m-1$, so induction proves that no recurrent exterior behavior is lost.
There is no fixed-period or interface filter in this construction.

For each excluded component the artifact stores a nonnegative integer
rank $P$ on **every** product vertex, satisfying

```math
P(v)>P(u)\qquad\text{on every product edge }u\longrightarrow v. \qquad\text{(3)}
```

A purported closed walk would strictly increase its rank and return to
its starting rank. Equation (3) is therefore a finite certificate for
an exclusion with no bound on temporal period. Different carry-labelled
edges with identical source, target, and overflow may be merged when
checking this inequality.

The component identifier below is its position in the sorted list of
positive nonconstant components for that base. The displayed pair is
the lexicographically first state, with each word in **radial order**.
The artifact supplies every state and edge, so these representatives
are identifiers rather than a replacement for a component definition.

| Base | Component | Representative | Bulk states / edges | Local width | Product vertices / edges | Maximum rank |
| ---: | ---: | --- | ---: | ---: | ---: | ---: |
| 3 | 1 | $(002,022)$ | 18 / 24 | 3 | 1,458 / 1,596 | 11 |
| 4 | 2 | $(003,003)$ | 24 / 42 | 2 | 1,296 / 1,764 | 14 |
| 4 | 5 | $(011,131)$ | 2 / 2 | 2 | 108 / 83 | 10 |
| 4 | 6 | $(021,132)$ | 3 / 3 | 1 | 24 / 18 | 3 |
| 4 | 7 | $(022,013)$ | 6 / 6 | 2 | 324 / 249 | 10 |
| 4 | 8 | $(022,232)$ | 6 / 6 | 2 | 324 / 249 | 10 |
| 4 | 9 | $(023,113)$ | 2 / 2 | 2 | 108 / 83 | 10 |
| 4 | 10 | $(031,022)$ | 2 / 2 | 2 | 108 / 83 | 10 |
| 4 | 11 | $(101,113)$ | 2 / 2 | 2 | 108 / 83 | 10 |
| 4 | 12 | $(123,012)$ | 3 / 3 | 1 | 24 / 18 | 3 |
| 4 | 13 | $(223,022)$ | 2 / 2 | 2 | 108 / 83 | 10 |
| 4 | 14 | $(230,131)$ | 2 / 2 | 2 | 108 / 83 | 10 |
| 5 | 2 | $(004,103)$ | 96 / 168 | 3 | 41,760 / 56,688 | 24 |
| 5 | 3 | $(022,242)$ | 18 / 30 | 4 | 43,038 / 53,514 | 29 |
| 6 | 6 | $(023,352)$ | 6 / 6 | 1 | 84 / 48 | 3 |
| 6 | 8 | $(145,014)$ | 6 / 6 | 1 | 84 / 48 | 3 |

All 16 product graphs are complete for their stated local problems.
The widths identify sufficient witnesses, not maximum allowed actual
boundary widths. No additional layer beyond the preceding experiment
was searched to obtain this theorem.

## 4. Alternating overflow: a compact local obstruction

Add a phase bit $\epsilon$ to the **complete**, unpruned exterior graph.
Keep an edge exactly when its overflow is $\delta=\epsilon$, and send
the phase to $1-\epsilon$. A path in this graph is precisely an allowed
local path with strictly alternating overflow labels.

For base three and width three this graph has 972 vertices and 756
distinct edges. Its longest-path rank has maximum seven. For base four
and width two the counts are 384 vertices and 294 edges, with maximum
rank eleven. Every edge increases the stored rank by at least one, so
the number of steps on a path is at most the maximum rank. Unlike the
component-product certificates, these graphs include transient exterior
states. The resulting finite-step bounds therefore apply directly to
all actual sufficiently long integers, not just to returning families.

The obstruction can also be seen through very small recurrent lifts.
In base three, a putative alternating closed walk has only four possible
phase/endpoint states. At width two its recurrent projection consists
of the unique two-edge cycle

```math
(\epsilon,X,Y)=(0,01_3,11_3)
\longrightarrow(1,12_3,21_3)
\longrightarrow(0,01_3,11_3),
```

both with incoming carry zero. Extending this cycle to width three
gives 18 candidate vertices and 18 projected edges, with no directed
cycle. In base four there are four recurrent phase/endpoint states;
their width-two extensions have 64 candidate vertices and 96 projected
edges, again with no directed cycle. These small recurrence reductions
explain why strict alternation fails; the full rank certificates also
bound its finite duration.

For example, eight of the excluded base-four bulk components force
alternation: the six two-state components and the two six-state
components in the table. They can never acquire finite boundaries of
any length. Their growth rate $1/2$ lies within the one-digit necessary
growth interval $`[1/3,2/3]`$, so a scalar mean-growth comparison alone
does not detect this obstruction.

## 5. Intermediate attempts and limits of the argument

The first attempted generalization was to interpret the earlier exact
interface DAGs as a uniform obstruction at every exterior width. That
does not follow. In base two their maximum ranks through widths one to
eight are $3,4,5,6,6,9,13,17$; they do not even provide a common observed
time bound. More fundamentally, extending a boundary adds arbitrary
digits before the periodic interface, so the old interface condition
need no longer hold at its previous position. No induction on those
filtered graphs was used.

The successful change was to inspect which bulk components disappear
**before interface filtering**. Such disappearance concerns only a
fixed number of true outside digits and therefore survives every later
boundary extension. The saved unrestricted graph frontiers identified
the components, but the new certificates rebuild separate pure exterior
graphs and verify each complete synchronized product directly.

Global mean-growth inequalities were also considered. They exclude the
all-overflow components, but allow the alternating base-four examples.
The larger base-four component represented by $(003,003)$ and the
base-five component represented by $(004,103)$ both have bulk cycles
of zero and unit mean growth, so their bulk mean intervals also overlap
the endpoint bounds. The full overflow language carries more information
than a scalar average. No claim that all surviving width-three
components fail a growth comparison is made.

The remaining 26 components are neither certified constructions nor
proved impossible. A wider unrestricted local projection might exclude
more components; a genuinely new local invariant or an exact surviving
boundary construction could also advance the problem. The present
result closes the boundary-width quantifier only for the listed 16.

### 5.1 Improved growth bounds from complete short-block graphs

The mean-growth approach did produce useful trajectory bounds, even
though it did not exclude every width-three component. The exact
necessary local-graph intervals and potential spans are:

| Base | Local width | Minimum mean | Maximum mean | Lower potential span | Upper potential span |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 3 | $1/2$ | $5/6$ | 1 | 5 |
| 2 | 5 | $1/2$ | $4/5$ | 1 | 5 |
| 3 | 3 | $6/11$ | $2/3$ | 16 | 3 |
| 3 | 4 | $5/9$ | $5/8$ | 13 | 11 |
| 4 | 2 | $1/3$ | $3/5$ | 2 | 7 |

These widths were already within the preceding completed exterior
exploration. The larger finite block can have a different sharp
interval from the one-digit endpoint graph; this does not contradict
the earlier statement that the endpoint interval is sharp **for that
one-digit graph**.

For discovery, exact rational minimum-cycle-mean dynamic programming
is applied to the recurrent exterior graph. Negating the overflow costs
recovers the maximum. If $D_j(v)$ is the minimum cost of a $j$-edge path
ending at $v$, with all vertices allowed as starting points at zero
cost, the computation uses

```math
\lambda_{\min}=\min_v\max_{0\le j<N}
       \frac{D_N(v)-D_j(v)}{N-j},
```

where $N$ is the graph's number of vertices. The subsequent certificate
does not depend on trusting this discovery calculation.

Write the discovered lower and upper rates in reduced form as $a/d$
and $A/D$. On the **complete unpruned** local graph, the generator finds
integer potentials satisfying

```math
d\delta-a+P_L(u)-P_L(v)\ge0,\qquad
A-D\delta+P_U(u)-P_U(v)\ge0. \qquad\text{(5)}
```

One construction initializes every potential to zero and relaxes
$P(v)\le P(u)+w(u,v)$ for the corresponding integer edge costs.
The saved arrays are then checked on every edge. A closed walk composed
of zero-reduced-cost edges is saved for each endpoint of the interval;
its exactly verified mean equals that endpoint. Consequently both
bounds are sharp for the stated necessary local graph. Such a witness
may still fail the digit constraints of an actual infinite trajectory.

For an arbitrary $t$-edge path, let $G_t$ be the number of overflows and
let $`K_L,K_U`$ be the spans of the two potentials. Telescoping (5) yields

```math
\frac{at-K_L}{d}\le G_t\le\frac{At+K_U}{D}. \qquad\text{(6)}
```

There is no initial recurrence assumption because the potential arrays
include every transient local vertex. Using the strongest rows gives

```math
\begin{array}{c|c|c|c}
b & \text{required starting length} & \text{lower bound on }G_t
  & \text{upper bound on }G_t\\\hline
2 &10 &(t-1)/2 &(4t+5)/5\\
3 &8 &(5t-13)/9 &(5t+11)/8\\
4 &4 &(t-2)/3 &(3t+7)/5
\end{array} \qquad\text{(7)}
```

A positive integer strictly increases under reverse-and-add, so any
infinite continuation eventually reaches each fixed length threshold.
Dividing (6) by $t$ and discarding the finite initial segment proves
(4). Zero is excluded because it is fixed. Finite local witnesses do
not prove equality for any actual trajectory.

For completeness, the scalar approach's failure on the two larger
excluded components is recorded with explicit bulk cycles: each has
one cycle consisting entirely of zero-overflow edges and another
consisting entirely of unit-overflow edges. These certify the bulk
mean interval $`[0,1]`$. Their presence cannot certify a boundary, and
their average interval does not detect the incompatibility of the
complete synchronized overflow language.

## 6. Independent verification and reproduction

The implementation is
[periodic_local_obstructions.py](../lychrelf/periodic_local_obstructions.py),
with a [certificate generator](../scripts/certify_periodic_local_obstructions.py)
and an [independent validator](../scripts/validate_periodic_local_obstructions.py).
The validator imports no package implementation. It enumerates cyclic
carry-bit words directly, reconstructs the complete width-three bulk
graphs, uses Tarjan SCCs in place of the generator's two-pass algorithm,
regenerates every exterior layer, and checks every strict rank inequality.

The independent audit covers:

- 184,819 complete bulk states, 374,336 bulk edges, and 4,752 cyclic sum
  words across bases two through seven;
- 13,465 exterior candidate states and 26,830 candidate edges;
- 89,064 product vertices and 114,690 strict product-rank inequalities;
- both full alternating-overflow graphs and their 1,050 rank inequalities.

The [certificate artifact](../results/periodic_local_obstructions.json.gz)
and [independent audit](../results/periodic_local_obstructions_validation.json)
preserve the exact local widths, full component definitions, graph ranks,
and distinction between local and total boundary widths. Four focused
tests compare lifts with complete enumeration, retain a surviving binary
component, detect the first-versus-second-digit distinction in base four,
and compare the alternation bounds with literal integer trajectories.
An independent conceptual review also checked the projection theorem and
the requirement that numeral length be at least $2m$.

The improved growth intervals have their own
[generator](../scripts/certify_short_block_growth.py),
[certificate](../results/short_block_growth.json.gz),
[independent validator](../scripts/validate_short_block_growth.py), and
[audit](../results/short_block_growth_validation.json). This validator
also imports no package implementation. It checks 22,384 inequalities
on complete local graphs, replays all 68 tight exterior-witness steps,
and verifies the 28 bulk-cycle steps documenting the failed scalar
component tests. The potentials and matching witness means independently
prove both endpoints, so the validator need not repeat the original
cycle-mean algorithm.

```bash
python3 scripts/certify_periodic_local_obstructions.py
python3 scripts/validate_periodic_local_obstructions.py
python3 -m unittest tests.test_periodic_local_obstructions -v
python3 scripts/certify_short_block_growth.py
python3 scripts/validate_short_block_growth.py
```

No new Lychrel base or decimal-existence conclusion follows from these
exclusions. The mathematical advance is an arbitrary-boundary obstruction
for explicitly classified nonconstant periodic mechanisms.
