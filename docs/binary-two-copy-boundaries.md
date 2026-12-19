# Binary growth-twelve returns: complete temporal exclusions

## 1. Theorem and consequence

**No binary family with stabilized exterior digits has a return with
total length growth $g=12$ and temporal period $p\in\{16,18,20,22\}$.**
Exterior digit stabilization means that, in every recurring phase, each
fixed number of leading and trailing digits eventually becomes independent
of the growing family parameter. Fixed finite boundaries followed by
growing periodic words satisfy this condition. There is no restriction on
the exterior boundary widths, the interior word periods, the center, or
additional inner growing regions.

The theorem follows from 26 complete radial graphs, all acyclic. These
graphs impose the digit and carry equations for the entire temporal
period. They allow every possible center carry. Thus a center cannot
rescue any of the excluded outer structures.

| Temporal period | Growth | Overflow necklaces | Quotient states | Distinct target edges | Maximum compatible exterior width |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 12 | 10 | 23,043 | 20,789 | 7 |
| 18 | 12 | 10 | 113,274 | 108,490 | 11 |
| 20 | 12 | 5 | 29,914 | 26,658 | 8 |
| 22 | 12 | 1 | 546,893 | 576,061 | 20 |
| **Total** | | **26** | **713,124** | **731,998** | |

The finite statement is stronger than a family exclusion. For each row,
a $p$-step binary trajectory of total growth 12 cannot simultaneously
preserve its first and last $m$ digits when $m$ exceeds the last column,
provided every numeral in the trajectory has at least $2m$ digits.
The center need not return. The length qualification keeps the two outer
blocks disjoint and is automatic in a growing family.

For balanced nonconstant outer words of period dividing three, adding
$s$ copies on each side gives $g=6s$. The previously proved bounds are

$$
2\left\lceil\frac{15s}{4}\right\rceil\le p\le12s-2,
\qquad p\text{ even}.                                         \tag{1}
$$

For $s=2$, (1) leaves exactly the four periods in the table. Together with
the [one-copy exclusions](binary-fixed-temporal-boundaries.md), the result
therefore proves that any such nonconstant return must add **at least
three copies per side**. The next unexamined three-copy targets have
$g=18$ and $p=24,26,28,30,32,34$. No exclusion for those cases is claimed.

## 2. Exact radial state retained from the earlier theorem

All temporal indices $t$ are taken modulo $p$. At radial depth $j$, write
$a_t(j),z_t(j)$ for the low and high digits, both indexed inward from
their respective exterior ends. Let $c_t(j)$ enter the low column from
outside, and let $d_t(j)$ leave the high column toward outside. The
overflow word is $\delta_t\in\{0,1\}$.

The complete column equations are

$$
\begin{aligned}
a_{t+1}(j)&=a_t(j)+z_t(j)+c_t(j)-2c_t(j+1),\\
h_t(j)&=a_t(j)+z_t(j)+d_t(j+1)-2d_t(j),\\
z_{t+1}(j+\delta_t)&=h_t(j).
\end{aligned}                                                    \tag{2}
$$

Every displayed digit and carry is a bit. An overflow inserts the new
leading digit one. The radial state is $(c,d,k)$, with one bit per
temporal phase in each vector. The memory $k_t$ stores the already
prescribed next-phase high digit $z_{t+1}(j)$ when $\delta_t=1$; set it
to zero otherwise. At the outside boundary,

$$
(c,d,k)=(0,\delta,\delta),\qquad z_t(0)=1\text{ for all }t.       \tag{3}
$$

Applying (2) to one full temporal cycle produces a radial successor
$(c',d',k')$. The exact necessity, completeness, canonical initialization,
and fixed-width semantics are derived in the
[earlier temporal-boundary proof](binary-fixed-temporal-boundaries.md).
No interior period-three assumption enters this radial system.

All masks use bit $t$ for temporal phase $t$. Displayed overflow strings
are in increasing temporal order, which differs from printing the mask
as an ordinary binary numeral.

## 3. Deferring independent carry choices

The earlier enumerator branched on each inward high carry immediately.
At an overflowing phase, that choice changes the **next radial state**,
but it does not change the next temporal high digit: that digit has
already been fixed by $k_t$. Repeating a temporal subtree for both carry
choices wastes work, particularly when the digit cycle later fails to
close.

Put $s=a_t+z_t$, $q=d'_t$, and $u=s-2d_t$. The high output is $h=u+q$.
At an overflowing phase, the complete possibilities are:

| $u$ | Allowed $q$ | Resulting $h$ | Effect on next-state masks |
| ---: | --- | --- | --- |
| $-1$ | 1 | 0 | Fix $d'_t=1,k'_t=0$ |
| 0 | 0 or 1 | $q$ | One free bit shared by $d'_t,k'_t$ |
| 1 | 0 | 1 | Fix $d'_t=0,k'_t=1$ |
| $-2$ or 2 | none | invalid | Reject this digit path |

The next temporal high digit is $k_t$ in all allowed overflowing cases.
At a nonoverflowing phase, keep the ordinary choices $h\in\{0,1\}$,
which determine that next high digit.

The new enumerator traverses complete temporal digit cycles while saving
the free overflowing positions in a mask $F$. Only after the temporal
cycle closes does it enumerate every subset $U\subseteq F$ and produce

$$
(c',\ d'_{\rm fixed}\mathbin{\mathrm{or}}U,
       k'_{\rm fixed}\mathbin{\mathrm{or}}U).                  \tag{4}
$$

This is an exact reordering of independent choices, not a restriction or
heuristic. Every choice appears once for its digit path. Tests compare
all labelled outputs against the previous enumerator on all 714 states
of the earlier certified graphs, including the alternating positive
control. The full graph used for exclusion then merges edges having
the same target, since digit labels are existentially quantified in the
necessary radial problem.

## 4. Safe use of repeated overflow words

The binary endpoint rules force $p$ to be even. One temporal parity class
must overflow at every step, because a last digit one makes the leading
raw sum two. Choose the remaining $g-p/2$ overflow positions in the other
parity class, then identify words under cyclic temporal rotation. This
gives respectively 10, 10, 5, and 1 necklaces for the four target periods.

An overflow word with a smaller period does **not** imply that the digit
and carry trajectories have that smaller temporal period. Replacing the
requested $p$ by the overflow word's least period would be invalid.

Instead, let $G_\delta$ be the finite group of temporal rotations that
leave the entire requested overflow word unchanged. Simultaneously
rotate all three masks of a radial state. Equations (2)--(3) are invariant
under this action, and the initial-state set is invariant. We choose the
lexicographically least mask triple in each orbit.

For each canonical representative, enumerate its full successors and
canonicalize their targets. This defines the exact rotation quotient.
Every full radial path projects to a quotient path. Conversely, any
quotient edge can be lifted from any representative of its source orbit
by rotating the chosen full edge. Inductively every quotient path lifts;
no consistency condition is lost between successive radial layers.
Therefore a quotient cycle is possible exactly when the original finite
graph has an infinite path. Acyclicity is preserved in both directions.

Only four requested necklaces have a nontrivial stabilizer: two period-16
words have rotation-group sizes 2 and 4, one period-18 word has size 3,
and one period-20 word has size 2. Every other graph uses the identity
rotation alone. In particular, the large period-22 graph is unquotiented.

## 5. Complete certificates and finite depth bounds

The [compressed certificate](../results/binary_two_copy_boundaries.json.gz)
saves every canonical reachable state, every distinct target edge, every
initial state, and a rank. Its compact row format is

```text
[low_carry_mask, high_carry_mask, shift_memory_mask, longest_depth, target_indices]
```

Canonical initialization contributes the first radial digit pair and
has depth one. Every subsequent radial edge contributes one more pair.
For all 731,998 edges, the independent validator verifies

$$
R(\text{target})>R(\text{source}).                             \tag{5}
$$

It also recomputes the longest distance from the initial set using the
strict ordering and checks equality with every saved rank. Thus the
maximum ranks in Section 1 are exact for the formal exterior problem.
They need not be attainable by complete integer trajectories, because a
compatible center has not been supplied.

The complete overflow-word depth table is:

| Period | Overflow word | Rotation-group size | Maximum width |
| ---: | --- | ---: | ---: |
| 16 | `0101010111111111` | 1 | 2 |
| 16 | `0101011101111111` | 1 | 2 |
| 16 | `0101011111011111` | 1 | 4 |
| 16 | `0101011111110111` | 1 | 2 |
| 16 | `0101110101111111` | 1 | 2 |
| 16 | `0101110111011111` | 1 | 7 |
| 16 | `0101110111110111` | 1 | 4 |
| 16 | `0101111101011111` | 2 | 6 |
| 16 | `0101111101110111` | 1 | 3 |
| 16 | `0111011101110111` | 4 | 6 |
| 18 | `010101010101111111` | 1 | 2 |
| 18 | `010101010111011111` | 1 | 11 |
| 18 | `010101010111110111` | 1 | 5 |
| 18 | `010101011101011111` | 1 | 4 |
| 18 | `010101011101110111` | 1 | 3 |
| 18 | `010101011111010111` | 1 | 5 |
| 18 | `010101110101011111` | 1 | 5 |
| 18 | `010101110101110111` | 1 | 3 |
| 18 | `010101110111010111` | 1 | 3 |
| 18 | `010111010111010111` | 3 | 4 |
| 20 | `01010101010101011111` | 1 | 5 |
| 20 | `01010101010101110111` | 1 | 3 |
| 20 | `01010101010111010111` | 1 | 4 |
| 20 | `01010101011101010111` | 1 | 6 |
| 20 | `01010101110101010111` | 2 | 8 |
| 22 | `0101010101010101010111` | 1 | 20 |

A stabilized-exterior family produces paths of every finite radial
length: choose a sufficiently large family member after fixing that
length. It need not choose the same carry path for different members.
The uniform finite depth bounds contradict these arbitrarily long paths,
proving the theorem without an exterior-width limit.

## 6. Independent reconstruction

The [generator](../scripts/certify_binary_two_copy_boundaries.py) uses
the deferred-carry implementation in
[binary_temporal_quotient.py](../lychrelf/binary_temporal_quotient.py).
The [validator](../scripts/validate_binary_two_copy_boundaries.py)
imports no package implementation. It uses a different temporal state:
the consecutive low bits $(a_t,a_{t+1})$. The low-column parity equation
forces

$$
z_t=a_t\mathbin{\mathrm{xor}}a_{t+1}
        \mathbin{\mathrm{xor}}c_t.                            \tag{6}
$$

Choosing $a_{t+2}$ then fixes $z_{t+1}$. The validator substitutes these
digits in the high equations, records every admissible high carry, and
closes the temporal low-bit-pair cycle. Only then does it expand the full
Cartesian product of recorded carry choices. This independently
regenerates every radial successor.

For each graph it also verifies the complete rotation stabilizer,
canonical representatives, exact initialization, complete reachability,
every outgoing target, and every strict rank. Overflow-word coverage is
checked independently by enumerating all $2^p$ binary words and testing
both possible compulsory parity classes, rather than choosing optional
positions as the generator does.

The [validation report](../results/binary_two_copy_boundary_validation.json)
records 713,124 state checks, 731,998 target-edge checks and strict rank
checks, and 13,710 quotient initial states. The genuine alternating
control `0101` remains cyclic: its quotient has eight states, six edges,
and the known self-loop at $(c,d,k)=(10,5,10)$.

Four [focused tests](../tests/test_binary_temporal_quotient.py) compare the
old and new complete labelled transitions, compare a rotation quotient
with the previously saved full graph, reject a corrupted rank certificate
and retain an explicit capped frontier, and check the aggregate carry
identities below on all earlier labelled edges.

## 7. Explicit caps and the two initially incomplete probes

The first exploratory run used a nominal 50,000-state cap and a 15-second
time cap per graph. Caps were checked between complete source expansions,
so a final successor batch could exceed the state cap. Two outcomes were
incomplete:

| Period and overflow word | Discovered | Expanded | Unexpanded |
| --- | ---: | ---: | ---: |
| 18, `010101010111011111` | 50,203 | 25,974 | 24,229 |
| 22, `0101010101010101010111` | 51,373 | 22,439 | 28,934 |

No exclusion was inferred from either frontier. Explicit retries at
1,000,000 states and 20 seconds completed them with 103,875 and 546,893
states. The durable certificate then reran **all** 26 requested graphs
with 1,000,000 states and 30 seconds per graph. Every graph closed within
both caps; the largest took approximately five seconds in this run.
There is no radial-depth cutoff in any completed graph.

The original output is preserved in
[binary_two_copy_initial_probe.log](../results/binary_two_copy_initial_probe.log).
The [exploration record](../results/binary_two_copy_exploration.json)
also retains the exact prototype source, cap semantics, retry summaries,
and the separate small-period survey below. The complete certificate and
independent validator, rather than those initial summaries, support the
promoted theorem.

## 8. Evidence toward an all-period question, and a failed scalar rank

After the four target groups closed, a separate exploratory survey tested
every even $p\le14$ and every $p/2<g\le p$. It used a 100,000-state,
five-second cap per graph. All 50 overflow necklaces were reported
complete and acyclic:

| Period | Necklaces across all excess growths | Total quotient states | Largest depth |
| ---: | ---: | ---: | ---: |
| 2 | 1 | 3 | 2 |
| 4 | 2 | 51 | 5 |
| 6 | 3 | 52 | 4 |
| 8 | 5 | 410 | 6 |
| 10 | 7 | 1,338 | 10 |
| 12 | 13 | 8,472 | 13 |
| 14 | 19 | 45,508 | 19 |

These rows are preserved in
[binary_temporal_small_survey.jsonl](../results/binary_temporal_small_survey.jsonl).
Their full graphs were not archived or independently promoted in this
checkpoint. They are exploratory evidence, not additional certified
theorems. In particular, neither this survey nor the growth-12 theorem
proves the following possible generalization:

> **Open question.** Must every binary return with stabilized exterior
> digits have exactly the minimum growth $g=p/2$?

A useful exact aggregate relation can be derived, but it does not yet
give a rank. Define the counts at radial depth $j$ by

$$
A_j=\sum_t a_t(j),\quad Z_j=\sum_t z_t(j),\quad
C_j=\sum_t c_t(j),\quad D_j=\sum_t d_t(j),\quad K_j=\sum_t k_t(j).
$$

Summing the first equation in (2) over the temporal cycle cancels the
low digits and gives

$$
2C_{j+1}=C_j+Z_j.                                             \tag{7}
$$

The high outputs sum to $Z_j-K_j+K_{j+1}$, because overflowing outputs
move to the next radial layer. Summing their arithmetic equation gives

$$
D_{j+1}-K_{j+1}=2D_j-K_j-A_j.
$$

Thus, for $E_j=D_j-K_j$,

$$
\boxed{E_{j+1}=2E_j+K_j-A_j,\qquad E_0=0,\qquad
E_1=g-p/2.}                                                   \tag{8}
$$

The last equality uses canonical initialization and the alternating
endpoint low digits. Excess growth therefore creates a nonzero aggregate
carry discrepancy immediately. However, it need not grow monotonically.
In the previously certified period-eight graph with overflow `01011111`,
the following are genuine reachable edges, with masks written as integers:

| Source $(c,d,k)$ | Target $(c,d,k)$ | Low mask | High mask | $E\to E'$ |
| --- | --- | ---: | ---: | --- |
| $(83,207,224)$ | $(83,205,16)$ | 31 | 195 | $3\to4$ |
| $(154,67,128)$ | $(138,71,168)$ | 226 | 9 | $2\to1$ |

These edges are archived in the exploration record and checked through
the earlier complete certificate. Consequently neither $E$ nor $-E$
is a universal increasing rank. Simply observing $E_1>0$ cannot prove
that all excess-growth graphs are acyclic.

On any hypothetical infinite radial path, $E_j$ is bounded because the
period is fixed. Dividing (8) by $2^{j+1}$ and telescoping yields the exact
necessary condition

$$
\sum_{j\ge0}\frac{K_j-A_j}{2^{j+1}}=0.                         \tag{9}
$$

The series converges absolutely. Its first term is positive for excess
growth, but later terms can be negative. No contradiction follows without
an additional structural inequality. Equations (7)--(9) and the explicit
nonmonotone edges preserve this failed route for future invariant work.

## 9. Reproduction and remaining scope

```bash
python3 scripts/certify_binary_two_copy_boundaries.py
python3 scripts/validate_binary_two_copy_boundaries.py
python3 -m unittest tests.test_binary_temporal_quotient -v
```

The [compact summary](../results/binary_two_copy_boundary_summary.json)
contains all per-graph counts, bounds, rotations, caps, and timings.
Source hashes and the compressed certificate hash are recorded in the
durable artifacts. No new positive periodic interface was found. The
completed result excludes all four two-copy target periods at arbitrary
boundary width; the all-period question and three-copy targets remain
open.
