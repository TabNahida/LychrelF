# Alternating singleton and double binary pulse clusters

**English** · [简体中文](binary-mixed-pulse-languages.zh-CN.md) · [Topic index](topics.md)

## 1. A mixed-language theorem with arbitrary gaps

Group binary reverse-and-add steps into pairs whose first low digit is
even. The second step necessarily overflows. Write $A=01$ and $D=11$
for their overflow words. A $D$ pair contains one optional overflow.

**Theorem.** No infinite positive binary reverse-and-add trajectory can
eventually have the pair sequence

```math
D A^{k_0}D^2 A^{l_0}D A^{k_1}D^2 A^{l_1}\cdots,
\qquad k_i,l_i\ge1.\qquad\text{(1)}
```

All gaps may vary independently, be unbounded, and be nonperiodic.
There is no bound on the number of clusters. The theorem also excludes
returning families with stabilized exterior digits and this cluster
order, with any digit return period.

This excludes strictly alternating singleton and double clusters. It
does not exclude every mixed order of those two cluster types. In
particular, orders containing two successive singleton clusters remain
outside this theorem.

**Three-pulse corollary.** For every $k,l,m\ge0$, the periodically
repeated word

```math
D A^kD A^lD A^m\qquad\text{(2)}
```

is impossible. If all gaps are positive, the earlier
[isolated-pulse theorem](binary-multiple-extra-overflows.md) applies.
If exactly one gap is zero, cyclically rotate to a singleton and a
double cluster with positive gaps, and apply (1). If at least two gaps
are zero, either a $D^3$ run occurs or the word is all $D$; the existing
width-three identity $D^3=\varnothing$ excludes both cases.

Thus a remaining hypothetical periodic nonalternating binary overflow
word must have at least four optional overflows in its repeating pair
word. Its maximal $D$ runs must include both lengths one and two, and
their cyclic order cannot strictly alternate. The smallest remaining
run-order pattern is consequently $(1,1,2)$, up to rotation.

## 2. Exact local arithmetic and the phase distinction

At exterior width $w$, put $B=2^w$. A low/high state $(X,Y)$ has
$`0\le X<B`$, $`B/2\le Y<B`$, and even $X$ at pair boundaries.
Reversal $R_w$ retains exactly $w$ bits. Each individual step allows
either incoming high carry $`h\in\{0,1\}`$ and satisfies

```math
U=X+R_w(Y),\quad V=Y+R_w(X)+h,
```
```math
X'=U\bmod B,\quad \delta=[V\ge B],\quad
Y'=\lfloor V/2^\delta\rfloor.\qquad\text{(3)}
```

Every actual step with disjoint width-$`w`$ exterior blocks satisfies (3).
Allowing an arbitrary middle carry overapproximates actual behavior,
which is valid for an exclusion.

The unrestricted mixed relation is

```math
DA^+\ \cup\ D^2A^+,\qquad A^+=\bigcup_{j\ge1}A^j.
```

It permits either cluster type at every macro step. To describe (1),
retain a separate phase $`p\in\{0,1\}`$:

```math
p=0:\ DA^+\text{ to phase }1,\qquad
p=1:\ D^2A^+\text{ to phase }0.\qquad\text{(4)}
```

A macro edge represents the whole cluster and the positive ordinary gap
after it. Different edges can have different gap lengths. Phase labels
constrain cluster order; they do not constrain the temporal return period
of the numeral digits. Every directed macro cycle, including cycles
passing through both phases many times, is retained.

## 3. Why the infinite gap range has a finite exact computation

For a source state, first apply all allowed branches of $D$ or $D^2$.
Let the resulting set be $F$. Compute $C_0=A(F)$ and repeatedly enlarge

```math
C_{j+1}=C_j\cup A(C_j).\qquad\text{(5)}
```

At fixed width there are only $B^2/4$ even-low states. The increasing
sequence therefore stabilizes. Induction gives
$`C_j=\bigcup_{i=1}^{j+1}A^i(F)`$; once stable, closure under $A$
contains every later power as well. Its final value is exactly
$\bigcup_{i\ge1}A^i(F)$.

This evaluates every positive finite gap. It is not a search through
some maximum value of $k_i$ or $l_i$. Cycles during the $A$-reachability
calculation are handled by the same finite closure.

The producer saves each evaluated two-step relation once per layer,
rather than duplicating its arithmetic for every macro source. The
certificate includes the complete table of these pair relations and
every macro edge. The independent checker first recomputes every saved
pair relation from (3), then reconstructs each source's full reachability
closure and demands exactly the recorded macro edges. Missing table
entries, missing branches, truncated closures, and extra unused table
entries are rejected.

## 4. Complete recurrent lifting

The width-three seed contains all 32 states $(p,X,Y)$ with two phases,
$`X\in\{0,2,4,6\}`$, and $`Y\in\{4,5,6,7\}`$.
After computing (4), retain every vertex on any directed cycle.
Every retained width-$`w`$ state has all four candidate extensions

```math
\widetilde X=X+a2^w,\qquad \widetilde Y=2Y+z,
\qquad a,z\in\{0,1\}.\qquad\text{(6)}
```

For each candidate, the next layer computes the entire gap closure in
the full local state space. Intermediate $A$ and $D$ states are not
restricted to pulse candidates. Only the macro endpoints are restricted
to (6), after which the complete recurrent part is recomputed.

To see completeness, project a width-$`(w+1)`$ step to width $w$.
Equation (3) still holds, with projected high carry
$\widehat h=\lfloor(a+z+h)/2\rfloor$. A macro edge projects with
the same cluster type, the same phase change, and the same positive
gap. Every higher-width cycle projects to a closed walk, whose vertices
are cyclic. All of its extensions occur in (6), and full reachability
regenerates every edge. Induction therefore loses no possible cycle.

The following milestones come from the complete certificate:

| Width | Candidates | Macro edges | Cyclic vertices |
| ---: | ---: | ---: | ---: |
| 3 | 32 | 85 | 9 |
| 6 | 56 | 324 | 22 |
| 12 | 1,464 | 31,452 | 308 |
| 18 | 2,616 | 15,687 | 691 |
| 19 | 2,764 | 15,966 | 629 |
| 20 | 2,516 | 13,398 | 224 |
| 21 | 896 | 4,125 | 13 |
| 22 | 52 | 69 | 4 |
| 26 | 16 | 32 | 3 |
| 27 | 12 | 19 | 0 |

The last nonempty recurrent set is

```math
\{(0,6,50724863),
(1,33551222,57040894),
(1,33551222,57040895)\}.
```

At width 27 the recurrent graph is empty. If an actual trajectory had
tail (1), its strictly increasing values would eventually have at least
54 bits. Its cluster starts would then give an infinite path in the
finite full width-27 macro graph. Such a path must encounter a directed
cycle, which the complete lifting proof excludes. This proves (1).
A stabilized-exterior returning family would directly supply a local
closed walk, so it is excluded as well.

For completeness, the full two-phase width-27 space has $2^{53}$
vertices. Its acyclicity gives the coarse uniform bound $2^{53}-1$ on
the number of macro transitions in any such alternating-cluster segment
starting with at least 54 numeral digits. This bound is a consequence
of finiteness, not a practical estimate of the longest possible segment.

## 5. An intermediate necessary gap restriction

Before the width-27 exclusion, the width-six recurrent graph already
imposes a useful local restriction. It has twelve cyclic singleton
sources. For each one, independently compute

```math
DA^2A^*=\bigcup_{j\ge2}DA^j.
```

None of these paths returns to a target in the source's strongly
connected component at the next phase. The validator checks this
additional closure directly against the audited pair table.

An infinite path in a finite graph eventually stays in one strongly
connected component. Consequently a hypothetical trajectory with (1)
would eventually have **exactly one $A$ after every singleton cluster**.
The double-cluster gaps remain arbitrary at this stage.

This observation suggested specializing singleton gaps to one. That
specialization also reached an empty core at width 27 in the initial
probe. The final certificate keeps the full $A^+$ relation at both
phases throughout, so the theorem does not depend on assuming this
intermediate restriction or trusting a separate specialized search.

## 6. Failed generalization, resource limits, and controls

Dropping the phase distinction and using the unrestricted union does
not produce this exclusion. A separately audited union control retains
$5,12,24,42,75$ cyclic states at widths three through seven. In
particular, it preserves the known formal local cycle

```math
(2,111)\xrightarrow{D^2A^4}(6,98)
\xrightarrow{DA}(2,111).
```

That cycle is also consistent with alternating cluster types at width
seven. It is eliminated only after further lifting. It does not supply
an actual infinite trajectory, and the surviving unrestricted union
control does not assert that one exists. It shows why the width-seven
argument alone is insufficient and why the phase restriction must be
stated explicitly.

The first capped run allowed 20,000 distinct pair-source states per
layer. It completed widths three through eighteen, then hit that state
cap during width nineteen. Its partial layer was discarded. This run
alone was incomplete and supplied no exclusion.

A documented retry raised that cap to 100,000. Its actual maximum was
21,326 at width twenty, and it completed all layers through the empty
width 27. The saved capped probe's complete statistics match the
certified retry's prefix exactly. The retry used these limits per layer:

| Resource | Cap | Observed maximum in the theorem run |
| --- | ---: | ---: |
| Candidate states | 10,000 | 2,764 |
| Distinct evaluated pair-source states | 100,000 | 21,326 |
| Evaluated pair relations | 200,000 | 22,477 |
| Positive-closure queue visits | 5,000,000 | 458,182 |
| Macro edges | 200,000 | 31,452 |
| Wall time | 10 seconds | Every layer completed before the cap |

The overall width limit was 40. Time checks occur within pair expansion
and closure queues and before and after SCC processing. A cap returns
`cap_incomplete`, records an unexpanded frontier, and saves no partial
layer as a proof. A nonempty width limit has its own distinct status.
Tests force every resource cap, including a deterministic mocked clock,
and verify that none reports an exclusion.

Recurrent vertex counts are not monotone: for example they fall to 294
at width thirteen, then rise to 403 and 557. No monotone-count heuristic
or extrapolation is used. The proof uses the complete empty layer and
the cycle-preserving lift.

The purely alternating $A^+$ control retains $2,3,3,3,3$ cyclic states
at widths three through seven. Another control retains the isolated
$S_7=(122,95)$ return, which needs four ordinary pairs; this catches a
mistaken replacement of full gap closure by powers only through three.

## 7. Independent audit and reproduction

Across the 25 theorem layers, the certificate contains 21,564 candidate
vertices, 194,395 macro edges, and 154,713 pair relations. The independent
audit performs 3,222,984 closure visits. It imports neither the package
transition implementation nor the producer's SCC algorithm.

Pair arithmetic is reconstructed by fixed-width bit reversal. A stack
search recomputes the producer's queue-based reachability. The SCC
partition is verified by forward and reverse reachability within every
claimed component, plus a strict rank increase across every intercomponent
edge. Those checks prove the partition without trusting the decomposition
routine. Every cyclic vertex, not just a macro fixed point, is retained.

```bash
python3 scripts/certify_binary_mixed_pulses.py
python3 scripts/validate_binary_mixed_pulses.py
python3 -m unittest tests.test_binary_mixed_pulses
```

The five tests cover the full independent certificate, every resource
cap, genuine alternating and unrestricted-union controls, a gap requiring
more than three ordinary pairs, and rejection of corrupted pair branches,
macro edges, recurrent sets, and condensation ranks.

The proof is a parameterized language exclusion: no upper bound is placed
on the gaps, the number of clusters, or the temporal digit period. It is
not a proof that every binary overflow word eventually alternates, and
it has no direct implication for decimal Lychrel existence.
