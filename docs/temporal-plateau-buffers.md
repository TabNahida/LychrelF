# A three-phase radial buffer gives unbounded finite plateaus in base six

## 1. Result and distinction from a stationary ray

In base six the compressed last-digit-one core plateau has arbitrarily
long finite continuations. Three periodic radial sum patterns, each of
spatial period 24, cycle under the actual plateau map while losing at
most 2, 2, and 3 protected opposite pairs respectively. Every initial
prefix of 7r protected pairs therefore guarantees at least 3r maps,
for every positive integer r. The center is arbitrary and finite,
including empty centers, both parities, and leading zeros.

The frozen [stationary-buffer theorem](stationary-plateau-buffers.md)
excluded a stationary radial ray in base six. The complete new two-phase
carry graph is also acyclic. The three-phase construction shows why
these exclusions do not imply a uniform bound on finite plateaus.

A larger requested duration requires a larger initial finite word.
This theorem does not prove an infinite trajectory for one finite seed,
a normalized core cycle, or an ordinary Lychrel number. The temporal
period describes the protected radial pattern, not an exact finite-word
return: the word grows and its protected prefix shrinks.

## 2. Map, radial sums, and the three patterns

For a width-m word V, retain its width and define

```text
H=V+R_m(V)+1,
P(V)=H+R_m(H), at width m+1, provided H<6^m.
```

This is the physical compression of one successful raw core map that
keeps last digit one, as proved in [One-digit plateaus](one-digit-plateaus.md).
Let s_i be the sum of opposite input digits at depth i from the exterior.
Such sums range from 0 through 10, rather than just the individual
digit range 0 through 5.

The three spatially periodic rays are repetitions of:

```text
S0 = 1,0,9,3,0,1,5,6,6,7,7,9,10,9,6,7,10,10,6,3,3,4,2,6
S1 = 3,4,2,3,2,3,8,6,3,6,8,7,8,8,5,6,9,10,6,3,3,4,2,6
S2 = 2,5,7,5,5,6,1,7,4,4,2,5,5,2,1,2,5,8,6,3,3,4,2,6.
```

Write C_j(K) for all finite words with at least K disjoint opposite
pairs whose first K sums agree with S_j. The exact implications are

```text
V in C0(K) => P(V) defined and in C1(max(0,K-2)),
V in C1(K) => P(V) defined and in C2(max(0,K-2)),
V in C2(K) => P(V) defined and in C0(max(0,K-3)),       (1)
```

for K>=1. A requirement of zero pairs is vacuous and does not by itself
guarantee another map.

Existence in (1) is independent of any formal infinite path. The outer
sums of the three patterns are 1,3,2, all at most 6-2=4. The top column
of V+R_m(V)+1 is therefore at most 5 even if it receives carry one.
Thus the first addition cannot overflow its width. This works already
with one pair and an empty center.

Every specified prefix is realizable as a finite word. For each sum s,
choose low digit min(s,5) and high digit max(0,s-5), and put any finite
word between the two flanks. This gives a canonical realization used
for the integer controls; the theorem permits every legal split.

## 3. The five-coordinate relation retains every carry choice

Use the frozen exact necessary transducer with state `(c,d,e,f,k)`.
The first two coordinates are low incoming and high outgoing carries
of the nongrowing incremented addition Z1. The next two belong to the
growing reverse-add F0, and k is its pending high digit. Both initial
states are retained:

```text
(1,0,0,0,0), (1,0,0,1,1).
```

For input opposite sum s, enumerate both inward high carry bits d',f'
and solve

```text
c',u = divmod(s+c,6),
v = s+d'-6*d,              require 0<=v<6,
t = u+v,
e',a = divmod(t+e,6),
z = t+f'-6*f,              require 0<=z<6.
```

Emit a+k and move to `(c',d',e',f',z)`. Pairing the low output with the
pending high digit, rather than z, accounts for the extra output digit.
Every actual map induces a path on this relation for all its disjoint
input pairs. A finite center can rule out additional paths; none are
removed without proof.

For each temporal phase j, attach the radial position modulo 24, force
the input S_j at that position, and enumerate every reachable edge.
The expected output is S_(j+1), with temporal indices modulo three.
Edges giving a different output are retained and labeled incorrect.

## 4. A bounded continuation after any incorrect output

The complete phase graphs have the following sizes:

| Temporal phase | Vertices | Edges | Incorrect edges | Vertices reachable after an incorrect edge | Maximum further pairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 to 1 | 96 | 96 | 50 | 50 | 1 |
| 1 to 2 | 96 | 96 | 50 | 50 | 1 |
| 2 to 0 | 96 | 96 | 53 | 53 | 2 |

The vertices reachable after an incorrect edge form an acyclic graph.
The certificate stores the exact longest remaining path length h(q)
for every such vertex. The independent validator checks the whole
reachable set and every edge, and verifies

```text
h(q)=max({0} union {1+h(q') : q -> q'}).              (2)
```

Ranks strictly decrease along every edge. This certifies both finiteness
and the stated maxima, without trusting the producer's graph traversal.
The full phase graph itself contains correct cycles; no acyclicity of
the entire phase graph is claimed.

Suppose an actual map reads K input pairs and produces an incorrect
output at zero-based depth i. There are K-i-1 more pairs to read.
If L is one plus the maximum in the table, (2) implies

```text
K-i-1 <= L-1, hence i >= K-L.
```

All depths less than max(0,K-L) must therefore be correct. This proves
the prefix part of (1). The maximum possible ambiguity extends one
pair farther in temporal phase two, so replacing all three losses by
two is unsupported by these necessary graphs.

This proof covers every finite center. An input with K disjoint pairs
has width at least 2K; the output has width at least 2K+1. The guaranteed
output pairs are consequently disjoint, including when the original
center was empty. We use the overapproximate carry graph to restrict
outputs of additions already proved to exist. We do not infer a valid
finite center from an arbitrary accepting infinite path.

## 5. Induction and an explicit duration bound

Let L=(2,2,3). After a successful map in phase j, reduce the protected
count by L_j and advance j modulo three. As long as the current count
is positive, the outer-sum argument guarantees another map. Each complete
three-map cycle consumes seven protected pairs. In particular K=7r
suffices for 3r actual maps, starting in any phase.

A slightly sharper exact count supplied by this loss accounting is:
write K-1=7a+t with 0<=t<7. Starting in phase j, the guaranteed number is

```text
3a+1+[t>=L_j]+[t>=L_j+L_(j+1)].                      (3)
```

Square brackets denote indicators. This counts the last map even when
its output has no protected pair left. It is a lower bound on the true
lifetime, not an assertion that the next map fails.

For any requested finite duration T, choose r with 3r>=T and construct
a canonical 7r-pair word, with any center. Equation (1) then proves T
successive maps. For any fixed number h of required predecessors, choose
r with 3r>=h+T and take the state after h actual maps. It has h genuine
plateau predecessors and at least T further maps. No fixed history depth
therefore restores a width-independent duration bound in base six.

Canonical phase-zero words with one central zero provide these controls:

| Initial pairs K | Initial compressed width | Successful maps before plateau exit |
| ---: | ---: | ---: |
| 24 | 49 | 116 |
| 48 | 97 | 209 |
| 72 | 145 | 296 |
| 96 | 193 | 401 |
| 120 | 241 | 500 |

Each exit is independently checked by the exact next Z1 overflow.
These finite lifetimes are not extrapolated. They also illustrate why
the protected-prefix lower bound need not predict the actual exit time.

## 6. Complete two-phase obstruction

To test a formal radial ray returning after p maps, compose p copies
of the five-coordinate transducer at each radial depth. A product state
contains one carry state per temporal phase. Enumerate all 2^p initial
terminal-carry choices. Feed an input sum through each copy in turn and
retain the edge only when the final output equals the original input.
An edge records all p intermediate radial sums.

Every actual temporal-period-p radial ray supplies a path on this
necessary graph, regardless of its radial periodicity. The copies
retain their independent inward carry choices and pending high digits;
no finite-center compatibility is assumed to exclude a path.

For b=6,p=2 the complete reachable graph has 13 vertices and 9 edges.
Every edge ends at a vertex with no outgoing edge. Hence no two-edge
path, and certainly no infinite path, exists. There is no formal
two-phase radial ray in this precise sense. More locally, two defined
actual P maps cannot preserve both first radial sums of an input with
at least two disjoint pairs.

This is a necessary-language obstruction, not an assertion that no
long plateau can change its radial pattern with time. Together with
the frozen one-phase exclusion, it motivates the three-phase search.
The certificate's temporal search cap remains 100000 states; the
period-two graph is complete far below that cap.

## 7. Discovery diagnostics and their limits

The complete three-copy discovery graph had 9236 states, 9946 edges,
and 244 cyclic vertices. A shortest loop through one chosen initial
state had 24 spatial edges and yielded the three displayed patterns.
The chosen initial F terminal carries were 0,1,1. A formal correct loop
alone would not prove finite-buffer robustness. The decisive positive
certificates are the three complete unrestricted-output phase graphs
in Section 4, including every incorrect output and its continuation.
No minimality claim about spatial period 24 is needed.

Separate exploratory graph enumeration gave:

| Temporal period | Outcome | States | Recorded edges | Cyclic vertices |
| ---: | --- | ---: | ---: | ---: |
| 2 | complete | 13 | 9 | 0 |
| 3 | complete | 9236 | 9946 | 244 |
| 4 | complete diagnostic | 665 | 649 | 0 |
| 5 | complete diagnostic | 697 | 665 | 0 |
| 6 | state cap, incomplete | 100000 | 99937 | not determined |

The period-four and period-five outcomes are discovery diagnostics,
not dependencies of the saved theorem. Period six reached the unchanged
100000-state cap; its partial graph provides no no-cycle conclusion.
The diagnostic mode prints these results without overwriting the proof
artifacts. Its incomplete status is explicit and tested.

## 8. Independent validation and preservation

The independent validator imports no new producer arithmetic. It uses
the frozen column checker, which enumerates all four carry bits and
solves for the four legal digits. It reconstructs every composed
period-two edge and every phase-graph edge, checks full reachability,
verifies all continuation ranks, and replays actual integer additions.

Finite controls exercise K=1 through 49 in all three phases using the
canonical split and every center of width zero, one, or two. Further
controls enumerate every legal boundary split for K<=3 and the same
complete center range, including K=1,2 when some output conditions are
vacuous. Multiple actual seeds are replayed for the complete guaranteed
duration, followed by the separately scoped lifetime controls above.
These checks test finite centers and width handling; the unrestricted
quantifier follows from Sections 2 through 5.

Mutation tests reject an omitted period-two edge, an omitted incorrect
phase edge, a changed output, an understated continuation rank, an
insufficient prefix loss, and false infinite-seed or diagnostic-proof
claims. The closed duration formula is compared with literal cyclic
loss accounting, and a deliberately tiny graph budget must report
incompleteness.

```sh
python3 scripts/certify_temporal_plateau_buffers.py
python3 scripts/validate_temporal_plateau_buffers.py
python3 -m unittest tests.test_temporal_plateau_buffers -v
# Separate discovery diagnostics; does not modify the proof artifacts:
python3 scripts/certify_temporal_plateau_buffers.py --diagnostics
```

Artifacts:
[certificate](../results/temporal_plateau_buffers_certificate.json.gz),
[independent validation](../results/temporal_plateau_buffers_validation.json),
[implementation](../lychrelf/temporal_plateau_buffers.py).
All 1040 non-overview bindings of the frozen even-core checkpoint remain
unchanged. Its SHA-256 is
`f0aba0f28fafe3c203de7f72b7cd9360e683ca54aa65e53a78fcb56862ec18e5`.
Only new files are introduced by this package; full repository regression
and checkpoint assembly are handled separately.
