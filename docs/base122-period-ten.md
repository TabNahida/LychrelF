# Completing the period-ten spatial graph

## 1. The gap is closed

The complete normalized base-122 temporal-period-ten carry graph has
176588 vertices and 180090 labelled edges. Exactly eight vertices are
live, and their eight internal edges form the stationary spatial cycle

    S=(199,109,129,116,43,133,113,126).

The largest dead spatial rank is 100. In the depth-four filter requiring
every temporal phase to have padding rank zero, 261 states remain. Their
largest remaining rank is 97, so an actual rank-zero L source of retained
width at least 204 cannot recover its first 102 radial pairs after ten
defined broad maps.

For an L source of padding rank r, a ten-map return through
`4(r+1)+101` radial pairs is impossible when the retained source width
supplies those pairs. Thus a hypothetical infinite broad orbit from any
finite seed cannot have a coordinatewise eventually ten-periodic radial
exterior. Combined with the frozen [spatial-normalization theorem](base122-spatial-normalization.md),
this now excludes every positive temporal period at most twelve.

The computation concerns necessary exterior carry paths. It does not
prove finite-center realizability of graph paths, termination of every
broad orbit, exclusion of larger periods or aperiodic exteriors, or a
new ordinary Lychrel number.

## 2. Imported exact map and normalization

For n retained base-122 digits, including leading zeros, put M=122^n
and let R_n reverse precisely those digits. The broad partial map is

    h=c+R_n(c)+1-M,
    Fhat(c,n)=(113M-1-h-R_n(h), n+1), domain 0<=h<M.

For a raw spatial row `(a,d,e,f,k)`, input pair sum x, and inward bits
A,D,E,F, its local column is

    u=x+a-122A, v=x+D-122d,
    low=u+v+e-122E, high=u+v+F-122f,
    y=242-low-k, next=(A,D,E,F,high),

with u,v,low,high all in 0,...,121. The frozen normalization sets
`r=k+e-f` and `Q=(a,d,e,r)`. Its involution tau swaps -1 with 122 and
fixes 0,...,121. Every legal column satisfies

    r_next=tau(242-r-y).

Given Q and (x,y), this determines the next normalized row and the
omitted source f uniquely, if a transition exists. All legal terminal
F values occur independently. The 1952 raw rows therefore reduce to
984 rows, with exactly 238632 reduced columns lifting to all 474336 raw
columns. The two broad roots both become Q=(1,1,0,9), code 83 under

    code(Q)=a+2d+4e+8(r+1).

The frozen theorem proves exact finite and infinite path lifting at
arbitrary spatial depth, including every exceptional inner column.
A finite oriented period-p strip has at most 2^p raw lifts, differing
only in terminal carry choices; an infinite oriented strip has a unique
lift. This package imports that proved quotient and preserves its bytes.
It does not replace its target-fiber argument by a statewise assertion
that an individual raw representative has the same remaining rank.

## 3. Complete cyclic-column construction

A period-ten spatial vertex is a tuple of ten normalized rows. An edge
consists of ten reduced columns whose symbols close temporally:

    x_0 -> x_1 -> ... -> x_9 -> x_0.

The root is `(83,...,83)`. Enumerating all 243 initial symbols and every
legal successive reduced column retains all temporal correlations.
No ancestry, image-language, padding-rank, or central-closure filter is
used while building this graph.

Cyclically rotate temporal phases and retain the least packed tuple.
Phase t occupies bits 10t,...,10t+9, so least means the least unsigned
100-bit integer. This differs from the tuple-lexicographic convention
of the frozen Python package, but is the same cyclic group quotient.
The least rotation offset is stored when there is a tie. Every edge
retains its complete ten-symbol word in its source orientation and its
target rotation. Phase t of the word occupies bits 8t,...,8t+7.

Rotation is an exact graph automorphism. Paths lift by rotating the next
edge to match the current orientation. A cycle may need up to ten repeats
to restore that orientation; existence of infinite paths and finite
remaining path lengths are preserved. When rotating the target by r,
its new phase t corresponds to old phase t+r, modulo ten. The prefix-mask
computation uses exactly this permutation.

The new C++ producer uses direct normalized columns and breadth-first
graph discovery. Its explicit cap is 10000000 discovered states, tested
after each complete source expansion. A cap exit has nonzero status and
never writes a purported complete artifact. The graph completed at
176588 states, well below that cap. No unfinished process was restarted.

The preceding normalized Python scout stopped at 100025 discovered and
95409 processed states under its 100000-state cap. That old record remains
unchanged and remains an honest incomplete computation. The present
result comes from a distinct fresh computation with a different engine;
its completion is established by exhausting the pending queue and by
independent reconstruction of the entire output relation.

## 4. The live cycle and finite return bounds

All 176588 vertices are root-reachable. Sink removal gives dead rank zero
at a sink and `1+max(successor ranks)` otherwise. Vertices retaining
infinite continuation are marked live. The independent checker instead
uses an iterative depth-first cycle/rank calculation. Python separately
checks every rank recurrence, the complete reachability set, and the
unique live cycle. These recurrences prove that no dead vertex reaches
a cycle or a live vertex.

There are exactly eight live vertices, all diagonal in their ten temporal
rows. Each has precisely one edge to a live vertex; those edges pass
through the root and emit S, identically at every temporal phase. Live
vertices may also have edges into dead regions. The maximum dead rank is

    D_10=100.

If a graph path has R>=h+101 edges, every vertex at depth j<=h is live:
a dead such vertex would have at least 101 further edges, exceeding
its rank. Hence the first h edges emit the first h symbols of S.

The frozen [padding-rank theorem](base122-padding-rank.md) proves that
all actual broad outputs lie in an exact finite-center image language L,
and that their alternating P,Q prefix rank is nonincreasing. Here
P=(199,109,129,116) and Q=242-P. For an L source of rank r, take
h=4(r+1). If the source agrees with its tenth defined image on the first
h+101 radial pairs, those actual ten maps project to a graph path of
that length. The forcing result yields r+1 initial padding blocks,
a contradiction. The width hypothesis `n>=2(h+101)` ensures all source
and intermediate spatial pairs exist.

For the sharper rank-zero statement, every one of the ten temporal phases
is rank zero. Starting with a mask of ten set bits, at spatial columns
zero through three retain precisely phases matching the corresponding P
symbol, and rotate the mask with the target tuple. Mask zero at depth
four means every phase fails to start with P. The complete saved layers
yield 261 selected vertices, all dead, with maximum remaining rank 97.
Therefore a return through

    R_10=4+97+1=102

pairs is impossible for an actual rank-zero L source of width at least
204. Full layers, including nonzero masks and collisions, are retained.

Finally, any hypothetical infinite orbit from a finite seed has a first
image in L with a finite rank bound r. Its widths grow without bound.
If its radial exterior were coordinatewise eventually ten-periodic, the
fixed radius 4(r+1)+101 would eventually be available and recur after ten
maps, contradicting the bound above. Different radii may have different
stabilization times; no uniform stabilization time is assumed.

## 5. Why period-five row repetition cannot replace period ten

A tempting shortcut is to assign a ten-row vertex the behavior of its
shortest repeated row tuple. That loses legal symmetry-breaking symbol
words. The complete graph separates primitive row periods as follows:

| Primitive row period | Vertices | Largest dead rank |
| ---: | ---: | ---: |
| 1 | 8 | no dead vertex |
| 2 | 2 | 0 |
| 5 | 1208 | 100 |
| 10 | 175370 | 90 |

The eight period-one states and 1208 primitive-period-five states are
exactly the doubled tuples from the frozen 1216-state period-five graph.
Their ranks need not agree with that graph: their ten-phase outgoing
symbols may have primitive period ten. The largest increase in a finite
rank is 87. A specific saved edge has a source whose rank is four in
the period-five graph and 91 in the period-ten graph; its target has
primitive row period ten and rank 90. Its ten-symbol label also has
primitive period ten. The certificate records that exact edge and all
1216 inherited state/rank correspondences, and the checker recomputes
them from the frozen certificate.

Thus the longer transients are not explained by simply repeating the
period-five computation. This is a checked obstruction to that proposed
shortcut, rather than a conjecture based on aggregate counts. It does
not assert that period ten is the last difficult temporal period.

## 6. The abstract radius is attained without claiming a finite center

The certificate stores a 101-edge path from the normalized root. After
its first four edges its prefix mask is zero and its remaining dead
rank is 97. The next 97 edges decrease rank by one at each step and end
at a sink. The independent checker follows every saved edge index,
checks the source/target connections, applies all mask rotations, and
verifies that termination is exactly at rank zero.

Consequently 102 is the least exclusion radius supplied by this particular
complete graph plus the depth-four rank-zero mask filter: it admits a
101-edge path. This is sharpness for the recorded necessary model only.
No image-language acceptance, central closure, actual ten-map finite
center, or ordinary reverse-and-add witness is inferred. More finite-center
information could improve the bound for realizable centers.

## 7. Complete binary evidence and independent reconstruction

The deterministic gzip artifact contains an 8574304-byte binary record:

1. Eight bytes `B122NT1\0`, followed by period, vertex count, edge count,
   and root index as four little-endian unsigned 32-bit integers.
2. Vertices sorted by packed normalized tuple. Each record contains a
   16-byte tuple and a 4-byte rank; `0xffffffff` denotes live.
3. Edges sorted by `(source,target,word,rotation)`. Their fields have
   sizes 4,4,16,4 bytes. There is no padding or trailer.

The independent C++ checker enumerates all sixteen Boolean inward-carry
choices for each raw row and symbol, tests the four literal digit
inequalities, normalizes accepted raw columns, and removes duplicate
terminal-F choices. It recovers the complete raw and reduced column
counts independently of the producer's division-based normalized
formulas. It then uses a stack traversal, descending symbols, iterative
temporal products, and a separately implemented rotation function.
Its rank calculation uses depth-first cycle detection instead of reverse
sink removal. Canonical serialization makes discovery order irrelevant.
The validator requires equality of **all uncompressed graph bytes**.

Python additionally parses the record independently, checks every
normalized local phase column (1800900 checks), canonical tuple,
rotation, rank recurrence, mask layer, witness edge, and inherited
period-five comparison. Source, proof, tests and frozen prerequisites
are hash-bound. The full binary artifact has separate compressed and
uncompressed digests; no summary-only graph certificate is used.

```sh
python3 -B scripts/certify_base122_period_ten.py
python3 -B scripts/validate_base122_period_ten.py
python3 -B -m unittest tests.test_base122_period_ten -v
```

The predecessor is `results/spatial_reset_checkpoint_verification.json`,
SHA-256 `eab7582a57cd3d67a8d9478443d307d19bf8fb244c279df3481cc3f0eaa849ac`.
All 3650 non-overview bindings are preserved. This package adds the
usual seven proof/source/certificate/report files plus two C++ engines
and one complete binary artifact. No frozen period-eleven/twelve result,
old capped graph, standalone paper, or overview is edited. These commands
run focused validation; they do not rerun the frozen repository suite.
