# Temporal periods through nine in the base-122 broad center map

## 1. Results and exact scope

For each temporal period p=1,...,9, the complete exterior carry graph has
only one live spatial component: an eight-edge cycle emitting the same
radial word at every temporal phase,

    P=(199,109,129,116), Q=242-P=(43,133,113,126), S=P Q.

Every infinite path from an exterior root is exactly S repeated. No other
vertex can reach any cycle. The graph uses both broad branches, with no
image-language or finite-center acceptance filter.

This necessary-interface classification has two consequences for actual
finite centers in the frozen exact image language L:

* A rank-zero source cannot recover its first R_p radial pairs after p
  defined broad maps when its retained width is at least 2 R_p. The radii
  for p=1,...,9 are (4,4,4,4,30,13,9,6,8).
* A source of padding rank r cannot recover its first
  4(r+1)+D_p+1 pairs after p defined maps when its width supplies those
  pairs. Here D_p is the maximum dead spatial rank in the table below.

Consequently an infinite broad orbit from **any finite seed**, if one
exists, cannot have a coordinatewise eventually p-periodic radial exterior
for any p<=9. The quantifiers are: for each fixed R, all sufficiently late
states at times t and t+p have the same first R radial pairs. Different
R may have different stabilization times. No common stabilization time
is assumed.

These results exclude periodic exteriors of the stated periods. They do
not prove broad termination, exclude aperiodic exteriors or larger periods,
or establish an ordinary Lychrel number. The finite bounds need not be
sharp for realizable finite centers.

## 2. Frozen maps and padding facts

Retain n base-122 digits, including zeros and width zero. Write M=122^n
and let R_n reverse exactly those digits. The broad partial map is

    h=c+R_n(c)+1-M,
    Fhat(c,n)=(113 M-1-h-R_n(h),n+1), domain 0<=h<M.

Each successful map increases retained width by one. A radial pair is
the sum of opposite digits and belongs to 0,...,242. Literal exterior
digit splits are not prescribed by a radial word.

Let J complement retained digits and U(C)=P[J(C)]. The frozen
[padding-rank theorem](base122-padding-rank.md) proves:

    nu(C)=max{r: C=U^r(D)},
    0<=nu(C)<=floor(width(C)/8),
    nu(Fhat(C))<=nu(C) for C in L,
    every actual Fhat output belongs to L.

Rank is equivalently the number of initial alternating four-pair blocks
P,Q,P,Q,... . For width at least eight, nu(C)=0 means that the first four
pairs are not P. These are all-width statements with actual central
closure, including the width-seven boundary; this package does not replace
those premises with an exterior recognizer.

## 3. Raw columns and periodic carry graph

A forward row is q=(a,d,e,f,k), where the first four entries are Boolean
and 0<=k<122. Given a source radial sum x and inward bits A,D,E,F, set

    u=x+a-122 A, v=x+D-122 d,
    low=u+v+e-122 E, high=u+v+F-122 f.

A column is legal exactly when u,v,low,high are all in 0,...,121. The
complemented output is y=242-low-k and the next row is
(A,D,E,F,high). All outputs are in 0,...,242. The broad exterior rows are

    (1,1,0,0,9), (1,1,0,1,10).

Pack a row as a+2d+4e+8f+16k, so these roots have codes 147 and 171.
For period p, a spatial vertex consists of p rows. Enumerate every first
symbol x_0 in 0,...,242 and every legal chain of p columns satisfying

    x_0 -> x_1 -> ... -> x_(p-1) -> x_0.

Every legal chain contributes an edge with its input phase word
(x_0,...,x_(p-1)) and tuple of next rows. All 2^p choices of exterior
branches are roots. Graph exploration continues until every discovered
vertex is processed. This is finite because the row state space is finite.
The completed computations cover p<=9 only; cap exits are not accepted.

An actual p-map trajectory whose initial and final states agree on their
first R pairs gives a length-R graph path. Take the actual carries in
all p rows and the actual intermediate radial words. If the source width
is at least 2R, all later widths also supply those input pairs. Thus no
middle-column assumption is needed. The converse is never used: a graph
path need not admit any finite center or belong to L.

## 4. Exact cyclic quotient, phases, and complete evidence

Rotate a tuple by rho_r(q)_t=q_(t+r mod p). This is an automorphism of
the graph: rotate both its carry rows and phase word. Canonical tuples
are the least packed tuple among all p rotations, using 11 bits per row
and phase zero in the least significant bits. An edge is generated from
a canonical source; its phase word remains in that source orientation.
If its raw target becomes canonical under rho_r, store the least such r.

The quotient preserves paths in both directions. A path projects
immediately. Conversely, for any representative of a quotient source,
rotate a representative edge to start at that source, and then continue
from its rotated target. This lifts each successive edge. Stabilizers
cause no obstruction: more than one label may represent the same orbit,
and every labelled edge is retained. Therefore the quotient has an
arbitrarily long continuation from a vertex if and only if the full graph
does, and their finite maximum remaining path lengths agree.

For phase-sensitive lifting, if original phase zero currently has index
offset in canonical coordinates, an edge emits its symbol at that index;
a target rotation r changes offset to offset-r modulo p. A mask of
matching phases transforms by exactly the same permutation: the bit at
new phase t is the old bit at t+r. Omitting these rotations would corrupt
the four-column rank-zero filter.

The deterministic gzip artifact stores **every** root, vertex, rank and
labelled edge. It is not merely a digest or the surviving cycle. The
uncompressed bytes concatenate nine graph records. Each record contains:

1. Eight bytes `B122PI1\0`, then p, vertex count, edge count and root count
   as four little-endian unsigned 32-bit integers.
2. Root vertex indices as unsigned 32-bit integers, in branch-mask order
   0,...,2^p-1, retaining quotient duplicates.
3. Vertices sorted by packed tuple; each is a 16-byte little-endian tuple
   and a 32-bit rank, with `0xffffffff` denoting live.
4. Edges sorted by (source,target,phase word,rotation); fields are 4,4,16,4
   bytes respectively. Phase words use eight bits per symbol, phase zero
   least significant. There is no padding or trailer.

The producer computes forced low carries by division and remainder and
finds ranks by sink removal. The separate C++ checker enumerates all 16
Boolean inward-carry choices and tests the four digit inequalities. It
reconstructs rotations from decoded rows, visits roots and symbols in
reverse order, and computes live status and ranks with depth-first cycle
detection. Both write the same canonical format; the validator requires
complete byte equality. Their path enumeration uses the same defining
cyclic-column construction, but no producer functions or tables are
imported by the validator. Python independently parses the saved bytes,
checks every local edge, every canonical tuple and root, graph reachability,
rank recurrences, the live cycle, and each complete mask layer. Canonical
byte equality against a fresh checker establishes completeness beyond
those local consistency checks.

## 5. Completed graph classification and finite forcing

| p | Quotient vertices | Labelled edges | Maximum dead rank D_p | Rank-zero depth-four states | Largest remaining rank d_p | R_p |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 16 | 16 | 0 | 0 | -1 | 4 |
| 2 | 32 | 48 | 1 | 0 | -1 | 4 |
| 3 | 112 | 144 | 3 | 0 | -1 | 4 |
| 4 | 164 | 288 | 1 | 0 | -1 | 4 |
| 5 | 37232 | 37424 | 29 | 568 | 25 | 30 |
| 6 | 33352 | 34240 | 12 | 2064 | 8 | 13 |
| 7 | 20960 | 21824 | 8 | 1088 | 4 | 9 |
| 8 | 34396 | 37760 | 5 | 4288 | 1 | 6 |
| 9 | 179392 | 186368 | 7 | 18048 | 3 | 8 |

For every row, there are exactly eight live vertices and eight edges
between live vertices. The only live root has all p phases narrow
(branch mask 2^p-1). Every live vertex is diagonal: its p rows agree.
Following live edges from that root emits S, identically in every phase,
and returns after eight columns. Dead vertices have no path into this
cycle. Each sink has rank zero; each other dead vertex has rank one plus
the maximum successor rank. These exact recurrences prove the finite
path bounds without relying on a graph summary alone.

Here is a forcing lemma useful beyond rank zero. For h>=1, any graph
path of length R>=h+D_p+1 has its first h edges entirely in the live
graph. If a vertex at depth j<=h were dead, its suffix would have
R-j>=D_p+1 edges, exceeding its rank. Its source root is therefore the
unique live root, and its first h phase symbols equal the first h symbols
of S repeated.

If an actual L source has rank r, put h=4(r+1). A return of the first
R=4(r+1)+D_p+1 pairs, at width at least 2R, would force r+1 alternating
P,Q blocks in that source. Its rank would be at least r+1, a
contradiction. This proof needs only the initial source rank; it does not
assume constant rank through the p maps. A uniform bound nu(source)<=r
also suffices, using this same radius.

## 6. Sharper rank-zero finite returns

For an actual source in L of rank zero, forward invariance and rank
nonincrease give rank zero in every temporal phase. With at least four
pairs, every phase therefore differs from P somewhere among its first
four symbols.

Start each root with mask 2^p-1. At column j=0,1,2,3, intersect the mask
with the phases whose edge input symbol equals P_j, then apply the edge's
target rotation to the mask as in Section 4. Retain **all** resulting
(state,mask) configurations at each layer, including collisions and
nonzero masks. At depth four choose precisely mask zero. The complete
layer sizes before this final choice are

    (2,3,4,6,576,2078,1108,4324,18108), p=1,...,9.

The selected states and their ranks appear in the table. They are all
dead. Define d_p=-1 for an empty selected layer and otherwise its maximum
rank. A length-R return path through that layer can use at most d_p
further edges after its first four. Therefore

    R_p=max(4,5+d_p)

is impossible. When d_p=-1, already four columns are impossible. When
d_p>=0, R_p-4=d_p+1 exceeds every remaining rank. The source-width
hypothesis n>=2R_p handles all source and intermediate pair availability;
it does not assume finite closure of any retained mask state.

## 7. Excluding periodic radial limits of arbitrary finite-seed orbits

Suppose an infinite broad orbit starts from a finite seed of width n_0.
Its first image C_1 lies in L and has finite padding rank
r=nu(C_1)<=floor((n_0+1)/8). Every later rank is at most r. Fix p<=9 and
R=4(r+1)+D_p+1. The increasing widths eventually exceed 2R.

If the radial exterior were coordinatewise eventually p-periodic, there
would be T_R such that the first R pairs of C_t and C_(t+p) agreed for
every t>=T_R. Choose such a t after the width threshold and after time
one. The resulting actual p-map segment contradicts Section 5, since its
initial rank is at most r. Thus no such limit exists. This argument also
excludes a radial sequence converging coordinatewise to a period-p cycle
in the product of finite discrete alphabets, because convergence there
means eventual equality on each finite prefix. Period dividing p is
included automatically.

No compactness converse, infinite-center realization, uniform convergence
time, or bounded initial width is required. The existence of an infinite
broad orbit itself remains unresolved by this argument.

## 8. Scouts, failed extensions, and why the quotient was introduced

Unquotiented scouts completed periods 1,...,8 with vertex and edge counts
respectively

    16,48,304,576,186096,199680,146624,274432.

Each had equal vertex and edge counts, the same eight live vertices, and
maximum dead ranks (0,1,3,1,29,12,8,5). These exploratory counts motivated
the quotient and are not independent premises of the certificate. The
formal evidence is the complete reconstructed quotient in Section 5.

The following explicitly capped scouts all exited with status 3 and
supply no classification for the indicated unfinished graphs:

| Graph | Period | State cap | Discovered states | Edges | Processed states |
| --- | ---: | ---: | ---: | ---: | ---: |
| Full | 9 | 1000000 | 1000320 | 999808 | 791377 |
| Full | 10 | 1000000 | 1000960 | 999936 | 318441 |
| Rotation quotient | 10 | 1000000 | 1000060 | 1064512 | 730207 |
| Rotation quotient | 11 | 1000000 | 1001064 | 1010176 | 805215 |
| Rotation quotient | 10 | 5000000 | 5000816 | 5244224 | 4223848 |

The cap is tested before expanding the next source, so a final expansion
may overshoot the state cap. Period nine was resolved by the exact
rotation quotient. Neither the incomplete period-ten/eleven searches nor
the repeating observed cycle justify an all-period theorem. No capped
run is resumed by the reproduction commands below.

## 9. Reproduction and frozen preservation

```sh
python3 -B scripts/certify_base122_periodic_interfaces.py
python3 -B scripts/validate_base122_periodic_interfaces.py
python3 -B -m unittest tests.test_base122_periodic_interfaces -v
```

The predecessor is `results/realization_checkpoint_verification.json`,
SHA-256 `2e2033642ad66f331ac90f3a52cf64696772d9a07ff640628d9373270e5234aa`.
All 3480 non-overview bindings are checked unchanged. New source, tests,
proof text and exact frozen mathematical prerequisites are bound in the
certificate. Complete graph bytes are separately bound in compressed and
uncompressed form. The new validator imports no new producer arithmetic.
The package is a reproducible computer-assisted proof, not a proof-assistant
formalization. It does not rerun the old complete census or old full suite.
