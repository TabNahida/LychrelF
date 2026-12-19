# An exact occupancy atlas for the boundary-free odd pulse tail

## Result and scope

The specific three-A/D sufficient interval from the
[logarithmic-transient theorem](odd-pulse-logarithmic-transient.md) is
not encountered before extinction by every qualifying tail. Base 1455
is an explicit counterexample to that proposed encounter statement.
This does not contradict the sufficient theorem or uniform extinction:
the tail dies by a different short mechanism.

There is a more inclusive exact description. Before the first outer
boundary contact, the scalar tail has a nonzero residue and one of
three occupancies. Four explicit inequalities determine its next
occupancy. The resulting three-state transition table describes all
boundary-free extinction mechanisms, including an exact finite atlas
of every first excursion of any specified length. Reference arithmetic
must still determine which inequality words actually occur. No eventual
encounter, universal excursion-length bound, third reset, or ordinary
Lychrel assertion follows from this table.

## 1. The gap in the two-symbol alphabet

Keep the notation of the [scalar projection](odd-pulse-scalar-projection.md):
b=2m+1, the outer row reads C or C+m, and its scalar values share a
residue q modulo m before a boundary. The inner first carries are
(a,d*) and its reference target is strictly interior, 1<=r'<=2m-1.
Then

    C=(r'-a-D)/2+b*d*,  D=(r'-a) modulo two.

The integer (r'-a-D)/2 is floor((r'-a)/2), which lies between zero
and m-1. Consequently C belongs to one of two disjoint bands:

    low:  0 <= C <= m-1,
    high: 2m+1 <= C <= 3m.                           (1)

No constant in the intervening gap is possible. This restriction is
stronger than merely requiring both output symbols to be legal digits.

For 1<=q<=m-1, denote the three occupancies by

    L={q}, U={q+m}, F={q,q+m}.                       (2)

The initial pulse has q=(m-1)/2 and occupancy L, so q is nonzero for
the present m>=27. We next prove that zero residue cannot occur before
an outer boundary hit.

## 2. Exactly four first-boundary thresholds

From L the two differences before endpoint exchange are
C-q and C-q+m; from U they are C-q-m and C-q. Legal differences lie
in [-1,2m+1]. The values -1 and 2m+1 exchange to the exceptional
normalized endpoints b and -1; the ordinary boundary targets are
zero and 2m.

Given (1) and 1<=q<=m-1, at least one boundary target is produced,
for every nonempty occupancy, exactly at these four values:

    low band:  C=q-1 or C=q,
    high band: C=q+2m or C=q+2m+1.                  (3)

At the low thresholds the shared difference C-q is respectively -1
or zero. At the high thresholds it is respectively 2m or 2m+1.
Thus each threshold is a genuine boundary hit for L and U separately,
not just for their union. The exact scalar first-hit theorem lifts
these hits to raw carry paths.

There are no other boundary cases. Differences involving a further
shift by m cannot reach a boundary in either legal band, except for
values already listed in (3); direct substitution checks this for
both source levels. Also q'=(C-q) modulo m could be zero only if
C=q or C=q+2m in the bands (1). Both are first-boundary thresholds.
Induction therefore proves

    1 <= q_t <= m-1                                 (4)

throughout every nonempty boundary-free pulse prefix. In particular,
the interior singleton {m}, which would have zero residue, is never
reached in that prefix. This assertion does not apply after a boundary.

## 3. The complete occupancy transition table

Away from (3), assign one of four labels:

| Label | Band | Exact inequality |
| --- | --- | --- |
| a | low | C<=q-2 |
| b | low | C>=q+1 |
| c | high | C<=q+2m-1 |
| d | high | C>=q+2m+2 |

The next residue is always (C-q) modulo m and remains in [1,m-1]
whenever the next frontier is nonempty. The complete transition table is:

| Source | a | b | c | d |
| --- | --- | --- | --- | --- |
| F | L | F | F | U |
| L | L | F | U | empty |
| U | empty | L | F | U |

Here empty means that every scalar difference lies outside [-1,b].
No first carry can restore a path: the imported scalar projection is
exact through first contact or extinction.

For a proof, let h be zero for a lower source and one for an upper
source. Write C-q=q'+k*m with 1<=q'<=m-1. A choice f in {0,1}
produces candidate level k+f-h. Only levels zero and one are interior.
The four labels have k=-1,0,1,2 respectively. Taking the allowable
levels for each source gives every entry in the table. The margins in
(3) exclude the exceptional endpoint differences before this level
calculation is used.

Two immediate consequences clarify extinction:

* F cannot die in one column. A final column must start from L or U.
* L dies exactly on d, and U dies exactly on a. Thus extinction is an
  occupancy mismatch with the extreme part of the opposite alphabet
  band, rather than necessarily a run of three equal reference modes.

Complementation sends C to 3m-C, q to m-q, L to U, and U to L.
It exchanges a with d and b with c, fixing F and empty. Both the
inequality partition and the table have this exact symmetry.

## 4. A complete short atlas, with its precise limitation

Consider a word starting in F, ending in empty, and having no
intermediate visit to F or empty. Call this a first excursion from F.
This definition concerns occupancy, not the reference carry class.
There is no one-column first excursion. The complete lists through
length four are:

| Length | First-excursion words |
| ---: | --- |
| 2 | ad, da |
| 3 | aad, aca, dbd, dda |
| 4 | aaad, aaca, acbd, acda, dbad, dbca, ddbd, ddda |

There are sixteen length-five words, saved in the machine-readable
analysis. More generally the number of first-excursion words of length
n>=2 is exactly 2^(n-1). The first letter has two choices, a to L or
d to U. At either singleton, exactly two letters continue within the
singleton pair: a,c from L and b,d from U. The last letter that kills
is forced, d from L and a from U. Multiplying these choices proves
the count and supplies a complete enumeration for any fixed length.

The table also covers trajectories beginning at the original singleton
seed, and arbitrary returns to F before a final excursion. It is a
complete finite-state description of the inequality language, not a
finite list of every possible extinction word. In particular, repeated
a can keep L alive indefinitely in the abstract table, and repeated d
can keep U alive. Arithmetic restrictions on the actual reference are
still required to rule out such realizable survivor itineraries.

## 5. The three-A/D encounter fails in a qualifying control

The frozen base-1455 control is stationary-positive, has root period
972 and critical phases 310 and 796, and satisfies v2(b+5)=2. Its
actual root-prefix calculation reaches the certified pulse seed.
In relative phases it has m=727, J=484, and extinction at phase 18.

Among its nonempty even phases, the only equal-carry reference is the
A state at phase ten, with r=689 and frontier {333,1060}. The only
containing discrepancy in the three-A theorem is s=15. Its proposed
four A references would be

    689, 76, 1302, -1150,

which fail the required interval [1,726]. Every other nonempty even
phase has unequal reference carries. Thus neither the exact A
criterion nor its D complement can apply anywhere before extinction.
This checks the full criterion, not only its simpler sufficient interval.

The actual terminal mechanism starts at phase fifteen:

| Phase | Reference class | Scalar values | q | C | Occupancy / label |
| ---: | --- | --- | ---: | ---: | --- |
| 15 | D | 137,864 | 137 | 1672 | F / d |
| 16 | C | 808 | 81 | 1746 | U / d |
| 17 | A | 938 | 211 | 143 | U / a |
| 18 | A | empty | — | — | empty |

This is the three-column word dda. It empties before J with no
three-A/D encounter. The proposed universal encounter statement is
therefore false for the exact incoming-superset tails being studied.
The earlier conditional three-A/D theorem remains valid.

A second independently replayed example is the proved prime-power
member k=5, b=8959620229406447. Its final excursion is acda from
phase 79 to extinction at phase 83. The complete check tests every
nonempty even phase and every discrepancy whose two proposed source
values contain the current scalar frontier. For a singleton there
are two such discrepancies; both are checked. No A/D hit occurs.
This large case uses the local seed, with root membership supplied by
the prime-power theorem; its enormous complete root word is not replayed.

## 6. Coverage of archived controls

The analysis reclassifies the 26 archived prime-power tails and 19
older certified controls. Base 887 appears in both sets, giving 45
records and 44 distinct bases. Their 14,679 archived columns agree
with the occupancy table, including every source and target residue.
This is a reclassification of existing evidence, not a repeated large
range scan.

The exact three-A/D criterion occurs in only three of the 26 family
records (k=1,9,29), and four of the 19 small controls
(b=887,2295,4911,6015). After the overlap is removed, it covers six
of 44 distinct bases. A criterion hit can imply an upper bound later
than the actual extinction when the supplied source is a subset; the
analysis checks applicability at every nonempty phase, not only three
columns before the final empty layer.

Every archived tail has a terminal excursion of length two through
five. Thirteen distinct terminal words occur. For example ad occurs
in eleven records, aaad in nine, da in seven, and dbd in five. These
counts include the base-887 overlap and are finite statistics. No
universal five-column bound after the last visit to F is asserted.

The base-1455 and k=5 counterexamples receive fresh complete two-row
raw replay using the independent sum/difference column implementation,
covering 2,664 raw-stack occurrences. Every scalar layer is compared,
and canonical raw-state digests are stored. The other archived traces
retain their earlier independent validation; this analysis does not
pretend to replay all of those raw paths again.

Six focused tests check the transition partition against independent
scalar arithmetic over bounded small parameters, retain all four raw
boundary types, verify complement symmetry and excursion counts,
reject a word with premature extinction, and repeat both selected
raw counterexample checks. The algebra above proves the unbounded
transition table; those finite checks validate its implementation.

## 7. Remaining arithmetic problem and reproduction

The residue and occupancy are exact sufficient state variables before
boundary contact. The remaining problem is to relate the four label
inequalities to the qualifying stationary reference and its accumulated
integer discrepancy. Bounds on that discrepancy can restrict which
labels are possible; they do not by themselves force a lethal word.
An explanation of the observed extinction mechanisms must allow the
other fatal words in the table. A separate sufficient proof could still
force a qualifying reference to visit the three-A/D region by J, whether
or not its tail has already died. The counterexamples here only refute
necessary encounter while the tail is nonempty; they do not rule out
that later-reference-visit strategy.

```sh
python3 -B scripts/analyze_odd_pulse_extinction_atlas.py
python3 -B -m unittest tests.test_odd_pulse_extinction_atlas -v
```

The analysis binds the archived traces, scalar/transient prerequisites,
its own producer, and the independent raw-column implementation by
SHA-256. Earlier checkpoint files are unchanged. The arithmetic,
finite observations, counterexample to necessary pre-extinction encounter,
and unresolved uniform assertion remain separate.
