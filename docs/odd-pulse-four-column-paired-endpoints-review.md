# Independent review of four column paired avoidance and endpoints

## Verdict and verification

The [paired endpoint proof](odd-pulse-four-column-paired-endpoints.md)
passes independent review. The endpoint exclusion, small-component
classification, infinite avoiding family, and exact histogram defect
are valid at the hashes below. No source correction is requested.

The integrating parent read the proof and companion, checked the general
arguments, and reproduced its graph, dyadic table, and three selected
family controls through read-only functions. Every returned object agrees
with the saved report. This covers 139 endpoints, 66 atoms, 116 edges,
twenty dyadic entries, and 1900 complete coset residues. All five report
source hashes match. No historical graph, raw scan, or old suite was run.

## Geometry and denominator exclusion

Substitution m=(N-9)/4 gives the four listed finite intervals, with
the A shift (N-1)/2. For S>=1 all lower corrections are positive
and all upper corrections negative, proving containment in the closed
limiting F4 region. The direction of containment used for avoidance
is therefore correct.

Pullback of a dyadic endpoint by three or five and forward multiplication
by four produce denominators dividing 15*2^d. Unit coordinates modulo
N have reduced denominator N. Coprimality with thirty excludes every
endpoint, including zero and one. This fact does not supply an N-independent
clearance; the source correctly retains that distinction.

The two small strongly connected components force the affine return
16z-3. Its only periodic point is z=1/5, with companion 4/5; both
are excluded endpoints. Thus their graph cycles have no interior periodic
realization. The main component, however, does contain the two displayed
interior antipodal witnesses. Their arithmetic qualifications are not
inferred from the graph alone.

## Infinite family and its boundary entry

The frozen arithmetic argument applies to h=25u with gcd(u,30)=1.
The extra exclusion of three makes 183 a unit: ord_61(4)=30, so
61|(4^h+1) would require h=15 modulo thirty, contrary to this
restriction. The exact order certificate at 61 was checked.

For the family z=183/N, all but one of the twenty dyadic entries
are strictly outside the closed hole, with margin 313/1048576.
The remaining entry equals 7/64 before the perturbation and is moved
strictly below that lower endpoint. Treating it as a positive-clearance
entry would be wrong; the source uses the correct direction. The
error bound below 2^-35 and the no-wrap inequality cover the whole
first half-period, including every r>=11. Antipodality covers the
other half.

The missing membership 3/5 outside K follows from the frozen bounded-
quotient proof. The analogous 183 exclusion has quotient at most31,
nonzero remainder at most22906, and excludes j>=8; the remaining
small powers cannot equal either signed residue. Thus neither the
same-orbit equality nor the critical starting point is recovered.

The bin [3/64,4/64) contains exactly two 549K points, at r=2 and
r=8, and zero 915K points. The r=8 margin is 17/65536, larger
than the perturbation; the r=2 point is just below the upper endpoint.
The other entries and their complements are excluded by the displayed
table. This proves the histogram difference uniformly, rather than
only in the three selected examples. The paired carry identity alone
does not imply equal histograms.

The family is a counterexample to a relaxed cover argument, not to
the actual same-orbit theorem or to raw pulse extinction. Its finite
F4 avoidance follows from containment even as S varies over the
allowed local-theorem range.

## Reviewed hashes

| Source | SHA-256 |
| --- | --- |
| docs/odd-pulse-four-column-paired-endpoints.md | 8303631cca9f25a07195ca5d32d7ed8da51104ecbda366831adccc7742e5d01b |
| scripts/odd-pulse-four-column-paired-controls.py | ffabe82500ed9ef56a9ecc18dc27109ee455e997e75b03c9001710d8e48189c0 |
| results/odd-pulse-four-column-paired-controls.json | f428eca5d6762aa5b5957e1032f92b90d386d90f8a4daadb20cf717ba5763d2a |

The examined package and frozen baseline remain unchanged.
