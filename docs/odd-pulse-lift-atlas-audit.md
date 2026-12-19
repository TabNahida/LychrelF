# Proof audit of the lifted memory, occupancy atlas, and root obstruction

## Mathematical scope

The new [lifted-memory note](odd-pulse-lifted-memory.md) and
[occupancy atlas](odd-pulse-extinction-atlas.md) were checked against the
frozen raw-column equations and scalar first-hit theorem. The
[root-orbit obstruction](odd-pulse-root-orbit-obstruction.md) was checked
against the modular carry classification and its elementary power
certificates. The following audit records the decisive checks and the
limits of the computational evidence. It is not a proof-assistant
formalization and does not establish uniform extinction.

## 1. Lifted memory through exceptional edges

The identity `rho+rho'=C+beta*m+(2m+2)z`, with `z=E-f`, gives

    s'=-s+2epsilon+4z,
    h'=2K+2beta-h+4z

when `2rho=2r+s+h*m` and `C-(r+r')=mK+epsilon`. The coefficient 4z
must appear in both coordinates: one term accounts for 4mz and the other
for 4z after doubling the raw normalized equation. Dropping either term
would fail on the actual exceptional edges in the controls.

Both coordinates start odd and remain odd. Different paths can acquire
different s, but their s values remain in a common class modulo four.
The bound `|s|<=6t-11` follows from a per-column increase of at most six,
not from assuming exceptional branches are absent. At even phase,
`s-2d=-1 mod4`; at odd phase, `s=3-2c mod4`. The latter uses the reference
identity that the next first low carry equals the current high carry.

The row-count proof correctly permits three normalized coordinates for
a fixed s: the closed legal interval is `[-1,2m+1]`, slightly wider than
2m. Its width is nevertheless less than 3m for the stated m>=27, and
coordinates for fixed s are spaced by m. There are `3t-5` possible s
values, four first-carry pairs, and two low second carries, giving
`24(3t-5)`. Overcounting a row represented by multiple annotations is
safe. The sixteen-row theorem from the prior checkpoint remains
restricted to the boundary-free prefix.

For the early A interval, `|s|<=m/16` and
`21m/32<=r<=43m/64` force h to be -1 or 1 even when the source is allowed
the entire normalized range `[-1,2m+1]`. The excluded values obey
`h<=-3 => rho<=-51m/64<-1` and
`h>=3 => rho>=17m/8>2m+1` for m>=35. Applying the earlier sufficient
criterion separately to each allowed s then empties their union. The
proof does not assume one shared s after an endpoint. It also does not
prove a qualifying reference visits that interval by the stated time.

The explicit four-cycle in the formal limiting model is valid after
substituting the four rational reference values and height sets. It
only disproves a claim about arbitrary limiting symbolic itineraries.
The omitted finite-base constants and root membership prevent treating
it as a finite-base Lychrel construction.

## 2. Complete raw replay with annotations

The new checker `scripts/validate_odd_pulse_memory_lift.py` imports no
lifted-memory producer arithmetic. It advances the full two-row raw seed
with the frozen independent sum/difference column solver and annotates
each raw stack with every reached memory integer. It checks the exact
lift, its height update, residue modulo four, and the row-count bound
at every layer. The reference is reconstructed from signed modular
coordinates. All old terminal statuses and phases must agree.

The union comprises 184 distinct controls: the 141 previously selected
range controls, the 26 prime-family controls, and the 19 older qualifying
controls, with overlaps removed. The replay covers 19,267 processed
columns and 314,276 raw-stack occurrences. It retains 482 exceptional
raw edges; these are edge occurrences in the explored frontiers, not
a count of complete trajectories. The largest base has 1090 bits.

In these controls each raw stack has one memory tag; up to three
memories coexist in a layer. Neither fact is asserted universally.
The largest observed normalized frontier is 48, illustrating why the
sixteen-row bound cannot be used after boundaries. The report saves
layer memory sets and canonical digests of the complete tagged raw
frontiers. Root-to-seed reachability and full-range replay are explicitly
not claimed by this new validation.

## 3. Occupancy and boundary thresholds

The atlas uses the actual alphabet restriction
`C in [0,m-1] union [2m+1,3m]`. With nonzero residue q, its four boundary
thresholds are `q-1,q,q+2m,q+2m+1`. The difference C-q is available from
either singleton occupancy, so a boundary event at a listed threshold
cannot be removed by choosing only L or only U. Conversely, checking
the additional shifts by m yields no further boundary threshold in
either allowed band.

A residue-zero target would require C=q or C=q+2m, already a boundary
hit. Thus the nonzero-residue assertion is sound for a boundary-free
pulse prefix. It is not a claim for arbitrary raw frontiers.

Away from those thresholds, the quotient in `C-q=q'+k*m` is -1,0,1,2
for labels a,b,c,d. Applying `h'=k+beta-h` to both possible levels
reproduces all twelve table entries. This also verifies the complement
symmetry. A first excursion from F has two choices for its first
letter, two singleton-preserving choices at each intermediate step,
and a unique final killing letter. Its count is therefore `2^(n-1)`
for length n>=2. There is no length bound in this counting argument.

The recorded base-1455 counterexample is substantive: it checks the
full three-A/D condition at every nonempty eligible phase, not only the
smaller robust interval. The `dda` terminal excursion is covered by the
new atlas. The k=5 example likewise uses `acda`. These examples refute
mandatory encounter before extinction, while leaving open a proof by
reference visits occurring after an already empty tail.

## 4. Actual root membership cannot be omitted

For the explicit modulus N=821*1004425969, both displayed multiplicative
orders follow from `g^o=1` and the proper-prime-quotient checks. The factors
of o are small certified primes; primality of either CRT modulus is not
needed. The order modulo N is their least common multiple. Direct
exponentiation verifies its half power is -1.

If `g^e=3 modN`, the two power characters require e to be odd and even
respectively. This is a genuine CRT incompatibility. The powers of 5
and 3/5 on the second CRT modulus exclude both from H. Because -1 is in
H, positivity of the actual Q root follows from the frozen criterion,
and absence of 3/5 excludes both critical coordinates from that root.

The separate critical orbit starts at `w_A=-3/4`. It contains the opposite
critical coordinate once, halfway around its length-L unit orbit. The
forbidden traps have `4w=+/-1`. The omitted state coordinates
have `4w=0,+/-2`. The additional excluded B/C representatives have
`w=+/-1,+/-2`, hence `4w=+/-4,+/-8`. The zero coordinate cannot occur
on a unit orbit; any other listed hit from w_A would imply `3 in H`,
contradicting the parity characters.
Thus the modular orbit supplies a legal stationary carry cycle with two
critical sites, while remaining disjoint from the Q root.

The phase-37 endpoint is already a member of the proved local threshold
family, and the new validator replays its complete raw outer frontier
against the frozen record. The comparison is local; it does not enumerate
7,353,832,980 stationary columns or prove actual Q-root reachability.
The intended two-critical root theorem is not refuted by this example.

## 5. What remains unproved

The new results remove several unjustified simplifications: hidden first
carries cannot erase a first scalar boundary, a fixed three-A/D mechanism
does not explain every observed extinction, and a separate positive
critical cycle cannot replace actual root membership. The lifted bound
controls every actual path through endpoint events, but does not force a
fatal label or a timely visit to a sufficient interval. That arithmetic
implication is the remaining research problem.

## 6. Base-four reformulation

The [root-arithmetic cocycle](odd-pulse-root-arithmetic-cocycle.md) was
checked separately. On the four ordinary coordinate intervals the value
`floor(4w/N)` is respectively 0,1,2,3 for C,D,A,B, so its parity is the
high reference carry. Combining this identity with the two-step lift
produces the stated signed digit sum. Ordinary outer endpoints do not
invalidate it: a nonexceptional target forces `E=f` in the raw normalized
law. The full lifted-memory theorem supplies the additional switch
correction when exceptional targets are allowed.

The antipodal calculation applies to the formal reference digit word
around its full multiplication-by-four orbit. Its zero total drift is
not used to continue an actual inverse row past the interval on which
inner-row deletion was proved. Its period `P=L/2` is even and the number
of terms `P/2=L/4` in its half-sum is odd, as required by `L=4 mod8`.

For `K=<4>`, the facts `-1 in K` and `2 not in K` make H the disjoint
union of K and 2K. If `3/5 in K`, the K orbit of 3 contains 5; if
`3/5 in 2K`, it contains 10. These implications reverse, and the two
possibilities cannot both occur. This verifies the small-numerator
condition without an unproved distribution assumption.

Finally the coordinate identity is
`2w=2r+c+2d+3 modN`. Multiplying by four and substituting the pre-exchange
lift gives exactly
`8w=8alpha-4s+9sigma+4c+8d+12 modN`.
The sign of the 9sigma term follows from `4m=-9 modN`. The actual target
and the pre-exchange alpha must be distinguished at an exceptional hit.
This remains only a necessary landmark condition; it is not an exact
existence criterion after ordinary boundary contacts.

The cocycle identities and first-exception signs also received a separate
read-only algebraic review against the four ordinary coordinate intervals
and raw normalized equation. That review found no discrepancy and did not
rerun the bounded validators. The other sections above record the integrating
researcher's mathematical audit; they are not presented as a separate
third-party review of every package.

## 7. The signed-root visit is inside the usable interval

The [additional root-visit lemma](odd-pulse-root-visit-occupancy.md) was
checked by direct modular substitution. At relative phases 0,1,2,P-2,P-1,P,
where P=L/2, the six reference coordinates are respectively
-3/4,3/2,-3,3/16,-3/8,3/4. Equality to either signed root +/-5/2
would force N to divide a nonzero integer at most 43. Since N>=117,
all six positions are excluded. The signed roots occur once each, with
separation P, so exactly one lies in `3<=t<=P-3=J-1`.

At the root the constants are 3m-1 and m-2 according to phase parity;
at the complemented root they are 1 and 2m+2. Substituting them into
the atlas verifies every occupancy and boundary entry. This proves a
mandatory interior visit, but not a mandatory fatal occupancy. Odd-parity
visits never empty a nonempty occupancy in one column. Earlier boundary
contacts remain outside this exact occupancy table's scope.

A separate read-only integration review found and resolved an indexing
ambiguity: the frozen absolute reset index is i2-2, whereas relative
phase notation uses `J=i2-i1-2=L/2-2`. The new memory note and paper
now define the relative endpoint explicitly. The frozen baseline was
not edited. The tagged raw report was regenerated to bind this corrected
documentation; no replay equations or input controls changed.

## 8. Reproducibility and preserved exploratory work

The combined new regression passed 14 focused tests. Its
[execution report](../results/lift_atlas_checkpoint_test_summary.json) binds
the new code and [test log](../results/lift_atlas_checkpoint_tests.log).
The 1,254-test inherited baseline and earlier 28- and 21-test deltas are
retained by source identity; those suites were not rerun. The four new
validation reports bind their current sources and distinguish
bounded raw replay, archived-data classification, and modular power checks.

The scalar checkpoint is preserved with 2,018 direct non-overview bindings
covering 2,016 distinct non-overview paths. Only README and the experiment
log are mutable inherited overviews. The
[new verifier](../scripts/check_lift_atlas_checkpoint.py) checks these
bindings, report scope flags, the focused test snapshot, the complete new
inventory, English text, Python syntax, JSON, local links, and whitespace.

The two bounded threshold arithmetic scouts mentioned in the obstruction
note are now [archived with their original sources and outputs](../results/odd_pulse_threshold_scout_archive/README.md).
They were copied byte for byte and not rerun or promoted to independent
certificates. Their unresolved n=77 record remains unresolved. The explicit
n=19 obstruction uses its separate elementary verifier instead.
