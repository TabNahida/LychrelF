# Integration audit: character bounds and global pulse extinction

## Checkpoint and preservation

This continuation starts from
`results/root_window_checkpoint_verification.json`, SHA-256
`9c498b82c2fe2c9840716b75820343c7bc33fe669e498ea101708c5fdbd1d80e`.
Its 2,083 non-overview direct bindings across 2,072 distinct paths are
preserved. Only `README.md` and `docs/experiments.md` are updated among
inherited files. Earlier papers, proofs, controls, and checkpoints remain
unchanged, including records of routes that were unresolved at the time.

The [new paper](odd-pulse-character-research-continuation.md) integrates
five packages. This audit distinguishes written unbounded proofs,
independent mathematical review, bounded computational controls, and
source preservation. It does not promote one kind of evidence to another.

## 1. Arithmetic extensions

The [arithmetic note](odd-even-root-arithmetic-extension.md) proves the
exact sufficient condition `N>4L+16 floor(L/6)-51` for even-root
extinction. It constructs independent-exponent 13,29,137 products and a
separate 12037 prime-power family. Its universal order lemma gives
`L<N/3`, strengthened to `L<N/4` with two or more distinct prime factors.

The [independent review](odd-even-root-arithmetic-extension-review.md)
checks the lifting argument, CRT compatibility, positivity, valuation
conditions, parity, and exact affine margins. In particular the 12037
logarithm 415 is three modulo four; its odd parity is sufficient, and
requiring residue one would incorrectly discard this family.

The saved producer checks four small prime certificates, three product
order cases, eleven independent-product controls, and five prime-power
controls. These finite arithmetic controls do not replace the proofs for
all exponents. No large root word or raw tail is constructed.

## 2. Centered and exact-formal local windows

The [centered note](odd-root-centered-compatibility.md) first proves that
the frozen odd-root window can be translated into the true centered
correction band. Its proof uses a clipped translation and a positive
geometric margin, without presuming digit balance. Section 9 of the
[analytic note](odd-pulse-character-bound.md) then matches the exact
formal center using the character estimate.

The [independent local-window review](odd-root-exact-memory-review.md)
checks the phase orientation, modulo-four class, alternating shift,
dyadic exponent compatibility, interior clearance, and reversible memory
recurrence. It also independently reconstructs all fifteen saved layers
and twelve raw columns of the three small local witnesses. The actual
seed tail in base 3327 is already empty at phase 13 in the archived
control; its local window near phase 661 remains unreachable.

The unbounded construction has the same limitation: for every radius,
infinitely many qualifying 6661 powers admit local windows with s=s^0
and Z=0. It does not construct pre-window history. The new global
long-orbit theorem excludes seed survival through J in sufficiently
large members. It does not prove that every earlier local window is
unreachable: a path might reach one and die later. The independent
review caught this overstatement in the integrating draft, and it was
removed before the checkpoint. The base-3327 archived example above
has the stronger timing information needed for its unreachability claim.

## 3. Boundary classification and sparse exceptional events

The [boundary note](odd-pulse-boundary-contact-constraints.md) and its
[independent review](odd-pulse-boundary-contact-review.md) check all raw
fibers in the six possible boundary-to-boundary transitions. The at-most-
two result refers to candidate columns for consecutive boundary contacts
in a half-arc, not to the total number of contacts.

The centered recurrence yields
`4(2^k-1)w=A modN`, `|A|<=14k+10`, for consecutive exceptional visits.
Ordinary boundary states inside a gap are allowed. Counting distinct
reference coordinates proves the event bound and uniform asymptotics;
a scalar existence assumption after a boundary is never used.

The saved local controls contain 192 boundary edges, 1,040 reference
columns with 24 extreme cases, 171,798 raw edges, 696 short-gap
certificates, and 2,398 ordinary-boundary intermediate occurrences.
There are 24 exact prime-power mass comparisons. Independent review
inspected the source, report, raw classifications, recurrence and counting
without rerunning the large local edge experiment. The exact formulas
prove the all-parameter statements.

## 4. Analytic formal-memory bound

The [analytic review](odd-pulse-character-bound-review.md) independently
checks the primitive Gauss argument, nonunit Fourier vanishing,
imprimitive conductor reduction, normalized subgroup averaging, finite
interval Fourier norm, parity identity, and explicit 2^96 cutoff.
The proof covers noncyclic unit groups and repeated prime factors.

The key normalization is the factor 1/d in the annihilator expansion
for a subgroup of index d. The imprimitive step excludes only primes
absent from the conductor. The passage from complete to incomplete sums
costs the time Fourier l1 norm, not a presumed balance of orbit digits.
These details were unresolved in the archived speculative route and are
now proved explicitly.

The companion checks 46 primitive characters, four imprimitive cases,
84 subgroup twisted sums and 43 interval lengths. Complex arithmetic is
used only for bounded identity controls. The infinite inequalities use
the written proof and exact integer/rational constants. The conservative
cutoff inequality is `10950912<16777216`. No floating-point tolerance
certifies the theorem inequalities.

For a compulsory even root, every actual history has
`|s_t|<17N/72-5`, below the survival threshold `(N-25)/4` by
`N/72-5/4>0`. The result includes every earlier exceptional history.
It covers all qualifying N>=2^96 of this parity, without a factorization
restriction; it does not exhaust the smaller moduli.

## 5. Global interval visits and odd-root extinction

The [long-orbit note](odd-pulse-long-orbit-extinction.md) combines the
previous estimates in a different way. At N>=2^128, K=64 in the gap
bound gives `|s_t|<m/16` for every actual path throughout the half-arc.
The exact positive coefficient in the comparison is `877/199680`.

For an interval of reference coordinates, the character expansion must
retain the principal character. Its main term is the unit density times
the number of time samples. All nonprincipal terms have discrepancy at
most `4N^(3/4)(1+ln N)(2+ln N)`. The robust extinction interval has
unit density at least 1/512. With L>=N/16 and samples at even phases
2 through P-6, the visit-count coefficient has positive margin
`63992/2^32`. The resulting visit kills every history within three
columns and leaves room before J.

The [independent review](odd-pulse-long-orbit-review.md) and
[second independent review](odd-pulse-long-orbit-secondary-review.md) check
both the new character-counting main term and its use of the existing
raw three-column criterion. The second also audits the exact cyclotomic
implementation and final report. The separate producer records exact constant
checks and bounded interval controls. It does not enumerate a large
root cycle or verify the infinite theorem by sampling.

This gives a new infinite odd-root extinction family:
`N=6661^k`, `k>=13`, `k=1 modulo four`. The ratio L/N is 2220/6661,
and `6661^13>2^128`. The small exponents 5 and 9 are not newly checked
or silently included. More generally the sufficient length condition is
`L>8192N^(3/4)(1+ln N)(2+ln N)+12` at N>=2^128.

## 6. Composition, limitations, and reproduction

The extinction statements concern the sound incoming superset of the
first-site length-one pulse. Their composition with the frozen history
reduction and local reset exclusion proves the third normalized reset
and excludes fourth avoiding chains in the same necessary L-pair
inverse-prefix relation. The proof does not assume arbitrary scalar
continuations lift to raw rows, or that a necessary prefix has a finite
center.

Remaining questions include qualifying smaller moduli, sufficiently
short odd-root orbits, unrestricted all-width entry, arbitrary auxiliary
termination, and ordinary reverse-and-add Lychrel existence. The research
goal remains active. The exact local witnesses narrow the remaining
strategy toward global reachability or additional arithmetic constraints.

Each new producer has its own reproduction command in its topic note.
To verify the integrated snapshot without repeating old scans or suites:

```sh
python3 -B scripts/check_character_pulse_checkpoint.py
```

The verifier checks all five source-bound reports, the independent
review source tables, complete new inventory, English text, Python
syntax, JSON, local links, whitespace, and every inherited non-overview
hash. The inherited 1,254 tests and deltas 28, 21, 14, and 7 are retained
without rerun. No new unittest suite is claimed; the new proof controls
are separate source-bound validators. The manifest records the exact
number of checked bindings and hashes the final paper and this audit.
