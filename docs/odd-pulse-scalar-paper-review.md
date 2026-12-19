# Review of the scalar-memory research paper

The paper `docs/odd-pulse-scalar-research-paper.md`, SHA-256
`8578b21a627b8ac3db6266c4e3956637b45d3c4391d32f1b44865d7741e96110`,
was reviewed against the mathematical source packages and their current
machine-readable evidence. No correction was required.

The three theorem statements preserve their essential qualifications:

* The scalar recurrence is exact only through the first outer boundary
  contact. Its sixteen-state bound applies to the boundary-free prefix.
* The closed logarithmic prefix concerns the incoming-superset tail.
  Arbitrarily long such prefixes do not assert actual root reachability
  or disprove extinction before the later critical boundary.
* The three-column A/D criterion is sufficient conditional on its
  reference and discrepancy inequalities. An inevitable encounter with
  that interval is not asserted.

The raw column equations, normalization identity, four first-boundary
constructions, parity-dependent closed frontiers, and alpha/beta/gamma
formulas agree with the independently reviewed source proofs. The final
subgroup discussion also retains the necessary qualification: when the
critical coordinate is a unit and `-1` belongs to `<-2>`, critical-root
membership is tested by `-10/3`, while positivity is equivalent to the
absence of `5` from that subgroup.

The numerical table was checked against the saved reports, whose current
source bindings were verified. In particular:

* The range contains exactly 12,499,994 parameters; its terminal histogram
  sums to that number. The producer reports 359,356,505 columns and no cap.
* The independent range report contains 141 controls. Classifying its
  123 special controls gives exactly 92 positive q=0 cases, three positive
  q=1 cases, and 28 nonpositive cases. None has positive q=2.
* The 26 large-family replay records report 14,385 columns, a largest base
  of 1090 bits, no boundary contacts, and at most sixteen projected rows.
* The closed-prefix controls comprise 994 small and seven large parameters;
  their column counts sum to 7,487+2,157=9,644. The extinction controls sum
  to 1,366 interval cases plus two certified examples.
* The exceptional examples at bases 55, 223, and 30,973,311 match their
  saved terminal, endpoint, and root-classification records. The last
  example is positive q=1 with an exceptional contact at phase 27.
* The finite threshold-family record contains exponents 2 through 20,
  eighteen literal raw endpoint controls, and no qualifying member.

The paper accurately distinguishes the full one-producer census from
selected independent replay. The finite computational evidence is not
presented as an all-base proof. It also preserves the distinction between
auxiliary retained-width paths and ordinary reverse-and-add orbits.

At review time all seven source hashes in
`results/odd_pulse_scalar_transient_review.json` and the original handoff
still matched their on-disk files, and the review-document hash matched
as well. The stable source
packages were not edited during this paper review.
