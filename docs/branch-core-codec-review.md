# Independent review of the three branch-state codecs

This review checks the all-width claims in
[Complete finite-state core codecs](branch-core-codecs.md), the literal
tables, the implementation, and the independently reconstructed source
graphs. No correctness defect was found. The verification is explicit
mathematics plus exact arithmetic, not a proof-assistant certificate.

## 1. What licenses an all-width conclusion

The source graphs for bases 50, 98, and 1286 are complete reachable
graphs, not prefixes stopped at the first accepting word. The separate
256-carry oracle reconstructs all 29,078 reachable states. Useful-state
pruning preserves precisely the paths that can reach a center. The
three compressed grammars cover all 1,176 useful states and 1,282 useful
edges. Finite enumeration through width 60 is a regression control;
completeness follows from these graph and path identities.

Keeping initial and branching states makes every discarded continuing
step deterministic. Merging suffixes can give a discarded state several
incoming edges; this does not introduce a choice along a fixed path.
Thus edge-disjoint macro paths are unnecessary. The audit correctly
requires edge coverage and deterministic interiors instead. Any
all-deterministic cycle needs an anchor to make the decomposition finite.

Center terminations must be retained even at discarded states. An odd
center stops before the next pair; an even center consumes only its high
digit. The validator independently enumerates both types at every
intermediate state and compares their literal words and path witnesses.
This is the essential completeness check beyond ordinary edge coverage.

## 2. Why the encoding is a bijection

Every accepted original path starts at a kept vertex. Its segments between
successive kept vertices are uniquely specified, and its final truncated
segment is a retained terminal. Expansion reverses this operation.

For a fixed input word, the four integer additions determine every
intermediate word and every column carry uniquely. Consequently two
different accepted original paths cannot spell the same complete core.
The same statement holds at a useful auxiliary state: prepend any fixed
reachable exterior path, and two inner parses would contradict uniqueness
for the completed core. This justifies the disjoint unions used for exact
counting; it is stronger than finding no duplicate in a finite sample.

The implementation's right literals are composed in reverse path order,
as inward reading requires. A decoder transition removes a positive,
equal number of digits from both ends. Its dynamic program therefore
depends only on smaller residual widths, with no unproved depth limit.
The terminal and initial checks retain the odd/even width distinction.
The code-token language is finite-state; the nested emitted digit
language is not claimed to be regular.

## 3. Why a small coefficient disproves a global free-alphabet model

Let ell be the unique minimum width. If all unrestricted finite words
over a positive integer weighted alphabet were in width-preserving
bijection with the cores, the normalized count series would satisfy

```text
F(x) = 1 / (1 - sum_j m_j*x^j),    m_j >= 0.
```

Each m_j is finite because the corresponding core count is finite. Hence
every nonconstant coefficient of 1/F must be nonpositive, even for a
countably infinite alphabet. The first positive coefficients occur at
excess widths 11, 23, and 27. The exact original graph counts at the
corresponding full widths 18, 37, and 34 are 2, 2, and 13; the already
forced alphabet would require at least 3, 3, and 14 words.

This contradiction is a proof, despite using finitely many coefficients:
any proposed global encoding must agree at those particular widths.
The displayed reciprocal prefixes are not full denominators. The result
does not exclude state restrictions, several seed types, a different
length statistic, or a smaller presentation of these restricted codecs.

## 4. Replayed checks and scope

The independent validator was rerun successfully. It reconstructs the
complete graphs and macro path coverage, compares the original and
compressed counts through width 100, and verifies the reciprocal
convolutions. It enumerates every 6,798 core word through width 60 and
90 longer valid codes, checking integer returns and both codec directions.
The all-width statements rest on Sections 1--3, not on these bounded
literal checks. The API's five regression tests are included in the
repository-wide checkpoint test run.

```bash
python3 scripts/validate_branch_core_codecs.py
python3 -m unittest tests.test_branch_core_codecs -v
```

These are complete languages for the specified four-half-step return
equation. Ordinary Lychrel seeds additionally require a compatible outer
shell. Neither all ordinary Lychrel numbers nor the decimal problem is
classified by this result.
