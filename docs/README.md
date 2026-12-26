# LychrelF research guide

**English** · [简体中文](README.zh-CN.md) · [Topic index](topics.md)

[Find Lychrel Number](../README.md) · **Tab Ye** · Preliminary results

A finite search can find a palindrome. To certify a Lychrel number we
must rule out **every** future palindrome. For a first example, follow
the [base-three proof](ternary-lychrel.md) from a concrete starting word
to a family that grows every twenty additions. The proof fits in ordinary
integer arithmetic. Its [Lean counterpart](../formal/CodedLychrel.lean)
also treats which trajectories can meet.

The [related research guide](related-research.md) follows seven questions
that grew out of the search, from counting disjoint trajectories to
explaining why digit order changes the rank of a palindrome test.

## Find a result

| Question | Start here | Further evidence |
|---|---|---|
| Which bases have examples? | [Index of 222 bases and prior work](bases.md) | [209 Lean statements](catalogue-lean.md) and [13 more constructions](bases.md#four-step-constructions) |
| Does a palindromic input count? | [Two definitions and the example 255 in base four](positive-steps.md) | [Lean equivalence](../formal/PositiveSteps.lean) and [the remaining question about 290](verified/appendix-290/README.md) |
| How can one seed give an infinite family? | [16-digit example in base 4501](one-overflow-census.md#1-a-standalone-16-digit-example) | [18 digits in base 9213](one-run-period-three.md#1-an-18-digit-example-and-an-elementary-proof) and [200 one-run bases](ordinary-one-run-families.md) |
| Can two seeds meet later? | [Orbit codes in base 3](ternary-lychrel.md#3-arbitrary-codes-and-distinct-forward-trajectories) and [base 6](base6-orbits.md) | [Same-width counts](formal-suite.md#certified-counts-at-the-same-length) and [base 197](base197-one-run.md) |
| Which integers enter a given orbit? | [Ternary ancestors](ordinary-ancestry.md) and [powers of two](power-entrance.md) | [Seven-digit target in every base](results.md#the-full-inverse-orbit-of-a-seven-digit-target) |
| When can a single addition make a palindrome? | [Opposite-digit sums and the binary exception](verified/appendix-hit/README.md) | [Lean proof](verified/appendix-hit/PairRule.lean) and [binary test](verified/appendix-hit/PairBinary.lean) |
| How often can decimal palindromes occur? | [First twelve records](verified/appendix-middle/README.md) and [the twelfth equality case](verified/appendix-exact/README.md) | [Density bound](verified/appendix-seventh/README.md), [growth and 196](verified/appendix-orbit/README.md) and [replication at larger widths](verified/appendix-lift/README.md) |
| What do the negative searches rule out? | [One repeated digit](verified/appendix-frontier/README.md) and [two periodic words](paired-periods.md) | [Decimal growth constraints](verified/appendix-strict/README.md) and [carry schedules](temporal-center.md) |
| How does digit order affect matrix rank? | [Arithmetic tensor geometry of the decimal records](verified/appendix-paired/README.md) | [Ancestor tensors](entrance-tensor.md), [six-digit cuts](six-cuts.md) and [marked walks](verified/appendix-atg/README.md) |

## Check a claim

1. Use the [results guide](results.md) to locate the statement and its hypotheses.
2. The [verified supplement](verified/README.md) distinguishes proofs checked
   by two kernels from exact calculations and finite tests. It explains how
   to reconstruct the original files and check their hashes.
3. For experiments, start with the [C++20 and Python instructions](native-search.md).
   The [command reference](commands.md) also explains the search status labels.
4. For citation, use the [archived proof revision](submission-status.md).
   The [earlier comparison](release-evidence.md) documents the relationship
   to published families in base six.

## Research record

Use the [English and Chinese topic index](topics.md) to find a derivation, an independent review or a proof appendix by subject. Each row links to both editions.

[Selected notes](research-notes.md) group derivations and independent checks.
The [longer research history](research-history.md) and [experiment log](experiments.md)
preserve earlier limits, failed searches and intermediate results. Some
pages concern a carry map on part of a digit string. To obtain an ordinary
Lychrel number, one must also give a canonical starting integer and prove
that each phase of its actual orbit avoids palindromes. The
[base-4073906 construction](base4073906-shell-family.md) illustrates this step.
