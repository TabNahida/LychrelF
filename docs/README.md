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
| Which bases have examples? | [846 bases, including 147 odd bases](bases.md) | [209 archived proofs](catalogue-lean.md), [62 one-run additions](return-minima.md), [13 four-step constructions](bases.md#four-step-constructions), [126 more bases](bases.md#base-five-and-other-paired-returns), [eight six- or eight-step constructions](short-cycles.md), [121 from the four-step survey](four-survey.md), [122 from its extension](four-extension.md), [172 through a million bases](four-million.md), [three from repeated exterior schedules](center-powers.md), [two odd bases with disjoint pairs](eight-examples.md), [base 5954](deep-centers.md), [base 17666](center-branches.md) and [six more eight-step bases](broad-centers.md) |
| How short can a return with one nonconstant block be? | [Six steps, first in base 197](six-returns.md) | [An explicit triple](triple-197.md) and the [all-base interior test](triple-spectrum.md) |
| Can the same two ends keep coming back? | [A criterion in every base](end-recurrence.md) | [3,161 digits in base seven](seven-matches.md) and [the 42-step obstruction](seven-returns.md) |
| How was the base-five example proved? | [A short proof from the digits](quinary.md) | [Disjoint trajectories](quinary-orbits.md) and [palindromic starts](quinary-palindromes.md) |
| What is the shortest possible return? | [Many growing words](word-returns.md) and [minimum periods](word-exterior.md) | [Two growing words](paired-short.md), [four-step density](neutral-sieve.md) and [the base-seven obstruction](seven-window.md) |
| How much can we infer from the ends alone? | [21,145 pairs through 47 steps](decimal-depth.md), [435 through 33](decimal-ends.md) | [All nines](maximal-repdigits.md), [the middle carry](centre-split.md) and [typical waiting times](typical-delay.md) |
| What can a single pass decide? | [Memory lower bounds for finite time](guarded-comparison.md) | [Set intersection for infinite time](lychrel-intersection.md) |
| Does a palindromic input count? | [Two definitions and the example 255 in base four](positive-steps.md) | [Lean equivalence](../formal/PositiveSteps.lean) and [the remaining question about 290](verified/appendix-290/README.md) |
| How can one seed give an infinite family? | [16-digit example in base 4501](one-overflow-census.md#1-a-standalone-16-digit-example) | [18 digits in base 9213](one-run-period-three.md#1-an-18-digit-example-and-an-elementary-proof) and [200 one-run bases](ordinary-one-run-families.md) |
| Can two seeds meet later? | [Orbit codes in base 3](ternary-lychrel.md#3-arbitrary-codes-and-distinct-forward-trajectories) and [base 6](base6-orbits.md) | [Same-width counts](formal-suite.md#certified-counts-at-the-same-length) and [base 197](base197-one-run.md) |
| Can a finite automaton recognize Lychrel numbers? | [Encoding set intersection as palindrome avoidance](lychrel-intersection.md) | [Kernel replay](../results/intersection_lean.json) and [rank of return codes](return-codes.md) |
| Which integers enter a given orbit? | [Ternary ancestors](ordinary-ancestry.md) and [powers of two](power-entrance.md) | [Seven-digit target in every base](results.md#the-full-inverse-orbit-of-a-seven-digit-target) |
| When can a single addition make a palindrome? | [Opposite-digit sums and the binary exception](verified/appendix-hit/README.md) | [Lean proof](verified/appendix-hit/PairRule.lean) and [binary test](verified/appendix-hit/PairBinary.lean) |
| How often can decimal palindromes occur? | [First twelve records](verified/appendix-middle/README.md) and [the twelfth equality case](verified/appendix-exact/README.md) | [Visit thirteen](decimal-window.md), [frequency](decimal-frequency.md), [growth and 196](verified/appendix-orbit/README.md) and [replication at larger widths](verified/appendix-lift/README.md) |
| How late is the first hit? | [Four through seven pairs](decimal-seven-pairs.md), [fixed widths](decimal-separated.md) and [the zero padding for 196](decimal-padded.md) | [Probability bound for random inputs](decimal-samples.md) |
| How many decimal starts merge? | [Three steps](decimal-pell.md), [nine steps](decimal-nine.md) and [free middles](decimal-nine-open.md), with [a transfer at 62 million](decimal-bridge.md) | [Roots sharing the next term of 196](decimal-middle-roots.md), [Fibonacci bound](decimal-proportion.md) and [uniform threshold](decimal-threshold.md) |
| When does finite evidence give an infinite orbit? | [200 million steps from 196](decimal-checkpoint.md) and [the extension criterion](decimal-extension.md) | [A failed 53-step extension](decimal-seam53.md) and [what ATG and SAC prove](decimal-synthetic.md) |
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
