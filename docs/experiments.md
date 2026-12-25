# Experiment log and interpretation

The early entries record the investigation through 23 October 2026.
The [December continuation](#ordinary-trajectories-and-carry-graphs-on-19-december-2026)
adds explicit returns, growth bounds, tensor models and local verification.
Seed integers are decimal. Digit lists and base-specific strings use the
indicated base. Counts describe the specified sets. No result is claimed
to be mathematically novel.

## Initial exact arithmetic and controls

The digit engine was checked against independent integer reversal for
7,500 cases: bases 2 through 16, integers 0 through 499. The checks also
verify every carry equation and the output width. Regression trajectories
include decimal 196, decimal 89 (a palindrome after 24 steps), and binary 22.

The initial decimal search covered seeds 1 through 999 and at most 200
steps. It reached a palindrome for 986 seeds and left 13 unresolved:

```text
196, 295, 394, 493, 592, 689, 691, 788, 790, 879, 887, 978, 986
```

Serial and two-worker results agreed. This is not a list of 13 independent
families: seeds can merge into the same eventual trajectory.
The result is `results/base10_1_999_steps200.json`.

The affine detector recovered binary 22's period-four family, with a stable
canonical RLE entry at step six. The familiar hand proof can enter a
different phase earlier; the detector's entry is not a minimality claim.
The first 1,000 steps of decimal 196 produced no matching affine run family
within period 12 and entry offset 64. See `results/binary22_pattern.json`
and `results/decimal196_pattern.json`.

## Multibase seed scan

The saved experiment `results/multibase_1_1024_steps300.json` used:

```bash
python3 -m lychrelf study --bases 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 \
  --start 1 --stop 1025 --steps 300 --pattern-steps 300 --workers 2 \
  --output results/multibase_1_1024_steps300.json
```

The default affine search bounds were period 12, entry offset 64, and at
least six full cycles. Every accepted seed certificate verifies all future
parameters, although its discovery used a finite trajectory.

| Base | Reached a palindrome | Symbolically proved seeds | Unresolved |
| --- | ---: | ---: | ---: |
| 2 | 685 | 339 | 0 |
| 3 | 953 | 0 | 71 |
| 4 | 965 | 36 | 23 |
| 5 | 1009 | 0 | 15 |
| 6 | 1024 | 0 | 0 |
| 7 | 1024 | 0 | 0 |
| 8 | 1023 | 0 | 1 |
| 9 | 1018 | 0 | 6 |
| 10 | 1011 | 0 | 13 |
| 11 | 1023 | 0 | 1 |
| 12 | 1014 | 0 | 10 |
| 13 | 1024 | 0 | 0 |
| 14 | 1020 | 0 | 4 |
| 15 | 1021 | 0 | 3 |
| 16 | 1012 | 0 | 12 |

Every row totals 1,024 seeds. There are 375 proved seed records and 159
unresolved records. A zero in the proved column does not imply that the
base has no Lychrel numbers; the long published seeds in bases 11 and 17
are already counterexamples to that interpretation.

## Reconstructing known examples

`python3 -m lychrelf examples --output results/known_examples.json`
recovers and certifies the binary example and four published
[David Seal examples](https://www.mathpages.com/home/dseal.htm).

| Base | Reference seed width | Recovered period | Digits gained per cycle |
| --- | ---: | ---: | ---: |
| 2 | 5 | 4 | 2 |
| 4 | 26 | 6 | 3 |
| 11 | 58 | 6 | 2 |
| 17 | 82 | 6 | 2 |
| 26 | 24 | 4 | 2 |

These are reference controls, not newly discovered constructions. The
base-four reference family is not identified with the six-phase family
of seed 318 merely because their periods coincide. In particular, their
per-cycle length gains differ. See the complete [reference derivations](reference-proofs.md).

## Exact family grouping

```bash
python3 -m lychrelf classify results/multibase_1_1024_steps300.json \
  --output results/family_catalogue_1_1024.json
```

All 375 proved rows were re-certified from their seed and template.
Grouping by exact phase rotation and integer parameter shift gave:

| Base | Representative seed | Member seeds | Period |
| --- | ---: | ---: | ---: |
| 2 | 22 | 252 | 4 |
| 2 | 77 | 67 | 4 |
| 2 | 442 | 8 | 4 |
| 2 | 537 | 10 | 4 |
| 2 | 775 | 2 | 4 |
| 4 | 318 | 36 | 6 |

This replaces a count of 375 seeds with six classes under an explicitly
proved relation. The catalogue retains every member's alignment witness.
Different-period representations and parameter rescalings are deliberately
not merged, so six is not asserted to be the number of all mathematically
distinct orbits. The [classification note](family-classification.md)
derives the relation and its domain.

## Extending discovery to repeated words

The general verifier accepts phases built from `U^(u+v*m)`, for fixed
nonempty digit words `U`. It keeps word width during reversal and computes
exact rational polynomial coefficients. A dominant-term root bound proves
that all unexamined large parameters are non-palindromic; all remaining
parameters are evaluated exactly. See the full [symbolic derivation](symbolic-method.md).

The current **detector** is narrower than that **verifier**. For each phase
it tries a chunk width `w` and a fixed prefix of length `0,...,w-1`.
It partitions the rest into width-`w` chunks, leaving a fixed final partial
chunk, and run-encodes equal neighboring chunks. The chunk symbols and
fixed boundaries must agree at every sampled cycle; run counts must have
nonnegative affine growth. Width and offset may differ between phases.

This can discover a growing alternating word such as `(12)^(m+2)`, which
has an increasing number of single-digit runs. It need not find mixtures
of incompatible word widths, moving alignment boundaries, multiple
independent parameters, or non-affine repetition counts. A test with the
synthetic sequence `3 (12)^(m+2) 0` confirms block detection and also
confirms rejection as a reverse-and-add family: fitting a pattern is not
an arithmetic proof.

The first follow-up selected all 23 unresolved base-four seeds and the
smallest unresolved seed in each other represented base: 33 seeds total,
stored in `results/block_followup.json`. The expanded run tested all 159
previously unresolved seeds:

```bash
python3 scripts/continue_research.py --all-survivors \
  --output results/block_followup_all.json
```

Bounds were 600 iterations, period at most 24, entry at most 128, chunk
width at most four, and at least six complete cycles. All 159 remained
unresolved, and none fitted this detector's template class. No new
nonconstant repeated-word Lychrel family was found in this run. This
negative result does not exclude other decompositions or later structures.

As a positive control, binary 22 obtains a complete block certificate in
`results/binary22_block_certificate.json`; constant-digit runs are valid
width-one words in the more general method.

## A structured cross-base probe

Instead of increasing the bound on small seeds, construct the explicit
base-dependent word

```text
1, 0, (b-1)^2, (b-2), (b-1), 0^3.
```

For example, it is `103323000` in base four. It is a phase of the certified
seed-318 orbit. An exploratory probe also varied the zero suffix from
length `k` through `k+5`, with `k=2`, in bases 2, 4, 8, 16, 32, 64, 128,
256: the offsets zero and one matched the power-of-two families; the other
offsets did not yield a certificate within the probe. All 48 combinations
and 16 certificates are retained in `results/structured_offsets_probe.json`:

```bash
python3 scripts/probe_template.py --bases 2 4 8 16 32 64 128 256 \
  --suffix-offsets 0 1 2 3 4 5 --output results/structured_offsets_probe.json
```

The cross-base comparison fixes offset one:

```bash
python3 scripts/probe_template.py
```

The saved result `results/structured_base_probe.json` covers bases 2 through
36 and bases 64, 128, 256, with 200 steps, period at most 24, and entry at
most 64. It certifies exactly these eight tested power-of-two bases:

| Base | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Structure period | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 |

Of the other 30 tested bases, 15 reached a palindrome within the limit and
15 remained unresolved. This finite observation alone would not establish
the rule for untested powers of two. The subsequent algebraic derivation
does: [a family for every power-of-two base](power-of-two-family.md).
It includes the boundary phase where simply continuing the generic
digit formula would produce an invalid digit.

The generator also produces a separately checked seed certificate in base
65,536, with period 34:

```bash
python3 -m lychrelf power-family --base 65536 \
  --output results/base65536_power_family.json
```

The general theorem and this concrete certificate make different claims:
the theorem covers every allowed base; the JSON certificate checks one
chosen base and all of its family parameters. Existence in power-of-two
bases is already known; no novelty is claimed.

## Reproducible checks of carry criteria

`python3 scripts/check_carry_criteria.py` enumerates 457,798 realizable
symmetric pair-sum signatures in bases 2 through 12 and widths 1 through
7. The specialized overflow criterion excludes 58 binary overflow cases,
leaving 457,740 applicable criterion comparisons. All pass. The exact
scope and output are saved in `results/carry_criteria_checks.json`.

The count can be checked without enumeration. For base `b`, signatures of
width `2h` number `(2b-2)(2b-1)^(h-1)`. Width `2h+1`, for `h>=1`, adds
a factor `b` for the central even sum. Width one has `b-1` positive
choices. Summing over the recorded bases and widths gives 457,798.

## Interpretation and next questions

The productive step was to examine structured long words, then prove their
transitions, rather than infer a universal claim from more surviving small
seeds. The uniform power-of-two construction makes the doubling of certain
boundary digits explicit. That gives a concrete object to compare with
the sporadic constructions in bases 11, 17, and 26.

Next questions are to understand which boundary-carry substitutions can
replace this exact doubling cycle, to search those substitutions directly,
and to expand repeated-word inference beyond aligned equal-width chunks.
No conclusion about decimal existence, or about all candidates in any
other base, follows from the unresolved cases in this log.

## Validation at the preceding checkpoint

The complete standard-library test suite contains 63 passing tests.
Coverage includes arithmetic references, all recorded known constructions,
corrupted templates, future palindrome parameters, root-bound edge cases,
seed-entry rejection, exact family equivalence, the general power-of-two
phase generator, and CLI output. Local document links and repository
documentation language were checked. No GPU experiment was performed.

## 2026-10-19: finite cores and direct symbolic exploration

This round asked whether the growing outer runs could be separated from
a short internal state. The exact derivation succeeded in base two:

```text
A_k(W) = 10 1^k W 0^(k+1)
B = 2^width(W)
c = value(W) - B + 2*reverse_width(W) + 2
F(W) = c + reverse_(width(W)+2)(2*c-1) - 2*B
```

If the first image fits its new width and is odd, and the second image
is `1 W 0`, two applications of this core map prove the four-step
return `A_k(W) -> A_(k+1)(W)`. Even phases have different endpoints;
odd phases start `11` and end `01`. These explicit witnesses prove
nonpalindromicity at every intermediate step.

The [full core derivation](binary-core-dynamics.md) includes the complete
two-step algebra, all width and parity conditions, and three independently
parameterized core constructions:

- `(001)^m0001`, for every `m >= 0`;
- `01 0^s 10 1^s 01`, for every `s >= 2`;
- `01 0^s 10 1^(s-1) 01`, for every `s >= 2`.

In each case `k >= 2` is free independently of the internal repetition
parameter. The repeated three-bit construction arose from comparing the
seed-77 and seed-775 cores; the other two explain the seed-442 and seed-537
templates. The proof expands the fixed-width central words and their
reversals for arbitrary parameters. Finite regression is supplementary.

```bash
python3 scripts/check_binary_cores.py
```

The run enumerated all 131,071 first-zero, last-one binary cores of
widths 2 through 18. Exactly 55 satisfy the sufficient criterion. Every
one independently received an exact polynomial family certificate, all
saved in `results/binary_core_catalogue_width18.json`. There are accepted
cores outside the three explicit constructions, including `01010100101`.
Conversely, `01011` fails the odd-intermediate condition but has the same
four-step return after normalizing the boundary bits. The finite criterion
therefore gives neither an exhaustive core language nor all four-step shells.

The arbitrary-core calculation was also carried out in every integer base,
under the explicit assumption that the last core digit is `b-1`. The
[nonpower-boundary note](nonpower-boundaries.md) derives

```text
B = b^ell, q = b^k, c = w - B + b*(reverse_ell(w)+1)
v = reverse_(ell+2)(b*c-1)
T_b^2(A_k(W)) = 2*b*B*(b+1)*q^2
               + b*(c+v-b^2*B)*q - (b-2)*(b+1).
```

For `b >= 3`, the final digit is exactly two. Thus this two-step rule
cannot return to any shell ending in zero, even if its shell length or
core changes. This excludes only that two-step return, not longer cycles
or other constructions. The same note normalizes the original P and Q
boundary overshoots, gives their exact subsequent coefficients, and finds
valid wider-core successors in bases 6, 10, and 12. Explicit terminating
trajectories refute the naive all-even-base extension of the old A family.

The three runnable code blocks in that note check 23,814 P/Q/W/Z parameter
cases, all recorded trajectory examples, and 20,460 arbitrary-core
parameter cases. Every check passed. The general proofs are the preceding
algebra, not the finite check totals.

The new direct symbolic explorer starts with a single affine template;
it proposes each successor from three small samples and then proves it
by exact polynomial equality. Its full-domain nonpalindrome checks and
positive parameter-shift recurrence are documented in
[the symbolic orbit note](symbolic-orbits.md), including the distinction
between all initial parameters and a rescaled cycle's zero residue class.

```bash
python3 scripts/explore_shells.py
python3 scripts/explore_shells.py --bases 2 3 4 5 6 8 10 11 12 \
  --core-lengths 5 6 --minimum-k 5 \
  --output results/symbolic_shell_search_wide.json
python3 scripts/compare_shell_families.py
```

The default run checked 2,516 cores: 15 certified, 937 rejected by an
exact palindromic parameter, and 1,564 stopped at a change in run shape.
The wider run checked 20,616: 14 certified, 4,421 rejected by a palindromic
parameter, and 16,181 stopped at a change in run shape. No run reached
the 64-step bound. All alphabets, bases, widths, and minimum parameters
are saved in the JSON records. Every success was separately bound to
its parameter-zero seed. Exact tail comparisons align all 29 successes
with previously certified families; this search does not add a new
orbit class. No nonpower base was certified within the stated search space.

### Current validation and remaining questions

The full suite passes 85 tests, including arbitrary short-core two-step
identities, the three free-parameter constructions, all recorded catalogue
correspondences, symbolic prefix handling, stride rescaling, counterfeit
sample rejection, future-palindrome rejection, and the new CLI command.
An independent algebraic review checked both new mathematical notes and
their boundary cases. Repository documentation, comments, and records
remain English; chat remains Chinese. No GPU experiment was performed.

The next mathematical task is to choose a wider core state in bases above
two that retains the nonzero suffix after two steps, then prove its carry
updates. Other concrete questions are normalization when binary core bits
move into either shell, the language of accepted cores beyond the three
explicit constructions, and domain splitting when a run disappears.
Repeatedly increasing the minimum shell length would not establish the
infinite behavior of a fixed seed. There is still no decimal Lychrel proof.

## 2026-10-19: nonpower shells, carry constraints, and certified predecessors

The preceding checkpoint made concrete progress: it added proved binary
core families and exact obstructions to a direct two-step extension. This
round kept the nonzero suffix and compared the known base-11, base-17,
and base-26 constructions. The resulting mathematical notes are:

- [Two growing runs](two-front-dynamics.md): exact coefficients, a bulk
  carry restriction, and reversal directly from a coefficient triple.
- [Base-26 core and outer equations](base26-core-analysis.md): a generic
  two-step core map and the outer equations that make it valid.
- [Normalized shell experiments](normalized-shell-search.md): core
  normalization, exhaustive bounded results, and independent comparisons.
- [Fixed-carry rigidity](carry-skeleton-rigidity.md): necessary column
  equations and short, replayable exact base obstructions.
- [Mutations of known families](known-family-mutations.md): all relevant
  cancellations, bounds, smaller parameters, and certified entry paths.

### Keep both finite boundaries and the middle coefficient

For a word `U a^(k+r) V c^(k+s) Z`, concatenation gives a quadratic
polynomial `A*q^2+B*q+C`, where `q=b^k`. Reversal has another exact
coefficient triple. A closed two-run cycle with different growing digits
must use zero and `b-1` in every phase: other pair sums force equal bulk
digits, and equal extreme digits cannot return to a different-digit phase.
The equal-interior case is treated separately rather than excluded.

The integer-coefficient reversal rule retains nonzero C and includes the
two necessary borrow indicators. It reproduced all 16 control phases
and passed 49,555 additional coefficient cases, including 16,832 with
fractional output coefficients. Those fractions must not be rounded.
The root review corrected a factor-of-ten typo in the illustrative
decimal reversal formula; the general formula and runnable checker agreed.

### Separate outer words from a small core

For `A_k(W)=U (b-1)^k W 0^k V`, with widths `a,a-1` for U,V, the
proved outer equations reduce two additions to

```text
z = w - b^ell + b*reverse_width(w,ell) + b-1
F(w) = z + 1 + reverse_width(z,ell+1)
```

Both z and F must fit width `ell+1`. A core return to `(b-1)W0` then
increments k. The known base-26 core is `6E7 -> DGFD -> P6E70`; the
shorter core entry `2 -> 34 -> 6E7` was proved for all k>=1, with
two additions per arrow. All relevant endpoints differ, completing the
nonpalindrome obligation independently of core closure.

The outer carry word delta satisfies

```text
(b+2)*(u+1) = 2*(b^a+b^(a-1)) - (b^2-1)*delta.
```

This gives an exhaustive `2^(a-1)`-candidate search at each width.
Modulo `b-1`, the original outer equations imply `3u = 1 mod (b-1)`.
Thus no such outer structure exists at any width if `b = 1 mod 3`,
including base ten. Only this architecture is ruled out.

Across bases 2--36 and prefix widths 2--12, 143,290 carry words produced
37 accepted outer records, in bases 2, 14, 20, 24, and 26. The shortest
widths are 2, 7, 4, 7, and 8 respectively. A separate base-26 search
through width 16 proves that width eight is shortest for these outer
equations; all longer accepted records in that range are explicit padding
representations. Commands and exact witnesses are in the core note.

### Search normalized core states rather than scalar iterations

Paired leading maximum digits and trailing zeros can be absorbed into
the shell. A repeated finite core with a positive accumulated shell
increment proves an arithmetic recurrence, conditional on the outer
identities. Nonpalindromicity remains a separate obligation.

The normalized search on 44,076 cores of widths 1--3 in bases 14, 20,
24, and 26 found 47 recurrences, all in base 26, within 32 core steps.
An independent direct symbolic search found exactly the same successful
cores, all aligned with the known base-26 orbit. Both methods include
full-width leading zeros and verify exact transitions.

For bases 14, 20, and 24, all 12,230,640 cores of widths four and five
were checked for a four-step return and for a normalized recurrence within
64 core steps. Neither search found one. There were 10,395 unresolved
cores at the latter bound; the others left the specified core-map domain.
Each core step represents two additions. The results do not exclude longer
cores, later returns, or a different carry structure.

The additional cross-base width-1--3 search covered 460,425 cores in
bases 2--36 and found only binary `01`, binary `101`, and base-26 `6E7`
as direct four-step returns. A scalar follow-up of the 12 short base-14
cores still unresolved after 64 core steps found no palindrome and no
affine cycle within 512 additions. Every bound and seed is retained.

### A precise obstruction to merely changing the reference digits

Preserving a phase layout and its column carries gives linear equations
`x_i+x_mirror-y_i-c_out*beta+c_in=0` in all digits and the unknown base.
Every constant digit position may vary independently. Only each growing
run shares a digit variable. The last phase uses the next parameter value.

For the five published controls, even parameter zero supplies enough
necessary equations to force their original bases. The saved combinations
of 6, 13, 20, 22, and 25 equations respectively cancel all digits and give
`beta-2`, `beta-4`, `beta-11`, `beta-17`, and `beta-26`. An independent
review regenerated all 1,158 equations, replayed every combination, and
confirmed full rank by independent modular elimination.

This is an exact obstruction to the specified carry/layout transfer.
It is not evidence against different carry patterns, changed growth,
longer phase cycles, or decimal existence.

### The mutation search proves more predecessors, not a new recurrent family

The systematic base-11/base-17 mutation scan checked 4,463 proposals,
including fixed-digit changes, deletions, run lengths, and run slopes.
All 52 certified proposals align with their original orbit tails, including
the slope-two and slope-three resamplings. Their larger periods are not
new dynamical families.

The base-17 single-digit results led to a simultaneous proof with 17
independent zero/maximum-digit choices. Each input flip changes its first
sum by a four-column signed vector that is antisymmetric under reflection
in the output width. Exact affine column positions and digit bounds prove
that all `2^17` subsets are valid simultaneously for every m>=0. The next
addition cancels the entire vector, giving two-step coalescence with the
known family. Both prefix phases have unequal endpoints. This proof does
not extrapolate from finite subset tests.

Two fixed-part deletion templates also give 76-digit base-17 seeds. Each
has a checked twelve-step nonpalindromic entry into the certified reference
family. These are shorter certified starting words in a known basin;
neither global minimality nor a new recurrent mechanism is claimed.

### Verification and next direction

The complete suite passes 95 tests. New tests independently replay the
linear obstruction certificates, compare the core map and normalization
with digit arithmetic, check the Boolean predecessors at additional run
lengths, and rebind the shorter seeds to their exact entry certificates.
The core, Boolean-choice proof, and fixed-carry obstruction received
independent mathematical reviews. All repository prose and records remain
English. The bounded searches ran on CPU; no GPU result is claimed.

The remaining structural search should change recurrent carries or phase
layout, or control an unbounded core language, rather than count more
preimages of a reference cycle. The exact coefficient map offers another
search representation, but an infinite proof still requires a common
parameter domain and a genuine scaled return of every coefficient.

## 19 October 2026: all-width shells and variable-carry exploration

### Replace the outer-width cutoff with a finite graph

The outer equations now have a necessary-and-sufficient finite transducer
with at most 18b states, independent of the prefix width. The derivation in
[the outer-language note](outer-carry-language.md) retains all three sets of
column equations, carry ranges, first-column rules, terminal conditions,
and both directions of the equivalence with the original arithmetic.

Exhausting the reachable graph in bases 2--36 proves that precisely bases
2, 14, 20, 24, 26, and 36 have these shells at any width. Their minimum
prefix widths are 2, 7, 4, 7, 8, and 29 respectively. Each complete accepted
language is its shortest prefix followed by any number of maximum digits;
longer shells provide only padding representations in this base range.
The base-26 result therefore upgrades the earlier width-16 observation to
an all-width classification. This does not classify complete Lychrel
families, because recurrent cores are a separate obligation.

```bash
python3 scripts/outer_carry_automaton.py \
  --min-base 2 --max-base 36 \
  --output results/outer_carry_automata_bases2_36.json
```

The full graphs and language witnesses are retained, rather than just
positive prefixes or yes/no labels. Independent target-state enumeration,
small direct outer-equation enumeration, and comparison with the earlier
carry-word search verify the graph implementation. The universal width
argument is the finite transducer proof, not the bounded comparisons.

The accepting-state predecessors also give an all-base theorem: no odd
base can have this outer architecture. In an odd base there is only one
accepting state; its only possible middle predecessor is itself, and no
initial edge enters it. A first visit is therefore impossible. Together
with the earlier congruence obstruction, this requires b=0 or 2 modulo 6.
It is a necessary condition for these shells, not for Lychrel existence.

### Follow the newly found base-36 shell through every short core

The shortest base-36 prefix has width 29, beyond the earlier width-12 search.
All 47,988 cores of widths 1--3, including leading-zero cores, were checked
for a four-step return and normalized recurrence. None closed. At 64 core
steps there were 18 unresolved candidates. Full follow-up resolves all of
them as exits from the core-map width domain after 68, 69, or 86 completed
core steps. Each core step represents two reverse-and-add operations.

The survivors coalesce into two branches. For a width-three core [a,c,1],
the central value is b*((b+1)*(a+c)+1), so the core sum a+c explains the
coalescence exactly. All 1,405 retained successful core transitions were
checked by direct reversal of the full integer words. Traces, exit values,
counts, commands, and the coalescence derivation are saved in the
outer-language note and `results/shell_core_base36_*.json`.
A domain exit is not a palindrome witness or a proof against later
re-entry into another certifiable structure.

### Free all internal carries of the base-26 phase layout

The base-independent digit matrix has 86 columns and rank 86. Its 100
rows leave 14 consistency equations. Every internal carry is now a Boolean
variable: there are 94. Exact elimination expresses all digits as affine
rational functions of the carries. Digit intervals, leading-digit bounds,
and integrality congruences give an exact finite feasibility problem.

The search at parameter zero includes the closing target at parameter
one. Complete exploration in base three rejects every assignment after
17,147 nodes, excluding this precise all-parameter layout. Binary search
finds a solution after 6,752 nodes; base 26 recovers the original reference
after 19,265. Both positives pass independent scalar replay and the full
universal polynomial verifier. The binary phases align exactly with the
known binary family at rotation two and parameter shift seven. No new
recurrent family follows from this transfer.

Bases 4, 8, 10, 11, 14, 17, 20, and 24 reach 20,000 nodes each and remain
unresolved for this layout. They must not be described as infeasible.
The earlier exact-four-flip experiment checks 3,049,501 carry subsets per
base over bases 2--36. Only nine assignments, all in base 26, satisfy its
linear consistency equations; all nine fail the legal-digit conditions.
This covers exactly four flips, not every distance up to four.

```bash
python3 scripts/probe_four_carry_flips.py
python3 scripts/search_layout_carries.py \
  --bases 2 3 26 10 14 20 24 4 8 11 17 --max-nodes 20000
python3 scripts/classify_carry_results.py
```

[The variable-carry note](variable-carry-search.md) documents elimination,
all pruning conditions, exact search scope, budget semantics, reconstruction,
the binary equality witness, and the distinction between finite feasibility
and universal certification. Six new tests include independent exhaustive
bit oracles for 150 small systems with signed constraints.

### Compute whole quadratic orbits without fitting digit samples

The new coefficient explorer derives exact reversals of A*q^2+B*q+C and
applies every parameter-origin change to all previous phases and reversals.
Each transition keeps its original borrow derivation and domain; the final
report translates them into one common domain. Strict rational Cauchy root
bounds exclude palindromes. Closure requires all three coefficients to
match substitution q -> b^g*q for an integer g>0.

The implementation recovers the published cycles in bases 11, 17, and 26,
and the power-of-two construction in bases 2, 4, 8, 16, 32, and 64. A binary
polynomial q^2-5q+1 exercises multiple changes of origin and a seven-step
symbolic prefix before a four-step cycle. All ten complete derivation
reports are in `results/coefficient_controls.json`:

```bash
python3 scripts/recover_coefficient_controls.py
```

The common domain bounds are sufficient rather than minimal. This generic
method proves the nonpower controls from original parameters 51, 52, and
15 respectively; their existing word proofs already cover parameter zero.
Thirteen focused tests cover the exact formulas, fractional coefficients,
full-path rescaling, closure, root bounds, and bounded failures.
See [the coefficient note](coefficient-orbit-method.md).

### Test the equal nonextreme-interior alternative

If a cycle consists entirely of equal nonextreme growing digits d, put
M=(b-1)/gcd(d,b-1). Then M must be odd, and the full cycle period is a
multiple of ord_M(2). Writing b-1=2^h*t with t odd gives exactly t-1 cyclic
nonextreme digits. In particular, b-1 a power of two excludes this specific
bulk mechanism. The note also derives the exact transient when M is even.

The bounded search covers 159,792 one-run or two-equal-run templates in
bases 3--16, with the fixed words, alphabets, and bounds explicitly listed.
It tries k>=8 and, where appropriate, one fixed retry at k>=32. There are
225,017 symbolic attempts in total. No new cycle is certified: 95,261 final
attempt domains reach an identically palindromic phase, and 64,531 remain
unclosed after 24 verified universal edges. The known base-four one-run
control is separately recovered with period six and parameter stride
three. It is excluded from the new-search counts.

```bash
python3 scripts/probe_equal_interiors.py
```

The full result retains bulk periods, counts, representative failed
obligations, deepest traces, and the control certificate. For example,
8*1^(32+m)*9 in decimal notation has 24 verified symbolic edges but no
recorded recurrence; this is not a decimal Lychrel construction.
See [the equal-interior note](equal-interior-search.md).

### Validation and remaining research

The full suite passes 114 tests. All new repository documentation,
derivations, comments, and experiment records are English. Computational
limits and architecture restrictions are part of each claim. No new
nonpower Lychrel family or decimal existence proof is claimed.

Independent audits are reproducible with:

```bash
python3 scripts/validate_outer_carry_language_independent.py
python3 scripts/validate_carry_search.py
python3 scripts/validate_coefficient_orbits_independently.py
```

The outer audit reconstructs every target-state transition and full useful
graph, including padding by 1,000 digits. The carry audit checks 2,000
exhaustive Boolean oracles, 6,000 budget outcomes, and all 1,158 reference
column equations. The coefficient audit checks 180 integer reversals,
716 translated-boundary evaluations, 1,326 trajectory edges, and 344
universal root exclusions via an independent strict triangle inequality.
All audit reports pass; none supplies a novelty or formal-kernel claim.

The strongest next directions are a closed arithmetic characterization of
bases accepted by the outer automaton, unbounded core languages for its
allowed shells, and changed recurrent layouts. The coefficient explorer
can support these searches without sample fitting, but a long exact prefix
still needs a genuine scaled return on a fixed common parameter domain.

## 19 October 2026: arithmetic shells, unrestricted cores, and boundary drift

### Decide outer-shell existence for every base

The [outer-base arithmetic proof](outer-base-arithmetic.md) reduces the
backward carry graph to a scalar recurrence and then to multiplication by
the inverse of -2 modulo M=2b+7. For even b, write H=<-2>, with order L.
If 3 is not in H, no shell exists. Otherwise let 3=(-2)^j modulo M,
with 0<=j<L. A shell exists exactly when -1 is absent from H or j>L/2;
its minimum prefix width is L-j. The earlier odd-base exclusion completes
the criterion for every base. The derivation accounts for all forbidden
states and the exceptional backward branch, rather than merely detecting
an apparent numerical period.

Every successful base has exactly one shortest prefix followed by arbitrary
maximum-digit padding. In particular,

```text
b_m = 3*2^(2m-1)-4,    minimum prefix width = 2m,    m>=1
b_m = 2,20,92,380,1532,6140,...
```

The document derives explicit digits for every member. These are compatible
outer words; a recurrent core remains a separate requirement.

```bash
python3 scripts/probe_outer_bases.py --max-base 20000 \
  --output results/outer_base_arithmetic_bases2_20000.json
```

Arithmetic and scalar criteria agree at every surveyed base through
20,000, with 1,846 successes. Full forward graphs agree through base 500;
4,288 predecessor sets agree through base 64. There are also 195 direct
checks of the original outer equations and eight explicit infinite-family
words. The largest surveyed minimum width is 18,917 at base 19,682.
The all-base conclusion follows from the proof, not extrapolation of these
finite checks.

### Remove the core-width bound for the exact four-step return

The [folded core automaton](core-return-automaton.md) decides
`F_(ell+1)(F_ell(w)) = (b-1)*b^(ell+1)+b*w` at all positive core widths.
It records two digits and eight binary carries, with at most 256*b^2
states. The note derives the equations in both directions, including
distinct odd-center state and even-center edge conditions. The empty core
is separately excluded by its width constraints.

Complete graphs in bases 2--36 accept only bases 2, 18, and 26. Their
shortest cores are respectively `01`, `4AEDH7D4EE4D80ED95`, and `6E7`,
with widths 2, 18, and 3. Intersecting with the outer-shell bases leaves
only 2 and 26 for this four-step architecture. Thus wider four-step core
searches in bases 14, 20, 24, and 36 cannot succeed. Base 18 has no
compatible outer shell; its core alone is not a Lychrel construction.

```bash
python3 scripts/core_return_automaton.py
python3 scripts/validate_core_return_automaton.py
```

The independent checker reconstructs 35 complete graphs, 1,557 transition
sets by enumerating all 256 new-carry assignments, and 24 witness paths.
It also compares 987,947 direct integer core checks and 120 bounded counts.
Longer normalized core returns and changed shell structures are outside
this exclusion.

Three further members of the infinite outer-shell sequence, bases 92,
380, and 1532, each have exactly eight reachable core states and no
accepting state or edge. All 24 transition sets are independently rebuilt
by carry enumeration. The [selected-base note](selected-outer-family-core-returns.md)
records the exact scope and permanent reproduction command:

```bash
python3 scripts/probe_outer_family_core_returns.py
```

These are all-width exclusions at three selected bases. They are not an
exclusion of the entire infinite outer-base sequence or of longer returns.

### Construct an infinite language of base-26 cores

Two exact closed paths in the folded graph produce the blocks
`H_A=6E70C9ACP` and `H_B=6E700JBIPP`. Each loop puts its block on both
sides of the remaining block sequence. Three center exits supply an empty
center, A, or B, accounting for both parities. Consequently every palindrome
over the symbols A,B, expanded into these digit blocks and followed by
`6E7`, is a returning core W.

The [full construction](base26-core-loops.md) records all loop states and
labels, center splice rules, and the unfolding identity. For both pure
families `H_A^n 6E7` and `H_B^n 6E7`, it additionally displays every
intermediate central word and proves all four identities by coefficients
of the geometric sum `(26^(Ln)-1)/(26^L-1)`.

With the established outer words, every such W gives

```text
N_k(W) = 1N5ELA6C P^k W 0^k D59ME5N,    k>=1
T_26^4(N_k(W)) = N_(k+1)(W).
```

Every phase has unequal endpoint digits. This proves nonpalindromicity
for all iterations, with the core length independent of shell parameter k.
The constant term and the quadratic invariant B^2/A distinguish every
nonempty block construction from an exact parameter-rescaled rotation of
the stored `6E7` tail. This restricted comparison does not claim novelty,
pairwise classification of the new core descriptions, or disjoint numerical
orbits.

```bash
python3 scripts/base26_core_loops.py
```

The saved certificate contains both loops and all geometric-sum coefficient
identities. Independent integer arithmetic checks 20 cores, 240 complete
shell transitions, and 96 polynomial phases. Twelve polynomial instances
certify with period four and growth one. Pure block samples include n=100;
mixed examples include ABA, BAB, and ABBA. These finite checks audit the
unbounded proof, whose common shell domain is k>=1.

### Exact dynamics for a single growing constant-digit run

The [one-run boundary proof](one-run-boundary-dynamics.md) treats every
eventually integral rational expression `A*b^k+C`, with A>0. It derives
canonical boundaries `U d^(k-r-t) Z`, their shortest fixed suffix, and
the exact reversal coefficients. The boundary transition is autonomous
after separating the parameter scale; it is not assumed to have finitely
many states.

The bulk digit doubles modulo b-1. Zero bulk forces C to increase strictly,
and maximum bulk forces C to decrease strictly; each extreme is absorbing.
Therefore neither supports a boundary return, and the suffix width must
eventually grow without bound. When b-1 is a power of two, every bulk digit
eventually enters an extreme, so there is no eventual growing one-run
boundary cycle, including after a symbolic prefix. The theorem does not
exclude individual Lychrel numbers or constructions with several runs.

The same formulas recover the known base-four six-phase family with
parameter growth three and common domain k>=0. The document lists all
coefficients and boundaries and also excludes two literal digitwise
transfers of this control.

```bash
python3 scripts/analyze_one_run_boundaries.py
```

Nine focused tests include 2,880 independent digit reversals and comparison
with every stored base-four coefficient phase. An independent mathematical
review checked the canonical normalization, both extreme cases, and the
doubling argument, including composite bases and empty prefixes.

### Extend coefficient dynamics to any number of growing fronts

The [arbitrary-degree method](multi-front-coefficient-orbits.md) derives
exact reversals of supported polynomials in q=b^k through signed block
borrows. It retains the earlier common-origin and common-domain safeguards,
and requires every coefficient to agree at a positive scaled return.
Nonconstant coefficients may have denominators dividing powers of b;
constant coefficients must be integral. This domain does not cover every
nonextreme-digit or repeated-word family.

The first experiment checks 7,824 three-run/four-run proposals, yielding
7,814 distinct polynomials in bases 2, 4, 6, 10, 14, 20, 24, 26, and 36.
Six certify, 2,236 become identically palindromic on the reported domains,
and 5,572 remain unclosed after 24 transitions. Exact full-tail comparison
shows all six successes are quartic predecessors of known quadratic
families under `Q=b*q^2`. The note preserves the intermediate cancellations;
the starting exponent support alone would miss the reduction.

A further proof identifies two invariant sign regions. If C>=0 and the
highest nonzero lower coefficient is nonnegative, C increases strictly.
If C<0 and that coefficient is negative, C decreases strictly. Parameter
scaling preserves these signs and C, so neither region admits any eventual
finite scaled return. Equal extreme digits in the first and last growing
blocks force this obstruction, including all 1,575 cubic inputs in the
experiment. The claim allows arbitrary fixed connectors and positive
integer run slopes when all growing runs have extreme digits.

Of the 5,572 unclosed inputs, 5,504 already enter a drift region. All 68
remaining inputs are followed through 128 transitions: 17 more enter such
a region, and 51 remain unresolved (28 binary, nine base-four, and two
each in the other seven bases). No additional certificate or identically
palindromic phase appears. Extending a finite parameter domain repeatedly
is not a proof about a fixed numerical seed.

```bash
python3 scripts/probe_multifront_polynomials.py
python3 scripts/classify_polynomial_results.py
python3 scripts/followup_multifront_polynomials.py --max-steps 128
python3 scripts/validate_polynomial_drift_independently.py
```

The [independent drift review](polynomial-drift-review.md) records a second
proof and exact checks of 26,040 polynomial reversals, 78,120 integer
reversals, and 13,359 invariant-region cases. Unit tests also compare
degrees one through seven, the existing quadratic API, symbolic prefixes,
resampled controls, and all six saved multifront certificates.

### Research decisions from this checkpoint

The outer-base classification and all-width four-step core decision now
replace two former search cutoffs. The next core problem is a longer
return or a changed layout in a compatible base; increasing the excluded
four-step widths is unproductive. The base-26 mixed-block language offers
an explicit positive benchmark for richer core grammars. Other useful
targets are nonextreme one-run boundary return maps with admissible bulk
periods and the 51 retained polynomial paths. All current experiments ran
on CPU. No decimal existence proof or literature novelty claim is made.

The final full unit suite passes **135 tests**. The base-26 loop certificate
and all six multifront tail comparisons were replayed after integration.
The [independent one-run audit](one-run-boundary-audit.md) provides a
separate mathematical review and coefficient-grid/residue checks. Its
script is `scripts/validate_one_run_boundaries_independently.py`. Repository
documentation, important intermediate arguments, code comments, and
experiment records remain English.

## 19 October 2026: complete core languages and longer return periods

### Classify base regimes before increasing the core search

The [core-base arithmetic proof](core-base-arithmetic.md) supplies a
universal necessary condition for the exact four-step shell architecture:
`b=2 or 6 (mod 12)`. Reduction of the return equations gives
`15*w=5 (mod b-1)` and `w=(-1)^ell (mod b+1)`. More decisively, all odd
bases have the same four-state rejecting core graph, and every base
divisible by four and at least eight has an explicit eight-state rejecting
graph. Base four is separately excluded by the first congruence. The note
derives every symbolic edge and dead state, including the small cases.

This resolves a limitation of the previous checkpoint: every nonbinary
member of the outer-base family `3*2^(2m-1)-4` is divisible by four and
therefore fails the two-core-map return at every width. The former checks
at 20, 92, 380, and 1532 are now consequences of a universal theorem.
No extension to every return period follows from that proof.

The all-width survey through base 150 finds returning cores exactly in
2, 18, 26, 50, 98, and 146. The condition modulo twelve is necessary,
not sufficient. All 110 odd/divisible-by-four graph instances are compared
with the explicit graph formulas, and all 35 earlier full graphs through
36 agree in their state, edge, acceptance, and minimum-width counts.

```bash
python3 scripts/probe_core_base_arithmetic.py
```

### Complete infinite-trajectory certificates in three larger bases

The three additional successful bases 50, 98, and 146 also satisfy the
independent outer-shell criterion. Combining the exact words gives:

| Base | Minimum outer prefix width | Chosen core width | Proved seed length at k=1 |
| --- | ---: | ---: | ---: |
| 50 | 36 | 7 | 80 |
| 98 | 37 | 14 | 89 |
| 146 | 80 | 5 | 166 |

The [complete construction](extended-base-shell-families.md) records every
outer digit, all four central words, the original outer equations, and
the resulting full phase polynomials. Each family satisfies
`T_b^4(A_k(W))=A_(k+1)(W)` for every k>=1. Even phases have endpoints
`1,b-3`; odd phases have endpoints `b-1,b-2`. Their inequality proves
nonpalindromicity for every iteration. The saved k=1 integers are therefore
proved Lychrel in their stated bases, not merely finite survivors.

```bash
python3 scripts/certify_extended_base_shells.py
```

The general polynomial API independently certifies all three four-step
returns, with sufficient minimum parameters 44, 52, and 86. The specific
word proof gives the stronger k>=1 domain and does not infer it from those
larger generic bounds. Independent integer arithmetic checks 60 complete
word transitions at k=1,2,3,7,25 and 24 additional phases at the polynomial
domain boundaries. No literature novelty or global minimality is claimed.

### The entire base-26 four-step core language

Trimming the base-26 core graph leaves 18 states, 24 edges, one strongly
connected component, and eight simple cycles. The
[complete language note](base26-complete-core-language.md) gives an
unambiguous 18-nonterminal grammar and an equivalent four-language
recursive construction. Both even-center accepting targets remain in the
trimmed graph, an explicit obligation when interpreting accepting edges.

Eliminating the grammar equations proves the exact counting series

```text
T(x) = x^3/(1-x-x^9).
```

A separate polynomial-numerator certificate verifies all 18 graph
equations without fitting coefficients from count data. A scalar count
comparison covers all 475,254 cores of widths one through four; graph
counts agree with the derived recurrence through width 200. The full and
compressed grammars enumerate the same 3,020 words through width 40, and
every one satisfies the original core equations.

The grammar adds internal-run families beyond the earlier two-block
subset, including `6E7 0^(m+1) C9AC P^(m+1) 6E7` for every m>=0.
The core parameter remains independent of outer-shell k>=1. Cores ending
in 7 form a unique representative set after removing all core steps and
shell padding. Their generating function is `(1-x)*T(x)`. A strict
width-separated quadratic invariant proves that distinct representatives
have inequivalent exact polynomial tails under positive parameter scaling
and phase rotation. This is not a proof about intersections of individual
numerical orbits.

```bash
python3 scripts/base26_complete_core_language.py
```

### A decision method for every fixed longer core return

The [longer-return proof](long-core-returns.md) first establishes
`F(E(W))=E(F(W))`, where `E(W)=(b-1)W0`, with equivalence of the partial
map's validity domains. Padding cannot repair a failed map. Width balance
then forces every normalized cycle to have 2r core steps and shell gain r,
so its unnormalized form is `F^(2r)(W)=E^r(W)`. Its ordinary reverse-add
period is 4r, possibly a multiple of a smaller period.

The general folded graph stores intermediate high digits, four carry bits
per layer, and delayed input-digit queues. Its finite state range is
independent of core width. A bounded central triangle completes all row
centers, with different exact odd-state and even-edge conditions. The
note derives the indices, proves necessity and sufficiency, and checks
the finitely many widths below the queue warm-up separately.

For r=2, complete graphs in bases 2, 14, 20, 24, 26, and 36 have a total
of 46,853 states and 53,704 edges. Bases 14, 20, 24, and 36 have no
eight-step return at any core width. Bases 2 and 26 admit returns, but
representative witnesses alone do not classify them. A graph/subset
language product exhausts 2,948 and 34,626 states respectively and proves
that every accepted eight-step core already satisfies the four-step
equation. The reverse inclusion follows from padding commutation. Thus
the full languages agree, not just their shortest examples.

```bash
python3 scripts/long_core_return_automaton.py \
  --bases 2 14 20 24 26 36 --radius 2 --max-seconds 180 --max-states 200000 \
  --output results/long_core_return_automata_radius2.json
python3 scripts/validate_long_core_returns.py
python3 scripts/validate_long_core_padding_independently.py
```

The independent edge solver works backward from the final output and
recovers pair sums by exact division by two, unlike the generator's
forward digit enumeration. It rebuilds all 46,853 transition sets, checks
centers by individual columns, verifies complete reachability, and compares
2,755,608 scalar cores with graph counts. A separate
[mathematical audit](long-core-return-audit.md) checks the padding domain
and center indices, supported by 30,933 padding comparisons and 16,840
additional scalar cores at radii two and three.

### Preserve the unresolved twelve-step frontier

The first r=3 runs at bases 14, 20, 24, and 36 find no witness before
their budgets. Three reach the 100,000-state threshold, and base 20 reaches
its 30-second expansion budget after 36,181 expanded states. These are
unresolved outcomes, not all-width exclusions. All short cores of widths
zero through four are checked separately. Every discovered state and
unexpanded frontier is retained losslessly in
`results/long_core_return_automata_radius3_bounded.json.gz`, with a small
JSON summary beside it.

The time limit is checked between complete graph-state expansions;
initialization and the direct short-width checks are outside that expansion
budget. The scope is explicit in the output and audit. Larger radii need
additional resource control or a reduced state representation, not an
assumption that the same bound controls total runtime.

```bash
python3 scripts/long_core_return_automaton.py \
  --bases 14 20 24 36 --radius 3 --max-seconds 30 --max-states 100000 \
  --output results/long_core_return_automata_radius3_bounded.json.gz
```

### Decide a one-run period without imposing finite boundary widths

The [one-run period automaton](one-run-period-automaton.md) considers all
phases simultaneously. Its state contains two carry fronts per phase,
one delayed high digit for each overflowing transition, and a bit mask
recording a mirrored-digit mismatch in every phase. The exact overflow
pattern determines the digit alignment. An accepting path reaches the
stable nonextreme bulk with every phase marked, proving an infinite
nonpalindromic family on one common domain k>=1.

The note proves both directions. Any finite one-run boundaries can be
padded to a common depth; their residual run lengths differ by cumulative
overflow. Nonpalindromicity supplies a finite boundary mismatch, and the
carry fronts stabilize inside the bulk. Thus exhausting the finite graph
excludes arbitrary boundary widths for that period and pattern. The
mathematical bound is `8^p*b^g` states including masks, where g is the
number of overflowing phases.

All nonzero overflow patterns were exhausted for the following cases:

| Base | Complete negative periods | Consequence for this mechanism |
| --- | --- | --- |
| 4 | 2, 4 | Minimum possible period is 6, attained by the known control |
| 6 | 4, 8 | Any period is a multiple of 4 and at least 12 |
| 7 | 2, 4, 6 | Any period is even and at least 8 |
| 10 | 2, 4, 6, covering both recurrent bulk orbits | Any period is at least 8 |
| 13 | 2, 4, 6 | Any period is even and at least 8 |

The base-four graph finds the known six-step family without being supplied
its boundary digits. The extracted boundary depth is thirteen, parameter
growth is three, and the fixed domain is k>=1. All input and reversal
coefficients match the stored reference under phase rotation two and
parameter offset -1, including a growth-three correction at every cycle
wrap. This prevents a rediscovered padded control from being counted as
a new family.

```bash
python3 scripts/probe_one_run_periods.py
python3 scripts/validate_one_run_periods.py
```

The independent saved-graph audit rebuilds 14,223 complete edge sets and
14,076 edges, verifies all 594 negative graphs, and checks reachability.
It derives all six positive word-polynomial identities independently and
checks 24 ordinary integer steps. A second transition implementation solves
all digits as affine functions of the first low digit after fixing carry
bits; focused tests compare its complete edge sets against the faster
digit/high-carry generator. Independent mathematical review found no gap
in the overflow buffers, bulk meeting condition, or completeness argument.

An exploratory base-six period-twelve profile checks all 4,095 nonzero
overflow patterns. At 200,000 states per pattern, 4,093 graphs exhaust
and two remain limited: the alternating strings `010101010101` and
`101010101010`. Their alignments with the prescribed bulk sequence are
retained as separate cases. The profile stores exact counts and report
digests, but not all intermediate nodes; it is distinct from the full
default graphs and their exhaustive independent audit. The period-twelve
question remains unresolved.

```bash
python3 scripts/probe_one_run_periods.py --base-six-period-twelve
```

A follow-up raises the limit to 1,000,000 state/mask pairs for each of
the two alternating cases. Both again hit the limit, each with 999,936
distinct carry-buffer states and no reached bulk target. These results
are saved in `results/one_run_period_twelve_alternating_followup.json`;
the full intermediate graphs are not stored. The growth is therefore
mostly in distinct carry-buffer states, rather than repeated mismatch
masks, which motivates reducing the carry constraints before further
expansion. Neither case is decided. The following command reproduces both
selected rows while also checking all other overflow patterns:

```bash
python3 scripts/probe_one_run_periods.py --base-six-period-twelve \
  --max-states 1000000 --output /tmp/one_run_period_twelve_million.json
```

### Verification scope and remaining priorities

All infinite conclusions above use exact identities, exhaustive finite
graphs, or proved grammar equations. Resource-limited graphs remain
unresolved. The larger-base constructions prove actual Lychrel families
in those bases, while the period exclusions apply only to the explicitly
specified mechanisms. No decimal existence, numerical orbit-disjointness,
or literature novelty claim is made. All important derivations and
experiment records are retained in English.

The complete regression suite passes all 147 tests with
`python3 -m unittest discover -s tests -v`. All 73 saved JSON files and the
compressed twelve-step frontier parse successfully. These artifact checks
supplement the independent mathematical arguments and graph audits above.

The next structural targets are the two base-six overflow cases, reducing
the twelve-step core graph state spaces, and an arithmetic classification
of the still-variable core graphs in the admissible base residue classes.

## 19 October 2026 continuation: variable bases and all-period invariants

This continuation closes the preceding base-six period-twelve question,
adds a complete Lychrel family in base 1286, and derives restrictions that
apply at arbitrary normalized core periods. The previous state-limited
records are retained as historical experiments; they do not supersede
the new proofs.

### Close every base-six period-twelve one-run pattern

For a return `T_b^p(N(k))=N(k+g)` whose single growing constant digit is d,
reversal preserves the integer modulo b-1, while adding g digits changes
the digit sum by g*d. Therefore

```text
(2^p-1)*N(k) = g*d (mod b-1),
gcd(2^p-1,b-1) divides g*d.
```

The [complete derivation](one-run-reverse-automaton.md) retains the unknown
finite boundary contribution and proves that it cannot evade the gcd
condition. It also gives the surviving residue class and proves phase
rotation invariance. In base six this forces growth divisible by five.
Both formerly unresolved alternating period-twelve patterns have growth
six, so the modular obstruction excludes them at every boundary width.

For a complete reproducible certificate, all 4,095 nonzero patterns were
classified again: 3,237 are excluded by the congruence, and all 858
remaining carry graphs exhaust. The surviving growth values are five
and ten, with `C(12,5)+C(12,10)=858` patterns. These graphs are saved in
full, rather than relying on the earlier profile digests.

The independent audit reconstructs every outgoing edge set, checks
reachability and mismatch masks, and independently checks every modular
case. It passes 28,050 complete edge sets and 27,192 edges, using 11,715
distinct whole-high-carry-vector enumerations. Thus the minimum possible
one-run period in base six is now at least sixteen; the period must be
divisible by four and growth divisible by five. Strictly alternating
overflows can occur only at periods divisible by twenty. No general
Lychrel nonexistence conclusion follows.

The initial reverse-graph attempt is also documented: exact predecessor
equations and complete small controls are proved, but both twelve-step
reverse probes reach their 10,000-state limit. They are not used in the
exclusion proof. The modular argument makes further expansion of those
two graphs unnecessary.

```bash
python3 scripts/close_one_run_period_twelve.py
python3 scripts/validate_one_run_period_twelve.py
```

### Classify bounded core widths over every integer base

The [symbolic base method](parametric-core-base-classification.md) keeps
the two folded digit coordinates rational affine in b and the carry bits
discrete. Each path's feasible base set is represented exactly as one
arithmetic progression intersected with an interval. Linear digit bounds,
integrality, and center equalities are enforced without a base cutoff.

A general 2-adic argument proves that, once a path leaves pure padding,
the low-digit slope has strictly smaller valuation than the high-digit
slope. Each step decreases that valuation by two. Hence neither an odd
nor an even center equality can hold identically in b: every accepting
carry path fixes at most one base. Consequently every fixed finite core
width bound permits only finitely many bases. This is a theorem for
arbitrary widths, not an extrapolation from the enumeration below.

The complete enumeration through width eleven gives exactly

```text
2, 26, 50, 146, 482, 1286, 34706.
```

The new bases have minimum widths eight, seven, and eleven respectively.
The older bases 18 and 98 require widths eighteen and fourteen and are
therefore correctly absent. The base-1286 core disproves the apparent
modulus-eight pattern in the earlier finite survey. A separate proposed
doubling sequence `26,50,98,194,386,...` also fails: complete graphs at
194 and 386 have 84 and 188 states respectively and no accepting core.
Both rejected hypotheses and the limiting assumptions are documented.

Independent validation covers 8,025,600 exact domain membership checks,
252 base/depth state-set comparisons, 10,590 numeric states and odd
centers, and 7,023 complete numeric transition sets. All 65 saved
accepting paths and their 253 edges are replayed against the older
digit-loop implementation, including the base-34706 path. The expanded
coefficient recurrence was separately checked over all 65,536 old/new
carry-bit pairs. Root review of the valuation proof and symbolic domain
representation found no missing cancellation or domain case.

```bash
python3 scripts/parametric_core_bases.py --max-width 11 \
  --output results/parametric_core_bases_width11.json
python3 scripts/validate_parametric_core_bases.py
```

### A complete infinite family in base 1286

The accepted width-seven path forces the final center equation
`(1286-b)/256=0` and produces the core
`[322,722,20,528,20,722,322]`. The outer criterion succeeds: modulo
2579, -2 has order 1289, its 85th power is three, and its subgroup
does not contain minus one. Thus the minimum outer prefix width is 1204.
The other new core bases, 482 and 34706, fail the separate outer criterion.

The [full base-1286 proof](base1286-shell-family.md) records all central
words, outer equations, concatenation formulas, and four phase
polynomials. It proves `T_1286^4(A_k)=A_(k+1)` for every k>=1. The even
phase endpoints are `(1,1283)` and odd endpoints `(1285,1284)`, proving
nonpalindromicity at every iteration. The k=1 seed has 2,416 digits;
every digit and its decimal encoding are saved in the certificate.

The generic polynomial engine independently verifies period four and
growth one, with sufficient domain k>=1212. This is kept separate from
the specific word proof's k>=1 domain. Validation checks twenty ordinary
integer transitions, eight polynomial-boundary phases, and four
independent digit-array transitions. A second researcher reviewed the
construction and domain distinction without finding a gap. No novelty,
minimal seed, or decimal-base existence claim is made.

```bash
python3 scripts/certify_base1286_shell.py
```

### Congruences for every normalized core period

The [period-congruence proof](core-period-congruences.md) starts from the
width-independent quotient `F(w)=4w-1 (mod b-1)`. Padding preserves this
residue. Every exact return at radius r therefore obeys

```text
((16^r-1)/3)*(3w-1) = 0 (mod b-1),
w = (-1)^ell (mod b+1).
```

For a given w, write `D=(b-1)/gcd(b-1,3w-1)`. If D is even there is
no permissible radius; otherwise the order of 16 modulo 3D divides r.
In particular `3^v_3(b-1)` divides r. The note explicitly records that
bases with 3 dividing b-1 already fail the outer condition, so this last
bound does not create a possible decimal shell construction.

The two congruences combine into one exact progression. The long-core
generator now uses it before direct short-width checks, separating total
coverage, modular exclusions, and evaluated values. Existing graph edges
and historic unfiltered counts are unchanged. The five new tests include
noncoprime CRT cases, parity, empty cores, exact affine periods, and
exhaustive small integer returns.

The projection is checked on all 67,529 cores in bases 2--12 through width
four. A bounded search at radii 3--6 in bases 14,20,24,36 completes 100
base/radius/width cases covering 447,927,608 original cores, of which only
1,467,198 pass the congruences and need exact iteration. None returns.
Twelve larger cases exceed the per-width candidate budget and are
explicitly unsearched. This supplies no all-width negative conclusion.

```bash
python3 scripts/probe_core_period_congruences.py
```

### Endpoint dynamics for every indefinitely valid core orbit

The [endpoint theorem](core-endpoint-dynamics.md) first rewrites the map
in complement coordinates, retaining the necessary +1 offset. A carry
lemma for an overflowing reverse-add proves that every normalized core
image is nonempty, has last digit d>=1, and first digit d or d-1.
Without padding removal, `d'=2d-e` for a carry bit e. Padding can only
be removed at `d=ceil(b/2)`. Therefore every indefinitely surviving
normalized image has last digit on the halving sequence

```text
ceil(b/2), ceil(ceil(b/2)/2), ..., 1.
```

A positive digit outside that set has an explicit finite failure bound
independent of core width. Digit-one plateaus and resets after padding
remain possible, so the theorem does not exclude all longer cycles.
The natural padding-invariant deficit `(b^ell-w)^2/b^ell` is shown to
move in either direction by two exact counterexamples; it cannot be used
as an unrestricted monotone.

The independent integer checker passes 282,266 complement/domain
comparisons, 143,654 image endpoint checks, and 179,027 forbidden-digit
failure checks. All twelve small positive returns survive the filter.
A separate finite radius-three search covers 1,637,943 original cores,
then 84,812 modular candidates and 9,008 endpoint candidates, with no
return. Root review of the carry lemma, center case, and halving argument
found no missing endpoint case.

```bash
python3 scripts/validate_core_endpoint_dynamics.py
```

### Verification and next structural questions

The complete suite passes all 159 tests. All 81 JSON artifacts and the
compressed core frontier parse successfully with default Python JSON
settings. All 221 local links across the README and 38 research notes
resolve, and the English-only prose scan and whitespace check pass.
Repository derivations and experiment records remain in English. New universal claims are supported
by exact algebra or complete finite graph arguments; resource limits and
finite search domains remain explicit.

Next steps are to use the endpoint restrictions in the unresolved longer
core graphs, study base-six period sixteen with growth five, ten, or
fifteen, and examine how the symbolic base construction changes with
unbounded core width. The bounded-width finiteness theorem means an
infinite accepting-base construction must let that width grow. None of
these open questions is declared resolved by this checkpoint.

## 19 October 2026 continuation: endpoint bounds and actual core termination

### Exclude base-six period sixteen through thirty endpoint states

The [exterior graph](exterior-growth-bounds.md) retains only the last
digit x, leading digit y, and the carry h entering the leading column.
Its exact transitions are

```text
x' = (x+y) mod b,
delta = floor((x+y+h)/b),
y' = 1 if delta=1, otherwise x+y+h.
```

A fixed-boundary return supplies a closed walk, whose overflow sum is its
length growth g. In base six, explicit integer potentials on all thirty
states make the edge costs `3*delta-1` and `1-2*delta` nonnegative after
adding potential differences. Summing over any closed walk proves
`p/3 <= g <= p/2`, independently of boundary width. Tight endpoint walks
show that these two bounds cannot be improved using this graph alone.

At period sixteen, the digit-sum obstruction permits only growth 5, 10,
or 15, whereas the endpoint bounds permit only 6, 7, or 8. Hence every
period-sixteen one-run pattern is excluded. This advances the combined
necessary conditions to

```text
p >= 20, 4 divides p, 5 divides g, p/3 <= g <= p/2.
```

The certificate covers 53,143 modular exclusions and 12,392 endpoint
exclusions, totaling all 65,535 nonzero overflow patterns. The independent
audit reconstructs both complete sixty-edge sets and checks all 120
integer potential inequalities. The earlier first-layer enumeration,
including all 3,112 representatives under phase rotations by four, is
retained as intermediate evidence. No full interior carry graph is
needed for this exclusion.

At period twenty, both conditions allow only growth ten. The endpoint
scan checks all 184,756 patterns through 36,956 bulk-aligned rotational
representatives. Exactly 182 representatives, covering 886 original
patterns, survive. Independent Boolean propagation reproduces this list.
Endpoint survival alone is not an interior carry closure or a Lychrel
certificate. The period-twenty existence question remains open here.

```bash
python3 scripts/certify_exterior_growth_bounds.py
python3 scripts/validate_exterior_growth_bounds.py
```

### Exclude arbitrary-period cycles that meet small normalized widths

The [termination experiment](normalized-core-termination.md) changes the
finite dimension being searched: bound the initial core width, then follow
the actual orbit until failure or exact repetition, allowing later widths
and the potential return period to grow. The endpoint theorem and the
period-independent b+1 checksum give a complete candidate enumeration.
For last digit d in the halving ladder, first digit h in {d-1,d}, and
`s=(-1)^ell`, write

```text
w = h*b^(ell-1) + b*u + d,
u = d-(h+1)*s (mod b+1), 0 <= u < b^(ell-2).
```

This gives disjoint exact middle progressions. Widths zero and one fail
the checksum. No radius-dependent b-1 filter is applied. Every cycle
meeting a checked width must contain one of these candidates, so a
proved finite map-domain failure excludes that candidate at every period.
Repetition gives a cycle; reaching a budget remains explicitly unresolved.

The saved run evaluates 1,264,014 candidates. All resolve before the
1,024-step and 2,048-width orbit limits: 1,263,990 fail the core-map image
width condition, and 24 enter four known cycles. The completed initial
widths are zero through seven in bases 2 and 14, and zero through six in
bases 20, 24, 26, and 36. Four width-seven cases exceed the candidate
budget and remain unsearched.

There is no normalized cycle meeting width at most seven in base 14,
or width at most six in bases 20, 24, and 36. Unlike the older short-core
radius-three checks, these conclusions allow every period and arbitrary
later widths. All cycles meeting the checked widths in bases 2 and 26
are the three binary controls and the known base-26 two-core-step cycle.
Inputs entering a cycle through a preperiod are kept distinct from actual
cycle members.

Some failures occur very late. Base-14 input value 256439, retained at
width seven, completes 364 valid core steps and reaches width 371 before
failure. Analogous deepest failures take 114, 128, 272, and 116 steps in
bases 20, 24, 26, and 36. These are exact terminating examples, not
evidence of an indefinitely growing family. A preliminary 128-step limit
would have left some of them unresolved.

The compressed artifact stores every input outcome. A separate digit
oracle uses complement coordinates `T=C+b*reverse(C)+1`, verifies the
next overflow, and reconstructs the normalized image. It independently
checks all trajectories and exact failures. Candidate completeness is
audited against the full b+1 progression rather than the generator's
middle progression: 44 complete sets, 91,164,552 residue values,
10,091,609 valid digit steps, all 1,263,990 failures, all 24 cycle entries,
and all eight cycle edges pass. The four skipped width cases remain
explicit in both artifacts.

```bash
python3 scripts/search_normalized_core_termination.py
python3 scripts/validate_normalized_core_termination.py
```

### Complete the four previously unresolved radius-three graphs

The [endpoint graph reduction](core-endpoint-graph-reduction.md) closes
the all-width problem at radius three in bases 14, 20, 24, and 36:
there is no width-valid F^6(W)=E^3(W) in any of them. This is a
twelve-step ordinary reverse-and-add core return, with no width bound.
It complements the preceding termination result, which instead allows
every period and bounds only the initial width.

Every normalized cycle absorbs padding somewhere. Rotating it to the
phase immediately before absorption fixes its last digit at ceil(b/2)
and selects one exterior carry state. The raw intermediate phases have
nondecreasing padding depths, so one phase index tracks all unresolved
normalized endpoints. All are exposed by radial depth r. The note proves
this reduction preserves existence after phase rotation, without claiming
equality of the original and restricted core languages.

Grouping input pairs by their sum removes redundant arithmetic. Backward
phase tables then detect states with no possible outgoing arithmetic
edge. Such a state is deleted only after rejecting its odd center and
the incoming edge's even center; otherwise a short accepting path could
be lost. These center-aware checks complete all four reduced graphs:

| Base | Retained states | Retained edges | Certified dead edges |
| ---: | ---: | ---: | ---: |
| 14 | 975 | 974 | 205,904 |
| 20 | 60 | 59 | 22,766 |
| 24 | 72 | 71 | 16,530 |
| 36 | 212 | 211 | 133,206 |

The independent audit checks every retained state's complete edge set
against the older unrestricted generator plus a separate endpoint filter.
It examines 379,721 filtered edges and independently certifies the 378,406
deleted edges by forward phase propagation. All retained vertices are
reachable and expanded; none accepts. Forty-five accepted-word counts
match direct enumeration across 42,138 small words, including five
positive controls. Short cores below the graph warm-up width are checked
separately. Root review of phase rotation, the depth-r frontier, backward
tables, and center-aware deletion found no completeness discrepancy.

Intermediate untrimmed and resource-limited graphs are preserved. The
binary radius-three positive-control graph completes, while base 26
recovers its known return before its budget. This does not classify
primitive twelve-step cycles in those control bases.

Reproduction uses scripts/endpoint_pruned_core_returns.py with bases
14,20,24,36, radius three, 100,000 states, and 30 seconds per graph, then
scripts/validate_endpoint_pruned_graphs.py. The note links every artifact
and gives the exact commands.

### Classify the base-six maximal-growth endpoint language

At the remaining period twenty, the only possible growth ten attains
the upper bound g=p/2. Every nonnegative reduced edge cost must then
vanish individually. The [equality-language proof](exterior-equality-language.md)
classifies the resulting zero-cost graph: thirty labelled edges, only
seventeen on cycles, in components with eight and two states.

Every cyclic overflow word is strictly alternating or a rotation of a
nonempty concatenation of atoms W(a,t)=0(01)^a0(01)^t11, with
a in {0,1} and t>=0. The explicit transition table proves both directions,
retains parallel high-carry choices, and yields a lossless first-radial-layer
reconstruction. For period twenty, sum(2+a_i+t_i)=10 gives 125 anchored
words; their rotations give 884 nonalternating words. Including the two
alternating words recovers all 886 previously enumerated patterns and all
182 bulk-aligned representatives.

Their primitive overflow periods split into 168 representatives at period
twenty, eight at ten, four at four, and two at two. A short overflow period
does not force a short full family period, so none is discarded using
earlier period bounds.

The independent audit reconstructs the tight graph, determines recurrent
edges by separate reachability, and directly enumerates all 886 closed
twenty-step words. It agrees with the grammar, its generating function,
and all representative witnesses. The new tests exhaust smaller even
periods through twelve and compare every first-layer carry, buffer, and
mismatch output at periods four and eight. No deep interior graph is
expanded and no full period-twenty family is asserted.

Reproduction: scripts/classify_exterior_equality.py and
scripts/validate_exterior_equality.py.

### Resolve controlled carry pumping instead of extending the width cutoff

The [carry-pumping study](core-base-carry-pumping.md) distinguishes a loop
in the complete numeric state from one in only the carry bits. Inserting
an actual state loop repeatedly preserves acceptance at its original
base; the earlier one-base-per-carry-path theorem then prevents that
word from accepting at another base. This explains why the existing
within-base loops do not automatically generate infinitely many bases.

The carry-bit graph of the 65 saved width-eleven accepting paths has
52 vertices, 67 edges, and six simple cycles. Inserting these cycles at
compatible positions gives exactly 129 controlled templates. Eighty
are actual state loops, 38 acquire an infeasible repeated prefix, and
three have a finite base domain before repetition. The eight remaining
32-repetition survivors reduce to one affine self-loop. After translating
its fixed point, the quadratic form Q(u,v)=4u^2-2uv+4v^2 is invariant.
Exact center equations turn this into a finite divisor equation or a
quadratic norm bound, leaving only base two; one inserted repetition
then makes the suffix infeasible. All eight are therefore resolved for
arbitrary repetition counts.

One tempting extension of the base-1286 prefix is excluded explicitly:
the fourth added edge forces both b>=25862 by integrality and b<=528 by
digit nonnegativity. The note records all intervening affine digits and
congruence domains. All 129 templates fail as methods of producing
infinitely many different bases, but other carry patterns and other
width-growth rules remain unexamined. The initial bounded artifact is
retained separately from the final analytic classification.

Reproduction: scripts/probe_core_carry_pumping.py.

The independent checker scripts/validate_core_carry_pumping.py derives
all three suffix center forms through separate coordinate recurrences,
verifies the invariant and every norm/divisor identity with rational
arithmetic, and compares 131 distinct symbolic edge cases in 571 numeric
domain samples. These finite samples audit implementation; the universal
repetition exclusions rely on the algebra and failed-domain proofs.

### Strengthen the outer-base arithmetic through quadratic characters

The [character proof](outer-quadratic-obstructions.md) applies Jacobi
symbols to the required congruence 3=(-2)^j modulo 2b+7. When
b=6 modulo 12, the modulus is 19 modulo 24, giving Jacobi signs +1
for -2 and -1 for 3, a contradiction. The full outer shell therefore
requires b=0,2,8 modulo 12. Intersecting with the independent exact
two-core-map condition leaves only b=2 modulo 12 for the compatible
four-step shell architecture. This does not exclude isolated core
returns such as base 18, whose outer equations fail.

Prime factors refine the obstruction: factors 17 or 19 modulo 24 are
forbidden, and factors from residues 5 or 7 impose an exponent parity
incompatible with factors from residues 13 or 23. Each forbidden prime
excludes an entire progression of bases. Using the standard divergence
of reciprocal primes in a reduced residue class and the Chinese
remainder theorem proves that compatible outer bases have natural
density zero. The analytic-number-theory input is stated explicitly;
the result is compatible with the earlier infinite sequence of outer
bases and says nothing about other Lychrel architectures.

The character tests agree with all 10,000 even-base decisions in the
existing survey through base 20,000; 5,796 prime-character evaluations
agree with independent Euler-criterion calculations. No new base scan
is needed. Root review checked the quadratic invariant, its norm bounds,
the character table, and the density argument without finding a gap.

Reproduction: scripts/check_outer_quadratic_obstructions.py.

### Verification and remaining structural questions

The full suite passes 172 tests. All 92 JSON artifacts and seven compressed
JSON artifacts parse with default Python settings. All 279 local links
across 45 Markdown files resolve. The English-only prose/code scan and
whitespace check pass, retaining an intentional LaTeX escaped space in an
earlier proof. New mathematical claims have exact algebra or complete
finite-graph certificates, with separate arithmetic audits as described
above. The source archives preserve intermediate failures and resource
limits alongside the final results.

The next core period in bases 14, 20, 24, and 36 is radius at least four,
or at least sixteen ordinary reverse-and-add steps in this architecture.
Any such cycle must also avoid the small initial widths excluded by the
termination proof. For base-six one-run families, period twenty with
growth ten remains the first unresolved case; the exact endpoint grammar
now provides its exterior structure, but the interior carries still need
to close. Across varying bases, new carry patterns or a different rule
for growing core width are needed beyond the 129 controlled templates.
No new infinite Lychrel family or decimal existence result is established
at this checkpoint.

## 19 October 2026 continuation: universal lifts and uniform block induction

This checkpoint adds a positive construction theorem and closes two
previously unresolved structural cases. Earlier sections record the
knowledge and limits at the time of each experiment; their older minimum
periods are superseded below. All claims remain specific to their stated
core or boundary architecture.

### Extend every returning core by two universal blocks

The [universal lift proof](universal-core-lifts.md) starts from any valid
four-word chain W,Z,F,Y of widths ell,ell+1,ell+1,ell+2. Its two core
blocks are W 0 complement(F) M and W 00 complement(W) MM, where M=b-1.
Each has three companion phase blocks. Repeating the corresponding
blocks n times before the original tails preserves all four exact core
equations for every n>=0. Their common block widths are 2ell+3 and
2ell+4, respectively.

The discovery began with a 17-edge complete-state loop in base 1286,
found after 713 visited states. Its digits exposed the complement form
already present in the base-26 construction. Recognizing the second
base-26 block suggested the second universal formula. The finite search
is preserved as discovery evidence, rather than used to prove universality.

For r=b^L and S_n=(r^n-1)/(r-1), concatenation and fixed-width reversal
are affine in S_n. Every chain equation splits into its original
constant identity and one block coefficient identity. The note gives
all block values, their reversals, and all eight coefficient reductions.
The displayed words themselves ensure every required width bound.
Eight independent free-polynomial reductions verify the unrestricted
algebra, followed by 520 coefficient comparisons and 520 direct lifted
core checks across all 65 stored source paths.

The two block types may also be mixed in any palindrome over symbols
A and B. Reversal preserves that symbol sequence even though the block
widths differ. The telescoping identity for total length separates its
two block contributions, each governed by its already proved coefficient
identity. Another 390 direct checks audit mixed words. Palindromicity is
a sufficient construction rule, not a necessary condition for all cores.

For base 1286, the lifted core widths are 17n+7 and 18n+7. The existing
outer shell gives T^4(A_(k,n))=A_(k+1,n) for all n>=0 and k>=1.
Unequal endpoint digits exclude a palindrome at every phase. Counting
maximum digits before the first core digit recovers k, and core length
recovers n, proving literal independence of the two parameters. The
mixed-block alphabet is prefix-free and similarly decodable. A separate
invariant comparison excludes equality with a rescaled original
polynomial tail for nonempty lifts; disjoint numerical orbits are not
claimed. Ninety-six complete shell transitions pass both integer and
digit-array addition checks. Root review checked the word reversals,
mixed-symbol argument, domain bounds, injectivity, and tail invariant.

This is an infinite family extension within existing accepting bases.
It does not produce a new base, decide how many bases accept, or assert
literature novelty. Reproduction: scripts/certify_universal_core_lifts.py.

### Reverse arbitrary fixed repeated words exactly

The [periodic-word coefficient method](periodic-polynomial-orbits.md)
extends the old integral polynomial engine to rational coefficients
compatible with repeated words of a specified width h. Set B=b^h and
q=B^k. A finite origin shift clears permitted base factors from the
nonconstant denominators. The remaining denominators divide B-1, and
P(1) being integral is the exact integrality condition for this progression.
Unsupported denominator classes are rejected without a nonexistence claim.

Low-first rational carries express each block as lambda*q+C. Its
eventual word is a repeated h-digit word followed by a fixed-width tail.
Reversing that word in base b gives an exact affine formula alpha*q+beta;
base-B digit reversal would be incorrect for a nonsymmetric word such
as 12 or a zero-padded word such as 01. The note derives the normalization,
block reversal, and whole-polynomial coefficient formulas, including
borrow cases, integral negative blocks, and leading-zero words.

Every parameter-origin change rescales all earlier phases. The explorer
uses one common domain, exact palindrome root bounds, and equality of
every coefficient for a scaled return. It does not extrapolate the old
constant-drift theorem to these new rational classes.

The first search covers 7,804 distinct templates u U^k v V^k z in bases
3,4,6,10,14, using word widths one and two and the finite alphabets stated
in the proof. At 32 exact transitions, 4,729 have an identically palindromic
phase on their reported domain, 3,071 remain unclosed, and four certify.
There are 114,933 scalar reversal comparisons at the final common bounds.
All four successes enter exactly 320q^2-20q after two steps: they are
predecessors of the known base-four family. The h=2 twelve-step periods
reflect parameter resampling of the same six-step mechanism.

An independent audit checks four full coefficient returns, 132 phase
reversals at three parameters, and four seed entries through two cycles.
A separate review deliberately shifts 54 inputs in bases 6,10,12 across
word widths one through three and degrees one, two, four. It checks
162 boundary reversals and 322 common-domain phase reversals, covering
the supported-denominator normalization that the discovery inputs alone
do not stress. Both audits pass. Reproduction uses
scripts/probe_periodic_polynomials.py, scripts/validate_periodic_polynomials.py,
and scripts/review_periodic_supported_denominators.py.

### An exact preimage language closes the radius-four core graphs

The [image-language proof](core-image-language.md) recognizes all
fixed-width outputs z+R(z)+1 without overflow. For outside carries
(alpha,beta) and output pair (low,high), the next two carry bits are
forced by divmod(high-low+alpha+b*beta,b). A digit-sum range check and
an exact center condition make this necessary and sufficient. The number
of preimages is the product of the admissible input-pair counts.

Padding a word with high digit b-1 and low digit zero returns the
recognizer to its initial state and multiplies its preimage count by b.
Thus stripping core padding preserves image membership. Every normalized
recurrent core satisfies this necessary condition, at any return period.
At each radial layer at most two matching high digits remain possible.

Adding these virtual carries to the existing return graph completes the
radius-four cases in bases 14,20,24,36. Their retained state counts are
547,102,108,77, respectively; none accepts. Every matching high digit is
paired with the preceding stored low digit, accounting for the shifted
reversal. Odd and even centers are checked separately before any dead
edge can be removed. Root review checked this alignment and the padding
argument.

The independent audit verifies 288,353 exact output multiplicities,
20,140 padding identities, all 834 retained graph states, all 99,214
filtered candidate edges, and 98,384 deleted-edge certificates. Thirty-six
accepted-count comparisons against 5,300 literal words preserve nine
positive controls. Widths zero through six reuse the previously audited
arbitrary-period termination theorem, with an explicit checked source
hash and width coverage. No short-width gap is filled by an orbit cap.

The result excludes F^8(W)=E^4(W) at every width. Combining radii one
through four leaves radius at least five, or at least twenty ordinary
reverse-and-add steps, in these four bases and this architecture.
No radius-five budget increase is part of this checkpoint. Reproduction:
scripts/image_filtered_core_returns.py with radius four, then
scripts/validate_core_image_language.py.

### Exclude base-six one-run period twenty by an all-width induction

The [block-induction proof](exterior-block-period-twenty.md) closes the
case left by the maximal-growth endpoint grammar. Period twenty requires
growth ten. Track low and high blocks (X,Y) of width m, allow either
incoming middle carry h, and compute the next blocks exactly from
X+R_m(Y) and Y+R_m(X)+h. Extending both blocks by an inner digit pair
(u,v) projects to the previous graph with high carry floor((u+v+h)/6).
Only edges lying on a closed twenty-step walk are retained, by checking
a nineteen-step return path. This pruning preserves shorter primitive
walks repeated to length twenty.

Three-digit blocks already reduce all 182 aligned endpoint patterns
to the two alternating patterns. At width twelve the full graph has
1,356 states and 2,148 edges. Its next graphs are obtained by inserting
complementary digits (0,5) or (5,0) at depth six, selected by one of six
outer-block classes. Finite agreement of these graphs suggested the
structure but is explicitly not the proof of its persistence.

Inserting n extreme digits writes every candidate block and its reversal
as A*6^n+C. The complete next-width graph has 48,816 affine candidate
templates and 77,328 candidate edges. Four integer inequalities per
sum prove constant carries for Q=6^n>=36. All slopes lie on a 6^6
lattice, while constant differences are less than 3*6^7. Because
36*6^6>3*6^7, an unmatched affine output cannot accidentally equal a
candidate at some later width. Exact coefficient comparison is therefore
complete throughout the domain.

Twenty-step pruning of this symbolic graph reproduces the same graph
with one further insertion. The selected insertion classes agree under
the inverse mapping because the outer six digits do not change. An
independently regenerated width-fourteen graph supplies the induction
base. This proves the block description for every width at least fourteen.
Choosing a depth beyond both fixed boundaries of a hypothetical one-run
family forces its equal bulk digits to be an unequal complementary pair,
a contradiction. Boundary widths are unrestricted.

The implementation-independent audit regenerates fourteen complete
finite graphs, 203,652 finite candidates and 326,916 edges, then every
affine candidate, 195,264 carry-range checks, the collision bound, and
the induction. These range checks contain 781,056 individual affine
inequalities. New tests also compare the block rule against literal
integer addition, check temporal pruning, and reject a corrupted graph.
Reproduction: scripts/certify_exterior_block_twenty.py and
scripts/validate_exterior_block_twenty.py.

The [separate mathematical review](exterior-block-period-twenty-review.md)
found no remaining gap in projection, exact-period pruning, affine
separation, insertion consistency, or the arbitrary-boundary argument.
Its supplementary script checks 319,408 literal column projections,
3,180 exhaustive small-graph/period combinations, 2,712 inserted states,
4,296 labelled inserted edges, and 1,356 class comparisons. The complete
independent validator was rerun and its source hash agrees with the
review. Reproduction: scripts/review_exterior_block_twenty.py.

Consequently a base-six one-constant-run cycle must satisfy p>=24,
4|p, 5|g, and p/3<=g<=p/2. At p=24 only g=10 is permitted by these
filters; this next case is unresolved. Complementary growing interiors
and other block languages remain outside the exclusion.

### Verification and the next structural questions

The full suite passes 183 tests. All 100 saved JSON artifacts and eight
compressed JSON artifacts parse, and all 321 local links across 50
Markdown files resolve. Three new certificate/audit source-hash checks
pass, and the repository prose/code scan finds no Chinese text.
Whitespace checks pass, retaining
the previously documented intentional LaTeX escaped space. The proof
artifacts and independent reviews record their exact domains and source
dependencies. None is a formally verified theorem-prover kernel.

For base-six period 24 and growth 10, the upper-potential reduced costs
sum to p-2g=4 by telescoping. Since each reduced cost is a nonnegative
integer, a candidate closed walk has at most four positive-cost edges,
counted with multiplicity. This is the next structural constraint to
exploit. Restricting every edge to the zero-cost graph used for period
twenty would be incomplete at this next period. No period-24 exclusion
or full family certificate is asserted here.

For new accepting bases, the universal lifts explain unlimited core
growth within one base but do not move between bases. The earlier
one-base-per-carry-path and controlled-pumping obstructions still require
new carry patterns or another construction. The new periodic-word engine
also enables experiments with nonconstant repeated interiors without
discarding leading zeros or relying on fitted reversals. The positive
base-1286 closure theorem and the two completed negative mechanisms are
the mathematical outcomes of this checkpoint; the decimal existence
problem remains unsettled.

## 19 October 2026 continuation: primitive lifts and periodic interior constraints

The preceding checkpoint made concrete progress: it added a universal
positive construction, exact periodic-word reversal, and two all-width
negative results. This continuation examines which enlargements can
change a mechanism, rather than treating a larger finite search as an
infinite proof. Repository prose and intermediate derivations remain
English; chat continues in Chinese.

### Prove that lift B cannot repair a failed core

The [inverse lift theorem](core-lift-normal-form.md) strengthens the
previous forward construction to an equivalence, including intermediate
width domains. For B_n(W)=(W00 complement(W) MM)^n W, a positive affine
factor a sends each source expression to its lifted expression plus
an explicit offset. The two image-width margins scale exactly by a,
and the final return defect does too. Thus every failed domain or failed
return remains failed after lifting, at arbitrary base, width, and n.

Appending 00 converts the operation to an odd alternating power of
S=W00 and complement(S). Composition multiplies odd exponents:
B_m(B_n(W))=B_(2mn+m+n)(W). Take the ordinary primitive word root of
S complement(S). Its power exponent must be odd, since a half-length
shift complements every digit and cannot fix the final zero pair.
Splitting that root in half recovers a unique shorter source ending in
00. This proves a unique lift-B primitive normal form, computable in
linear time. The claim does not quotient lift A or arbitrary core maps.

The exhaustive implementation check covers 3,471 source words in bases
2--10 and widths zero through three, with three positive lift counts
each. All 10,413 domain/return outcomes agree, including 10,407 rejected
cases; 5,202 available return-defect calculations have the proved factor.
Primitive-root and composition checks also pass. Root review checked
the domain implications, the odd exponent argument, and the empty-word
case. No new accepting base follows, but a shortest accepting core must
be primitive under this operation. Reproduction:
scripts/core_lift_normal_form.py.

### Derive periodic interior dynamics and an all-base two-digit obstruction

The [periodic interior proof](periodic-bulk-dynamics.md) tracks both
growing regions in radial coordinates. Their raw digit sums agree,
but carries run in opposite directions. Each directional period map
is either constant or the identity, so the actual carries settle to
a periodic solution away from finite boundaries. A full-numeral
overflow rotates only the high-side output by one radial position.

At period two, the unique directional solutions have equal unshifted
outputs unless every raw sum is b-1; that exceptional case already
gives constant outputs. Overflow therefore produces either constants
or a word paired with its swap. The latter has constant raw sums on
the next step and becomes constant as well. Constants form an absorbing
set. Every positive-growth closed walk contains an overflow, so every
recurring phase must have constant outer interiors. Both paired
interior periods are assumed to divide two; other interior periods
are outside this theorem.

The nonconstant zero-growth cycles are also classified exactly. Their
two radial words agree, and their word value follows x->2x modulo
b^2-1. The periodic residues are exactly multiples of the largest power
of two dividing that modulus. Including the four extreme constant
pairs gives oddpart(b^2-1)+3 recurrent states. The nonconstant count is
oddpart(b^2-1)-oddpart(b-1), and all their recurrent edges have zero
overflow. These bulk cycles do not provide cycles of increasing integers.

This theorem shows why two-digit template repetitions cannot sustain
a new two-word periodic-interior mechanism. It allows transients into
the previously known constant-run mechanisms, including the four
predecessors found in the preceding checkpoint. It restricts only
the outermost paired regions when more than two growing regions occur.

### Use three-digit bulk cycles to target a new finite search

The directional identity used above fails at word width three.
Complete bulk graphs in bases 2--7 have 34,64,366,190,1370,876 recurrent
states and contain positive-growth nonconstant cycles. Every saved
cycle includes its carry and overflow labels. These necessary cycles
leave the finite boundaries unsolved.

Synchronizing bulk and actual endpoint graphs on the same overflow
bit leaves 50,134,1122,464,7138,3870 recurrent product states. The search
selects nonconstant states with a one-digit leading boundary in
{1,b-1}, trailing boundary in {0,1}, and middle digit in {0,1,b-2,b-1}.
The exact radial-to-word alignment is derived and checked by literal
concatenation. This yields 9,852 distinct three-digit templates, each
explored for at most 32 exact coefficient transitions.

There are no successful full scaled returns: 3,298 inputs reach an
identically palindromic phase on their reported domain and 6,554 remain
unclosed. All 218,199 phase reversals agree with scalar arithmetic at
the final common bounds. These finite outcomes do not exclude longer
boundaries, later returns, or seeds omitted by the recurrent-state filter.
In particular, rejecting a starting bulk state does not rule out its
eventual entry into a different recurrent bulk state.

Independent cyclic carry enumeration checks 43,769 raw sum words.
A separate Tarjan implementation regenerates 243,847 width-two states
and 496,664 edges, every saved width-three graph, all joint endpoint
graphs, and exactly the selected 9,852 input templates. Literal finite
integer tests also check the bulk transition, absorption, and a width-three
positive-growth counterexample. A first test sampled too close to its
fixed prefix; its corrected margin accounts for both carry settling and
the overflow shift, as documented in the proof.

Reproduction: scripts/analyze_periodic_bulk.py,
scripts/probe_three_digit_interiors.py, scripts/validate_periodic_bulk.py.

### Resolve finite period-24 boundaries without claiming all-width closure

The [period-24 proof](exterior-block-period-twenty-four.md) tracks exact
temporal length and total growth simultaneously. The certified upper
potential gives total reduced cost 24-2*10=4. Exact cost-indexed
reachability retains an edge precisely when it has a 23-step return
path with the complementary cost. The fourteen-state endpoint core has
twenty-eight labelled edges: twenty-four cost zero and four cost one.
Consequently each admissible walk uses exactly four unit-cost edges.
There are 6,623,232 rooted carry-labelled walks, not that many distinct
overflow words or cyclic classes.

Lossless paired-block lifting completes widths one through 32. The
width-32 graph retains 8,615 states and 13,496 edges. An exact interface
test against the constant bulk requires the low outgoing and high
incoming carries to equal floor(2d/6); on overflow, the discarded high
digit must also equal the next bulk digit. This test is necessary and
sufficient for one transition with equal-width finite boundaries.
All period-24/growth-10 constant-bulk closures through width 32 are empty.

Thus both fixed boundaries in every recurring phase cannot all have
width at most 32. The width hypothesis must hold in every recurring
phase; bounding only the initial phase is insufficient. This is not an
arbitrary-width exclusion. Absorbing adjacent bulk digits into short
boundaries proves the stated common-width scope.
Root review checked the carry condition, the discarded overflow digit,
and this quantifier distinction.

The declared next-width cap is 300,000 candidates. Width 33 would need
36*8615=310,140, so it was stopped before construction. Counts fluctuate;
neither their temporary decline nor the empty finite bulk closures is
treated as an induction. An independent implementation tracks overflow
growth directly, auditing 3,381,762 candidate states, 5,363,880 candidate
edges, and 89,974 bulk-compatible phase edges, including the endpoint
walk count and stopping arithmetic. Five focused tests pass.

Reproduction: scripts/certify_exterior_block_twenty_four.py and
scripts/validate_exterior_block_twenty_four.py. The next structural
question is how four unit-cost edges can be connected through long
zero-cost segments, rather than merely increasing the width cap.

### Count and separate the positive base-1286 mixed families

The [tail-separation proof](base1286-mixed-tail-separation.md) upgrades
the earlier comparison against the original seven-digit family to a
pairwise result across every constructed block-symbol palindrome.
The even-phase invariant is J=(b^ell-w)^2/b^ell. Equality for two widths
ell and ell+d forces the ratio of their positive deficits to be b^(d/2).
Since b=1286 has odd valuation at two, rationality requires d even.
Writing d=2t gives exactly W_2=(b-1)^t W_1 0^t.

Every constructed W begins and ends in 322, and its other even-phase
core F begins and ends in 643. Neither permits nontrivial such padding;
the different leading digits also separate the two phase types. Both
phase block alphabets are prefix-free, so distinct symbol palindromes
give distinct words. Odd phases have negative constant coefficients
and cannot match the positive even-phase constant under positive
parameter scaling. Therefore distinct constructed cores give inequivalent
exact polynomial tails, including phase rotations and whole-cycle delays.
No numerical-orbit disjointness claim follows.

Matching symbol pairs contribute lengths 34 or 36, and the optional
center contributes zero, 17, or 18. The exact core-width generating
function is x^7*(1+x^17+x^18)/(1-x^34-x^36). For k=1 seed widths,
multiply by x^2409. This counts this proved subset, not all Lychrel
numbers in the base. Forty-five symbol palindromes produce 90 distinct
even-phase invariants; every width count through 133 agrees. Root
review checked the invariant-to-padding implication and both phase
decoders. Reproduction: scripts/check_base1286_tail_separation.py.

### Search a provably lift-irreducible subclass over unrestricted bases

Every nontrivial universal lift starts with W followed by zero and
ends with M followed by W. A palindrome would first force the outer
copies of W to agree under reversal, then require 0=M. Thus no such
lift or ordinary shell padding produces a palindromic core. This
provides a new subclass for seeking bases beyond the positive lifts.

The [restricted all-base classifier](irreducible-palindromic-core-bases.md)
uses the palindrome equality in the exact folded carry equations.
It forces the last carry pair to swap at every step. The pair stays
unequal, excluding every even-width palindromic return. Only six next
carry bits remain free, reducing the branch alphabet from 256 to 64.
The base domains are still exact affine congruence/interval domains;
the search has no numerical base cutoff.

Exhausting odd widths through 21 gives precisely bases 2,50,1286,
with minimum palindromic widths 3,7,7. It processes 24,557 state/layer
pairs and 24,554 legal edges. Identical state/domain pairs are merged,
and only finite domains consisting entirely of already witnessed bases
are discarded; two states meet that safe existential pruning rule.
This does not classify nonpalindromic cores beyond the previous
unrestricted width-eleven result.

The hoped-for new base does not appear. The new invariant and complete
restricted classification are retained, including this failed discovery
hypothesis. A separate numeric carry solver filters actual digit equality
instead of assuming the symbolic swap rule. It checks 103 selected
bases through width 21 and compares 49 accepted-word counts against
11,837 directly enumerated palindromes. Root review checked the forced
swap, even-center obstruction, domain pruning, and witness reconstruction.
Reproduction: scripts/classify_palindromic_core_bases.py and
scripts/validate_palindromic_core_bases.py.

### Characterize exact normalized images and close radius five

The [exact-image proof](core-exact-image-language.md) writes the two
core additions as t=c+R(c)+1, z=complement(t), F(w)=z+R(z)+1,
where c is the input complement padded with a leading zero. The old
four-state H recognizer fixes the intermediate digit-pair sum; a
subset of four first-addition carry states then determines every
possible pair difference. Parity, digit ranges, and exact center rules
give necessity and sufficiency, not just another necessary filter.
The deterministic folded recognizer has at most 64 states.

For the output-padding pair (high,low)=(b-1,0), its four first-layer
carry transitions can be solved uniformly in the base. In even bases
the reachable subsets saturate to all four carry pairs after three
padding pairs. In odd bases the two off-diagonal states are already
stable after one pair. The initial leading-zero restriction is checked
before this saturation. Consequently E^s(W) has a raw F predecessor
for some s>=0 if and only if E^3(W) does in an even base, or E(W)
does in an odd base. A normalized target of width n therefore needs
a predecessor of width at most n+5 or n+1, respectively.

An exploratory equality between this language and H-images through
width four suggested a possible shortcut. The width-six word 001101
disproves it in every even base. It has exactly two H preimages and
passes the old endpoints and base-plus-one checksum, but the first-layer
subset ends off-diagonal at its even center. Thus it has no normalized
F predecessor at any width. The failed conjecture and all subset steps
are recorded explicitly.

Only after proving this stronger invariant was a capped radius-five
experiment run. Its four complete graphs in bases 14,20,24,36 retain
respectively 3,635, 748, 531, and 505 states, with no accepting centers. Widths below nine
reuse the previous arbitrary-period theorem where available; remaining
widths seven and eight are exhaustively generated from the exact image
language, checksum-filtered, and tested by scalar core arithmetic.
Their declared candidate and time caps were not reached.

The result is F^10(W)!=E^5(W) for every core width in these bases.
Combining radii one through five raises the next possible radius to
six, or ordinary period 24, within this shell-core architecture.
The new short-width computations are fixed-radius results and do not
extend the earlier arbitrary-period termination theorem.

The language audit checks 634,212 output multiplicities against 75,800
raw predecessors, 6,396 literal transition sets, padding saturation in
bases 2--100, and complete normalized membership comparisons. The
separate graph audit checks all 5,419 retained states, 1,907,544 filtered
edges, 1,902,129 dead-edge certificates, 805,468 short image candidates,
and 61,131 scalar short-width returns. All nine positive controls survive.
Independent conceptual review and root review found no gap in complement
conversion, saturation, centers, phase alignment, or short-width coverage.
No radius-six experiment was started.

Reproduction: scripts/validate_core_exact_image.py,
scripts/exact_image_filtered_core_returns.py with radius five and the
documented caps, then scripts/validate_exact_image_core_graphs.py.

### Verification and open directions

The full suite passes 196 tests. The periodic-bulk theorem also received
a separate conceptual review and targeted checks in bases through
1,000,003, without repeating the complete small graphs. Its opening
scope was clarified to require both outer interior periods to divide two.
All claims above retain their exact structural, period, and width limits.

The final repository audit parses all 112 JSON artifacts and nine compressed
JSON artifacts. All 369 local Markdown links across 57 documents resolve,
including links with multiline labels. The scan of those documents and
146 Python files finds no Chinese text or unexpected trailing whitespace;
the previously documented LaTeX escaped space is preserved. Seven source
hash comparisons bind the new bulk and radius-five audits, the period-24
audit, the targeted bulk review, and their recorded dependencies to the
files actually checked. All comparisons agree.

There is still no new accepting base at this checkpoint. New-base work
can now avoid lift-B repetitions and distinguish palindromic irreducibles
from the rest. Three-digit interiors pass bulk constraints that two-digit
ones cannot, but need stronger boundary synthesis than the one-digit
templates tested here. For arbitrary normalized core cycles, repeated
exact-image intersections are a possible next invariant; the current
language decides only the existence of one predecessor. At base-six
one-run period 24, the four unit-cost endpoint transitions provide a
concrete route toward an eventual all-width argument. These remain
research questions, not completed exclusions or existence proofs.

## 19 October 2026 further continuation: growth potentials and boundary synthesis

The preceding goal turn made verified progress; this continuation starts
from its existing artifacts rather than repeating its template searches.
The immediate positive-construction target is three-digit periodic
interiors with exact finite boundaries. In parallel, the core work asks
whether multiple predecessor conditions provide a strict hierarchy and
whether palindromic carry branching admits a smaller exact recurrence.

### Derive sharp endpoint growth bounds uniformly in the base

Exact minimum/maximum cycle-mean calculations initially found lower
endpoint growth 1/(1+floor(log2(b))) and upper growth 1/2 for every
examined base from five onward. Bases two, three, and four have upper
rates 1, 2/3, and 2/3. These observations led to a proof, rather than
to a finite-base extrapolation.

The [universal endpoint theorem](universal-exterior-growth.md) reduces
an endpoint pair (x,y) to s=x+y. A nonoverflow edge gives s'=2s+h.
An ordinary overflow gives s'=s-b+1; the exceptional high-only overflow
at s=b-1,h=1 gives s'=b. The lower potential -floor(log2(s)) proves
L*g-p>=0, with L=1+floor(log2(b)). Its ordinary-overflow inequality
is checked separately below and above the next binary threshold.
The binary expansion of b provides a sharp L-step, one-overflow walk.

For the upper bound, simply using floor(log2(s)) fails at the exceptional
edge b-1->b. The successful potential is floor(log2(s)) below b and
1+floor(log2(s-b+1)) at or above b. Ordinary overflows lower this by
exactly one, and nonoverflows raise it by at most one. The exceptional
edge has the required drop precisely for b>=5. This proves p-2g>=0;
small explicit tables give 2p-3g>=0 for b=3,4. All upper bounds have
exact endpoint witnesses. Sharpness is claimed for the necessary graph,
not for realizable full trajectories.

Keeping the initial and final potential terms also proves finite-path
bounds, hence an asymptotic growth interval for every positive integer
trajectory continued through palindromes. It does not establish a
limiting rate or non-palindromicity. Independent conceptual review
clarified that n_0>0 is required; the zero trajectory is stationary.

For a sole constant growing digit coprime to b-1 in an even base,
the previous digit-sum theorem forces growth to be a multiple of b-1.
The new upper bound then requires p>=2(b-1) when b>=6, rounded up to
a multiple of ord_(b-1)(2). The resulting minimum permitted periods
include 18,36,40,54,60 in bases 10,14,18,20,26. The decimal statement
covers digits 1,2,4,5,7,8 and leaves the 3/6 bulk orbit separate. None
of these arithmetic bounds asserts that the first permitted period
has a finite-boundary construction.

A concrete false lead is also resolved: the same nonconstant width-three
bulk cycle exists in every base, with seven steps and six overflows.
Its rate violates the universal bound in every base >=3. At base two,
endpoint states alternate, so period seven is impossible. That parity
argument alone would leave even repetitions open. The independent review
supplied the stronger labelled argument: every zero-overflow edge starts
at the same endpoint state, while the repeated word 1111110 puts two
zeros seven steps apart. This excludes every repetition in base two too.
Other three-digit bulk cycles are not excluded by this example.

The generator checks 138,780 scalar edges: all edges in bases 2--256
and selected binary-threshold edges in twelve large bases up to 2^127+1.
An independent script imports no package implementation. It reconstructs
174,720 full endpoint edges in bases 2--64, computes exact rational cycle
means, replays 3,038 sharp-witness steps, checks the first sixteen binary
pattern repetitions, and validates 31 one-run period-bound rows. Three
focused tests compare actual integer additions and check large-base and
invalid-domain cases. Reproduction: scripts/certify_universal_exterior_bounds.py
and scripts/validate_universal_exterior_bounds.py.

### Close finite periodic interfaces without bounding the temporal period

The [periodic boundary construction](periodic-boundary-synthesis.md)
keeps a common exterior block width m and the actual radial phase of
both periodic words. Its exact interface conditions are that the low
block supplies the periodic low carry, the high block receives the
periodic high carry, and on overflow the discarded high digit equals
the successor high bulk digit at depth m. Merely synchronizing the
overflow bits does not enforce these conditions.

Graph lifting keeps all edges on positive-growth closed walks of the
unrestricted exterior/bulk product. Interface filtering is applied
only after a width has been completed. Using a filtered empty graph
as the parent of the next lift would incorrectly exclude wider finite
boundaries, so those two graphs are kept separate.

Every compatible interface graph is acyclic through common boundary
widths 8,7,3,4,2,2 in bases 2,3,4,5,6,7, respectively. Saved integer
ranks strictly increase on every compatible edge, proving absence of
all cycles without a temporal-period cap. Both outermost growing
interior periods must divide three, at least one must be nonconstant,
and both boundary widths must be bounded in every recurring phase.
The middle has no width bound and can contain further growing regions.
Arbitrarily wide exterior boundaries remain unresolved.

The requested width limit was eight and the candidate-state cap per
lift was 300000. Base two reaches the width limit. The other next lifts
would require respectively 827550,367392,841800,1399680,1031352
candidate states and were not built. Nonempty unrestricted graphs
remain at each frontier; no stabilization was inferred.

The exact center map was derived for future compatible cycles. For
balanced repeated blocks, the center addition is C+R(C)+c_m, its
outgoing carry must be d_m, and an overflow prepends one known high
bulk digit. After sufficient outer-cycle repetitions, closure requires
the center to become H^s C L^s. The coefficient conversion preserves
the same parameter, allowing the existing verifier to check a positive
candidate. A known binary four-step family passes this construction.
No new center search was needed here because the exterior interfaces
already fail.

The independent validator reconstructs all 26 completed graphs using
Tarjan components and literal cyclic carry enumeration, checking
1329798 candidate states, 2578500 candidate edges, and 87605 strict
rank inequalities. Four focused tests check actual finite-word sums,
center alignment, graph caps, and the positive control. Root review
confirmed the carry phases, the unequal-boundary common-width argument,
and the distinction between the broad exterior exclusion and narrower
balanced-center synthesis. Reproduction:
scripts/synthesize_periodic_boundaries.py and
scripts/validate_periodic_boundary_synthesis.py.

### Reduce palindromic branching without claiming universal termination

The [two-successor theorem](palindromic-core-recurrence.md) replaces
64 trial carry choices with an explicit complete recurrence in every
even base, at any width. Palindromicity forces the last carry pair to
swap. The resulting intermediate digit sum cannot equal b-1, forcing
both new e carries. The next d-left carry is also unique. At ordinary
sums only d-right may branch; at the extremal sum b-1 only c-left may
branch. The two alternatives cannot happen simultaneously. Digit bounds
prove both necessity and sufficiency, leaving at most two successors.

Independent enumeration of all 256 next-carry assignments checks
28160 arbitrary admissible states and 12160 legal edges in bases
2,4,6,8,10. Complete reachable graphs in 53 selected bases contain
975 states and 764 edges, all acyclic. All-width path counting in
these particular bases finds one palindromic core each in bases
2,50,1286 and none in the other fifty. This complements the earlier
all-base classification through width 21; it does not remove either
statement's restriction on one variable.

The attempted direct carry-only quotient fails already on a reachable
binary path: two states share all eight carries and differ only in t,
but one has successors and the other has none. A separate exploratory
attempt retained both digit coordinates but translated them by a
carry-dependent center, hoping to reuse the fixed-loop quadratic
rotation matrix A=((-3/4,-1/2),(1/2,-1)). Exact linear consistency
fails on all-admissible-state graphs in bases 2,4,6,10. Three saved
root-coordinate equations suffice for a contradiction in each case;
the binary elimination gives 0=19/4. A separate Cramer-rule calculation
checks all four recorded contradictions. This rejects that particular
global translation, not reachable-only centerings, nonlinear invariants,
or the earlier valid invariant on a specified carry loop.

The failed centering hypothesis and its exact equations are saved in
results/palindromic_centering_probe.json, reproducible with
scripts/probe_palindromic_centering.py. The local recurrence audit is
scripts/validate_palindromic_core_recurrence.py. Root review checked
the exceptional digit-difference lemma, both mutually exclusive
branching cases, and the selected-base versus all-base quantifiers.

### Compose exact predecessor languages and prove strict losses

The [repeated-image theorem](repeated-core-image-languages.md) builds
an exact recognizer for every fixed predecessor depth. The raw F
transducer must delay one input digit because its output is one digit
wider than its input. It stores that digit, both first-addition carries,
and a predecessor-language state; the second-addition carry pair is
shared across the subset. Separate even, odd, and empty-input center
conditions complete the correspondence with scalar arithmetic.

For a predecessor recognizer with all-state set Q, at most 1+4b|Q|
raw states can occur under output padding. Their finite closure yields
a sufficient padding bound K and an exact next-image recognizer.
This proves fixed-depth finiteness by induction. Q includes all
reachable recognizer states, not just its padding graph, and the
bound is not uniform as the predecessor depth increases.

In every even base b>=4, the second-image padding graph has exactly
five states and eight edges, with K=3. The proof lists every transition
symbolically. It follows that a width-two first-image word (d-1,d)
has two predecessors exactly when d is not divisible by four.
The binary exception has 17 raw states and K=7, preserving its known
cycles. A stronger uniform witness is the word 1321: in every even
base b>=4 it has a first predecessor and passes the old endpoint and
b+1 checksum tests, but has no second predecessor. The exact two
intermediate subsets and failed center conditions are documented.
Root review corrected one attribution in this proof: padding state A
also contributes the same first intermediate state as the sentinel;
it does not add a new state. The saved subsets and implementation
were already correct.

Complete third-image padding closures have sufficient bounds 31,99,45,
45,135,45 in bases 2,14,20,24,26,36, respectively. The initially capped
base-14/base-26 runs were completed by a targeted finite-state budget
increase. The word 01 passes the second image but fails the third in
14,20,24,36. Fourth-layer probes remain explicitly incomplete; their
timing-dependent state counts are recorded, and no membership decision
uses them. No arbitrary-depth stabilization or all-period core
termination follows.

The implementation audit compares 434437 raw second-image outputs and
3278 raw third-image outputs with scalar arithmetic. It checks all
22544 states and 35564 edges of the twelve complete padding graphs,
28803 containment checks, 28803 padding-invariance checks, and 2500
width-two classifications. Known binary and base-26 controls pass
all three depths. An additional root check preserves both even core
phases in bases 50,98,146,1286 under the second image: eight positive
controls, saved with their source hashes and reproducible through
scripts/check_extended_image_controls.py. Three focused tests pass.

Conceptual review checked the delayed-input alignment, center parity,
finite-state scope, and uniform second-image graph. Root review also
checked the width-two parity classification, the two-step raw lifting
identity, and the 1321 subset derivation. Reproduction:
scripts/probe_repeated_core_images.py and
scripts/validate_repeated_core_images.py. No radius-six return search
was performed.

### Verification and remaining research targets

The full suite passes all 206 tests in this checkpoint. All 120 JSON
artifacts and eleven compressed JSON artifacts parse. All 393 local
Markdown links across 61 documents resolve, including multiline labels.
The documents and 162 Python files contain no Chinese text or unexpected
trailing whitespace; the previously recorded intentional LaTeX escaped
space remains. Nine new source-hash comparisons agree, binding the
current audits and control checks to their exact inputs. Git's diff
whitespace check also passes; untracked files were checked separately.

This continuation adds universal endpoint potentials, fixed-depth image
recognizability with strict all-base witnesses, a two-successor local
recurrence, and bounded-width periodic-interface exclusions with no
temporal-period cap. It supplies no new accepting base or new full
nonconstant-periodic Lychrel construction, and the decimal problem is
still open. The next constructive challenge is an exterior interface
that survives beyond the current three-digit frontiers, or an invariant
that proves their increasing ranks persist at arbitrary width. For
cores, a compact quotient of the deeper image languages or a global
analysis of the explicit palindromic recurrence would change the
available proof method; simply enlarging an incomplete search would
not establish either claim.

## 19 October 2026 constructive continuation: six additional bases

This continuation returns to positive constructions while retaining the
English-only derivation and evidence policy. The preceding checkpoint
found no new accepting base; the present one supplies full infinite
families in six further bases. These are new entries in this repository,
without a claim of novelty in the literature.

### Eliminate unrestricted inward choices before enlarging the survey

The [unrestricted recurrence](core-return-recurrence.md) extends the
previous two-successor palindrome calculation. A digit-difference lemma
forces reflected carry equality except when the paired digit sum is b-1.
The unrestricted h layer has two choices at ordinary sums but only one
at the exceptional sum, where the e layer may branch. The combined h/e
choice therefore has size at most two. Independently, ordinary c/d
branching occurs only in d-right; exceptional branching occurs only in
c-left. This contributes another factor of at most two. The resulting
sharp bound is four successors per arbitrary digit/carry state in every
integer base, with no reachability or palindrome assumption. The zero
initial state attains the bound in every base. The first derivation used
even-base parity; retaining the base-dependent carry term in both parity
equations extends the same argument to odd bases. Exhaustive odd-base
comparisons confirmed the stronger formulation before final certification.

The recurrence uses a constant number of exact integer operations; no
constant bit-complexity claim is intended. Initialization, all intermediate
digit bounds, and both center conditions are unchanged. The proved
finite folded graph therefore still gives all-width rejection when its
reachable state set closes. Positive searches complete the accepting
breadth level, certifying the shortest core width without needing the
entire positive graph.

The completed survey selects every base b=2 mod 12 through 2000, as
required by the separate core and outer necessary conditions. The exact
outer arithmetic criterion rejects 52 of the 167 candidates. Of the
remaining 115 bases, 103 have complete rejecting core graphs; twelve
have accepting paths. The configured 100000-state cap is never reached.
The exact compatible-base list is

```text
2, 26, 50, 98, 146, 950, 1010, 1106, 1286, 1502, 1538, 1634.
```

This is a complete finite-base classification of the stated outer-shell
and exact four-step-core architecture, with no core-width cutoff. It is
not a list of every base admitting any Lychrel number. For example,
the known base-four family has a different architecture.

An independent validator rebuilds all 115 processed graph prefixes using
the older enumeration of all 256 next-carry assignments. It verifies
132335 states, 135345 edges, deterministic graph hashes, negative graph
closure, every accepting path, and every shortest width. Original integer
core equations independently check each accepted word. The scalar outer
predecessor recurrence independently verifies the selection of all 167
bases. Separate arbitrary-state comparisons cover all 98304 states in
bases 2 through 10, plus 417792 random and boundary states in twelve bases,
including bases above 2^127. All agree with the four-successor recurrence.
Three focused tests cover arbitrary binary/ternary states, sharpness, original
integer returns, complete negatives, cap semantics, and invalid inputs.

The search and audit are saved in results/extended_core_return_search.json
and results/extended_core_return_validation.json. Source hashes bind the
artifacts to their implementations. Reproduction commands are in the
recurrence note; the initial exploratory range 152--2000 was superseded
by the completed 2--2000 survey before writing the final classification.

### Turn all six new cores into complete nonpalindromic families

The [new shell-family proof](discovered-shell-families.md) records every
coefficient in the reversal expansion, the outer identities, both
intermediate core-map domains, and the final insertion of (b-1)W0.
All outer words and central words are retained in full in
results/discovered_shell_families.json, together with the folded/scalar
paths, exact decimal encodings, and independently derived polynomial
certificates.

| Base | Shortest core width for this return | Outer prefix width | Proved k=1 seed digits |
| ---: | ---: | ---: | ---: |
| 950 | 150 | 557 | 1265 |
| 1010 | 15 | 731 | 1478 |
| 1106 | 12 | 541 | 1095 |
| 1502 | 95 | 878 | 1852 |
| 1538 | 30 | 1004 | 2039 |
| 1634 | 186 | 123 | 433 |

For each base, the four exact phases return A_k to A_(k+1) for every
integer k>=1. Even-phase endpoints are (1,b-3) and odd-phase endpoints
are (b-1,b-2), both unequal. This proves avoidance of palindromes at
every ordinary step by induction. The generic polynomial engine also
certifies period four and growth one, with conservative minimum k values
708,747,554,974,1035,310 respectively; these bounds are explicitly kept
separate from the direct word proof's k>=1 domain.

Independent scalar reversal verifies 120 full-word transitions at
k=1,2,3,7,25. Forty-eight further checks compare polynomial values and
reversals with words at the reported sufficient boundary and the next
parameter. The digit-array implementation verifies all 24 k=1
transitions. These checks support the explicit identities, rather than
being used to extrapolate an infinite claim.

The long cores explain why a small uniform core-width cap would miss
several positive bases. Conversely, base 1634 has the longest new core
but the shortest new full seed because its outer prefix is much shorter.
The universal core-lift theorem now applies to all six constructions;
their complete lifted languages and a uniform description of the new
accepting bases remain further research questions.

### Invert the palindromic recurrence and preserve its failed hypothesis

The [inverse calculation](palindromic-core-positive-search.md) proves
that every admissible palindromic state has at most two predecessors in
every integer base. At ordinary intermediate sums only d-left can branch;
at sum b-1 it is fixed and only c-right can branch. Retaining the base
term in the parity equation is necessary for the odd-base exceptional
branch. The three nonzero initial states in b=2 mod 4 are genuine
sources: their putative predecessor would require a y-digit sum 2b-1,
which exceeds its legal maximum 2b-2.

Searching exact core graphs before the slower outer arithmetic criterion
allows every base b=2 mod 12 through ten million to be checked cheaply.
All 833334 graphs close; the 10000-state limit is never reached, and
there is no core-width cutoff. The only accepting bases are the known
2,50,1286. Aggregate counts are 14166827 states and 11666825 edges,
excluding the dead zero initial states. The largest graph has 131 states
and the largest shortest depth is 20. Since each graph has three source
roots and E>=V-3, equality in the aggregate forces equality in each
graph. Every searched graph is therefore three disjoint rooted trees.
This exact finite-range conclusion is not promoted to a universal forest
theorem.

A proposed stronger statement, acyclicity of all admissible states,
fails in base six: an explicit six-cycle is saved and checked, disjoint
from the complete valid-boundary reachable graph. Future acyclicity
arguments must use the boundary-reachable subset. The inverse validator
checks all 49152 admissible target states in bases 2 through 10 and
independently reconstructs 47 selected complete graphs with 1392 states
and 1251 edges. The large scan itself is not independently repeated in
full; its deterministic summary digest, full positives, extrema, and
per-block totals remain reproducible. Source hashes bind the validation
to the scan and recurrence code.

### Reduce short absorption phases without fixing a cycle period

The [short-absorption analysis](short-absorption-core-dynamics.md) begins
with the endpoint ladder and b+1 checksum. In any even base b=2q>=4,
an absorption phase in a normalized cycle cannot have width at most
three. At width four, the checksum leaves exactly
A_t=(q-1,t,t,q) and B_t=(q,t+1,t,q). Below t=q for A and t=q-1
for B, the next word ends in b-1 and cannot continue indefinitely.
Above those thresholds, exactly one padding pair is removed and the
result is Q_b(d)=(d-1+floor(2d/b),2d mod b,d), with d odd. Since
d must belong to the endpoint ladder on a cycle, only O(log b) seeds
are required. This is an arbitrary-period reduction for cycles that
meet a width-four absorption phase, not for every possible cycle.

The exact reset N_b^2(Q_b(d))=Q_b(7) for b=4d-2,d>=3 follows from
the intermediate word (2d-1,2d+2,2d+1,2d-1). The first map absorbs
nothing and the second absorbs one pair. Its fixed parameter d=7
recovers the base-26 cycle. Other d generally do not return: the
base-50 specialization is documented as a failed universal-family
hypothesis. A conceptual review independently checked both A/B carry
thresholds, domains, exact absorption counts, and the reset identity.

The exploratory second-image-filtered scan evaluated 18123 candidates;
all 24 capped survivors reduced to 021 in their respective bases.
An early scalar follow-up hit Python's decimal conversion limit; this
software failure is recorded separately from mathematical termination.
The durable digit-column implementation avoids that serialization and
retains fixed-width equality exactly.

The complete 1133 reduced seeds in all 223 outer-compatible bases
through 2000 give 1044 terminal failures, two known cycles, and 87
1024-step caps. All 910 seeds with d>1 resolve within ten valid maps;
only (26,7) returns. The remaining cases are Q_b(1)=021. Targeted
follow-ups resolve four additional initially capped bases, leaving
138 bases with complete exclusions of width-four-absorption cycles,
two complete known positive controls, and 83 unresolved bases.
Base 1634 remains unresolved after 8190 valid maps at width 8193;
the configured width cap was 8192, checked between complete maps.
Every cap remains an explicit unresolved record.

Independent audits verify 90578 scalar words, 20097 four-digit formula
instances, 998 reset instances, and 166506 recorded successful
transitions using a separate complement/incremented-reversal method.
The full compressed trajectories, summaries, input catalogue hash, and
declared caps are saved. These calculations do not contradict the six
new full families: those longer cores need not meet a width-four
absorption phase.

### Extract arbitrary-boundary exclusions from short local projections

The [local overflow proof](periodic-local-obstructions.md) separates
unrestricted exterior projection from periodic-interface matching.
If the product of a complete short exterior graph and a selected bulk
component, synchronized only by overflow, is acyclic, no wider boundary
can realize that component in a return. Every wider boundary retains
the same short outer projection. No carry is artificially equated to
the periodic interface at the selected depth.

This excludes sixteen of the 42 positive nonconstant width-three bulk
components in bases 2--7 at arbitrary boundary widths, covering 198
bulk states. Four were already excluded by all-overflow growth; twelve
need additional exterior digits. The other 26 components remain open.
All 114690 product edges have strictly increasing recorded integer
ranks. The validator independently reconstructs the complete 184819
bulk states and 374336 edges, all local exterior candidates, and each
component product. The old interface DAGs alone did not justify a
width induction; that failed route is explicitly retained.

Complete transient exterior graphs with an alternating overflow phase
give a second result for actual trajectories: after length six in base
three, at most seven consecutive steps alternate their overflow bits;
after length four in base four, at most eleven steps can do so.
The audit checks every one of the 1050 corresponding strict rank
inequalities. These finite-duration conclusions do not assume recurring
interiors or a full return.

Short-block potentials also strengthen digit-growth bounds. For positive
trajectories continued through palindromes, the asymptotic liminf/limsup
interval lies in [1/2,4/5] for base two, [5/9,5/8] for base three,
and [1/3,3/5] for base four. Complete unpruned graph potentials give
finite-path bounds, with explicit spans; telescoping and discarding a
finite initial length segment yield the asymptotic statement. An
independent audit checks 22384 potential inequalities and 68 tight
local witness steps. Sharpness belongs to the necessary local graphs,
not necessarily to actual integer trajectories. Twenty-eight additional
bulk witness steps preserve the failed scalar-mean exclusion route for
two larger components whose bulk mean intervals are [0,1].

### Checkpoint verification and next mathematical targets

The full suite passes all 216 tests in 4.657 seconds. All 129 JSON
artifacts and fourteen gzip JSON artifacts parse. Across 66 Markdown
documents, 438 actual local Markdown links resolve; the audit excludes
code and both dollar-delimited and bracket-delimited LaTeX from link
recognition. The documents and 181 Python files contain no Chinese
text or unexpected trailing whitespace. The earlier intentional LaTeX
escaped space is preserved. Twenty current source/artifact hash
comparisons pass, and git diff --check passes. The exact test and
repository QA logs are /tmp/lychrel-constructive-checkpoint-tests.log and
/tmp/lychrel-constructive-checkpoint-qa.json. No mathematical implementation
changed after the full test run; subsequent edits add documentation and
validation provenance.

Independent conceptual review checked the all-base four-successor proof,
including the odd-base parity terms, and independently expanded both
reversal formulas for the six new families. It also checked the inverse
source theorem, the absorption reduction/reset identity, and the local
product projection with its minimum numeral-length requirement. Finite
audits, source hashes, and mathematical arguments are recorded separately
so that none substitutes for another's scope.

The next constructive questions are a uniform description of the newly
accepting unrestricted core bases, structural explanations of their long
shortest cores, and exact boundary synthesis in one of the 26 remaining
nonconstant width-three bulk components. The palindromic forest property
and the long Q_b(1) plateaus are additional sharply stated open problems.
The current checkpoint proves six further full families and several
general carry constraints; it does not settle decimal Lychrel existence.

## Complete languages and variable-run constructions

This continuation studies the structure behind the new accepting bases
and the remaining plateau and periodic-word routes. It does not enlarge
the numerical base survey or infer an infinite result from a longer
finite trajectory.

### Exact complete core counts in bases 1010 and 1106

The [complete language proof](shared-core-language.md) gives

```text
base 26:   x^3  / (1 - x - x^9)
base 1010: x^15 / (1 - x - x^33)
base 1106: x^12 / (1 - x - x^27).
```

These count fixed-width words satisfying the exact two-core-map return,
with all padding retained. The saved digit-labelled folded graphs give
complete membership grammars as well. For each useful state the proof
checks an exact polynomial balance, then uses uniqueness of the formal
power-series solution. It does not infer the denominator from finitely
many coefficients. Initial numerator cancellation and the already-emitted
last digit explain the numerator x^ell. The note derives both the count
recurrence and its binomial-sum solution.

The same minimum-width formula is false in other accepting bases.
Base 50 first fails at width 17, with two cores instead of one; base
1286 first fails at width 33, with twelve instead of eleven. Both graphs
are nevertheless fully reconstructed and provide complete languages.
An independent 256-carry solver checks all 16078 states and 16404 edges
across the five graphs, recomputes useful sets, checks 138 polynomial
identities and 487 finite coefficients, and verifies 20 actual core words.
A regression test changes a numerator only beyond the discovery window;
the exact polynomial check correctly rejects it despite unchanged low
coefficients. Center-acceptance mutation is also rejected.

The exploratory full-graph attempts in bases 950, 1502, 1538, and 1634
remain incomplete. Their nominal discovered-state cap was 500000, checked
between complete state expansions; actual discovered counts were
500004, 500002, 500004, and 500004. These are explicit unresolved
frontiers, not negative core results. The historical script and raw log
are preserved with hashes. Reported completed exploratory graphs in
bases 98 and 146 are kept separate from the independently audited five.

### Arbitrary internal run lengths in every returning core

The [run-extended lift proof](run-core-lifts.md) replaces the fixed zero
and maximum runs in both universal lifts by arbitrary valid run lengths.
With extension m>=0, the equal-width phase blocks have lengths
`2ell+3+2m` for A and `2ell+4+2m` for B. They may be repeated any
n>=0 times before the original tail. Any finite palindrome over complete
`(kind,m)` symbols also works; unequal run parameters and block widths
are allowed in different mirrored symbol pairs.

The proof records all eight one-copy word values and reversals. Their
eight step equations are identities of degree at most two in u=b^m.
The formal concatenation certificate checks all 24 coefficients over a
free six-variable integer polynomial ring. An independent explicit-table
validator uses a collision-free univariate exponent encoding, with every
multidegree tracked, and verifies the same identities. A separate
[algebra review](run-core-lifts-review.md) derives the repeated-block
coefficients directly. It explicitly records why the old B coefficient
T(g+1) cannot simply be reused when m>0.

The n=0 original equations and n=1 identities prove the arbitrary-n
claim because every residual is affine in the geometric sum. The mixed
claim follows by telescoping block widths and cancelling each symbol's
coefficient separately. Explicit words provide every width and digit
bound. No finite sample is substituted for either argument.

The archive covers 71 source chains in 13 bases, 2272 actual-word
coefficient checks, 1704 repeated lifted chains, and 213 mixed examples.
All 576 full-shell transitions in the six newly recorded bases are
replayed with both integers and digit arrays. For each such base the
seed width is D0+2(k-1)+nL(m), on m,n>=0 and k>=1. Thus these are
additional selectable construction parameters within existing bases.
Their digit encodings are not asserted to be injective, and distinct
numerical orbits or additional accepting bases do not follow.

### All-width binary minimum-growth restriction

The [binary boundary proof](binary-minimum-growth-boundaries.md) handles
every fixed exterior width and every proposed outer interior word period.
For a binary fixed-boundary return, endpoint equality g=p/2 forces
strictly alternating overflow. An exact affine induction classifies its
complete recurrent exterior graph: six states and seven carry-labelled
edges at every width m>=4. The induction checks all four extensions of
each state and all carry choices, including possible isolated solutions
to unequal affine expressions.

Projection through two extra layers leaves only two coherent states.
Their radial tails are `(000...,10111...)` and `(10111...,11000...)`;
hence the outer growing interiors must be constant. A nonconstant
periodic outer return therefore has even p and g>=p/2+1. If each side
adds one three-digit word, only `(p,g)=(8,6)` or `(10,6)` remains at
the first growth increment after combining with the upper bound.
No positive realization of these pairs is asserted.

The two remaining binary bulk components each possess a twelve-step
alternating cycle. They synchronize with the true exterior cycle at
every finite width when only overflow labels are compared. Widening
that filter therefore cannot exclude them. Exact digit/carry interfaces
and coherent extensions supply information absent from this filter.

Independent validation reconstructs the 256-vertex/256-edge base graph,
checks 96 affine range and 112 target-equality conditions, and audits
all 24 saved bulk-cycle steps plus 72 literal word checks. Source and
validator hashes bind the records. The argument concerns exact finite
return equality; asymptotic mean growth one half alone does not imply
eventual overflow alternation.

### Local forest separation and two rejected invariants

The [forest note](palindromic-forest-obstructions.md) proves a universal
local restriction in every even base: distinct successors of a
palindromic state cannot share a successor. The signature `(c_L,d_R)`
differs across a forward fork but is fixed across all predecessors of
one target. This excludes two-step mergers.

It does not prove a forest. Two length-five paths merge in the
all-admissible base-six graph; every displayed vertex lies outside
boundary reachability. Complete base-50 reachable examples also show
that the coordinate r=t+d_L-d_R cannot remove both d carries from
the recurrence. A second example rejects every translation depending
only on the eight current carries that would conjugate the digit
recurrence to its fixed quadratic rotation. The conflicting paths
concatenate in carry space only, which suffices for that hypothesis;
they are not presented as a reachable numerical merger.

The independent column-equation audit covers 28160 admissible states,
5680 separated successor pairs, and 4848 predecessor pairs with the
same signature. Literal paths and exact rational translation differences
are saved. The boundary-reachable forest conjecture remains unresolved;
a proof needs more information than these two failed coordinate schemes.

### Exact compression and the limits of boundary-only plateau tests

The [last-digit-one analysis](one-digit-plateaus.md) proves that every
width-(m+1) core W=bV+1 in any base b>=3 has a valid next raw map and
absorbs no exterior padding. With H=V+R_m(V)+1, its last digit remains
one exactly when H<b^m; otherwise it becomes two. During continuation,
the compressed successor is H+R_m(H) at retained width m+1. Exit is
neither an undefined map nor a proof of eventual termination.

The continuation test compares V with its fixed-width reversed
complement. Its first exterior pair sum different from b-1 decides;
all-critical equality exits because of the increment. For the `021`
trajectory the apparent binomial growth satisfies a precise polynomial
recurrence only before carrying. The document derives its exact
carry-forced replacement, coefficient by coefficient, in terms of the
previous second carries E and the new carries C,D. This retains the
correction rather than treating a short no-carry prefix as self-similarity.
At a depth-zero continuation, the extreme-digit sum has an exact
doubling update modulo b-1 driven by the incoming interior carry, with
a separate threshold correction. This explicitly shows why a shallow
decision does not create an autonomous boundary recurrence. The audit
checks this additional identity on 39126 complete scalar inputs.

Two finite NFA path certificates prove a stronger structural limitation
in each fixed base 14 and 1634. Pumping a closed path gives same-width
pairs in the normalized second-image language, with arbitrarily long
identical first and last digit strings but opposite continuation
decisions. Every path and both accepting centers are checked against
the original addition columns. Thus no fixed boundary window, even
with the width supplied, decides continuation over that entire language.
The proof does not claim that these cores are reachable from `021`.

The existing base-1634 prefix remains capped at 8190 maps and width
8193, without any new trajectory expansion. Its first arithmetic carry
occurs at output step six. All 8190 continuation decisions are already
settled by the outermost compressed pair; the interior still determines
the later boundary digits. This rules out a growing critical-prefix
explanation for the observed duration without proving its future.
Bases 326, 1010, and 1106 exit their plateaus before their separately
recorded eventual failures, so those statuses remain distinct.

Independent validation covers 90515 complete small words, including
551 equality exits, 4960 raw NFA path edges and four centers, 19683
saved full-column maps, and 682 coefficientwise polynomial instances.
The final base-1634 word matches the earlier saved terminal word
exactly. Historical complete small-base graph counts, the incomplete
base-1634 20000-state exploration, and the abandoned completion search
are retained as intermediate evidence with explicit scope.

### Verification and next constructive targets

After the final mathematical implementation and validator updates, all
230 tests pass in 5.299 seconds. The complete repository artifact parse,
local Markdown-link audit, English-language check, whitespace check,
and current source/artifact hash checks pass. The
[checkpoint verification record](../results/language_run_checkpoint_verification.json)
retains the counts and the sixteen current implementation hashes.
Exact terminal logs are `/tmp/lychrel-language-run-checkpoint-tests.log`
and `/tmp/lychrel-language-run-checkpoint-qa.json`. No mathematical
implementation changed after this final suite run.

The next constructive targets are a uniform explanation for which bases
have the shared complete-core language, exact boundary/center synthesis
at the remaining binary `(8,6)` and `(10,6)` targets, and reachable
carry-word restrictions for `021`. Enlarging the universal lift alphabet
does not itself provide more bases, and widening the overflow-only
binary filter cannot remove the remaining components. The new proofs
make those limitations explicit so subsequent searches can use stronger
conditions. Decimal Lychrel existence remains unsettled here.

## Literal core grammars and complete temporal carry constraints

This continuation follows the existing priority of provable structures
in other bases. It does not repeat the large base scan or increase the
saved `021` trajectory caps. The main advances are a constructive
all-width word grammar, complete exclusions for two binary temporal
targets, and an exact quotient of the reachable plateau dynamics.

### A common literal grammar, beyond matching counts

The [shared grammar proof](shared-core-grammar.md) compresses the
complete useful graphs in bases 26, 1010, and 1106 into seven junctions
and thirteen paths. Every useful edge, center, and initial state is
covered. Four deterministic path labels are explicit words in the
shortest core W, its raw image F, and their complements. Thus the same
four-language grammar constructs every exact returning core in each
base, with those words substituted. This is stronger than equality of
generating functions.

Eliminating the language equations derives the shared denominator
`1-x-x^(2ell+3)` directly. The grammar's terminal digits and the raw
map's injectivity then prove a unique representation `Phi^j(V)`, with
V in its primitive branch X. Surjectivity uses the all-width identity
Y=xX, rather than finitely many tested images.

A natural stronger conjecture fails: even all fixed-source palindromic
mixtures of run-extended lift blocks omit accepted primitive words.
At widths 22,82,67 in the three bases, that subset has one word while
the full primitive grammar has three. With `a=0 complement(F)` and
`beta=0 complement(W)`, the two missing words are
`W a M F a M W` and `W 0 beta M F beta M M W`. Their full digit lists
and derivations are saved. This comparison concerns fixed-source lifts;
arbitrary lifts on changing sources are a separate question.

The independent audit reconstructs all 510 outgoing edges of 138 useful
states with the 256-carry solver, checks all 39 compressed paths, and
compares both word enumerators through widths 26,86,71. All 1785 words
pass literal core equations, width conditions, and normal-form checks.
Negative controls reject changed digit labels, missing centers, and a
duplicated path. Complete source-graph closure remains bound to its
preceding independent certificate.

```bash
python3 scripts/certify_shared_core_grammar.py
python3 scripts/validate_shared_core_grammar.py
```

### Two universal insertion operations emerge from the missing words

The missing-word formulas suggested a constructive follow-up beyond
the three complete-grammar bases. Both pass on all 71 source chains
already used for the run-lift audit. That finite observation is then
replaced by the [universal insertion proof](universal-core-insertions.md):
each formula has an explicit four-phase word chain, valid for every
source core chain in every integer base b>=2.

For source core width ell, the new widths are
`5ell+7,5ell+8,5ell+8,5ell+9`. Treating the base, source power, and
all source words/reversals as formal variables, each of the eight new
phase defects is an explicit polynomial linear combination of the
original four defects. The original defects vanish, so the new ones
do too. Since each proposed intermediate result is a concatenation of
legal fixed-width digit words, the identities also prove the required
domain and width conditions.

Thus both constructions may be iterated, giving
`4ell_n+7=5^n*(4ell+7)` under any finite sequence of choices. This is
an existence statement for every such sequence; no injectivity of
choice histories is inferred. The operations preserve an existing
returning core and do not add an accepting base. A compatible outer
shell is still required to turn a core chain into an ordinary Lychrel
family.

The independent validator imports neither the word constructor nor its
polynomial implementation. It uses expanded scalar value/reversal tables
and an injective radix-16 encoding of monomial exponents. Every tracked
degree is below 16 (maximum degrees 9,5,1,1,1,1,1,1,1,1), so coefficient
cancellation cannot conceal exponent collisions. Its eight exact formal
identities agree with the generator. Literal audits cover 142 inserted
chains in 13 bases, 1136 value/reversal formulas, and 568 independent
digit-column transitions.

```bash
python3 scripts/certify_universal_core_insertions.py
python3 scripts/validate_universal_core_insertions.py
```

### The first binary nonconstant temporal targets are excluded

The [fixed temporal boundary proof](binary-fixed-temporal-boundaries.md)
settles `(p,g)=(8,6)` and `(10,6)` for every stabilized binary outer
return. There is no exterior-width, outer-word-period, or center limit.
Fixing the complete overflow word makes it possible to enforce all
temporal digit/carry equations while moving radially inward. The state
retains low carries, high carries, and the one-layer high-digit shift
memory at overflowing phases.

The endpoint condition leaves two overflow necklaces at `(8,6)` and
one at `(10,6)`. Their complete reachable graphs have 116,335,253 states
and 100,319,269 edges. Every edge strictly increases a saved rank;
the exact maximal matching exterior widths are six, six, and eight.
Thus first/last seven-digit matching is impossible for an eight-step,
six-growth trajectory of length at least fourteen, and nine-digit
matching is impossible at ten steps once the length is at least eighteen.
Arbitrarily long stabilized families would require arbitrarily long
radial paths, contradicting these finite bounds.

The independent implementation enumerates complete low masks, derives
the high masks by parity, and regenerates every carry successor. With
the genuine alternating positive control it checks 714 states, 695
edges, and 376240 complete low-mask assignments. The three exclusions
have 688 strict rank inequalities; maximal-width witnesses pass 26
literal block updates. The known positive family passes 24 full-number
updates and retains a recurrent self-loop.

All graphs close below the declared 100000-state cap. There is no
radial-width cutoff. Combining this theorem with the earlier growth
bounds excludes every nonconstant period-three return that adds one
block per side. The two-copy targets `(16,12),(18,12),(20,12),(22,12)`
remain untested. The earlier overflow-only graph still survives at
every finite width; exact temporal digit constraints provide the new
information.

```bash
python3 scripts/certify_binary_temporal_boundaries.py
python3 scripts/validate_binary_temporal_boundaries.py
```

### Actual reachable plateau carries and an exact quotient

The [reachable carry analysis](reachable-plateau-carries.md) derives
the first and second carry arrays entirely from the opposite sums
`s_i=v_i+v_(m-1-i)` of the compressed word V. The width and first half
of these sums determine the entire next raw word. This is an exact
quotient in every base b>=3, retaining fixed widths and the exit case.
It approximately halves the state coordinates without bounding the
growing dimension.

For previous reverse-add outputs, the second-highest digit equals the
low digit plus a bit when the low digit is at most b-2. At the frequent
endpoint pair `(b-4,1)`, put `U=v_1+epsilon`. The boundary remains
constant when U>=4, leaves when U<=2, and needs deeper carry information
at U=3. The exact next-U formula retains another interior bit. Its
relaxation already has self-loops, so treating that bit as arbitrary
cannot prove eventual escape.

On the actual base-1634 `021` orbit, the constant endpoint interval
2987..5345 has 2359 recorded states and then breaks. Inputs 5344 and
5345 have identical histories of 2358 endpoint pairs but different
next pairs. A width-modulo-16 predictor still has a collision at inputs
5329 and 5345 with 2343 identical history states. These are lower bounds
for stationary endpoint-history predictors, not impossibility results
for every finite model or for exact-width models.

The four completed constant-boundary intervals have lengths
901,719,2359,256. The last interval has 311 recorded drive inputs plus the known terminal
state, giving 312 known endpoint states. Its future is unresolved. Only five saved decisions need inner depth two;
this finite maximum is not asserted to be an invariant.

The independent audit covers 90515 complete small words, 6569 quotient
classes, 39126 entering-carry comparisons, 50845 previous reverse-add
outputs, and 19683 saved trajectory maps. All saved terminal words
match, including base 1634 at exactly 8190 maps. This reuses the
previous prefixes and raises no trajectory cap.

```bash
python3 scripts/probe_reachable_plateau_carries.py
python3 scripts/validate_reachable_plateau_carries.py
```

### The modular centering route: a corrected obstruction

The previous base-50 rational-centering contradiction had a translation
difference divisible by 49. Consequently it did not reject centering
modulo b-1. The [modular analysis](modular-carry-centering.md) records
that gap, the intervening rational probes, and a different exact proof.
A single reachable four-step base-50 path has identical endpoint
carries and digit displacement `(0,13)`. Since the fixed rotation
satisfies `A^4=I (mod 7)`, carry-only centering would force zero
displacement modulo seven, contradicting `(0,6)`. This also excludes
centering modulo 49.

Rational specialization at formal b=1 remains useful in other finite
graphs. After checking denominator invertibility, explicit modular
centers are verified on every reachable edge in bases
14,26,98,146,326,1634, giving the centered quadratic invariant modulo
b-1 there. The base-1286 rational inconsistency is kept separate from
any modular claim. Exact row witnesses, all positive solutions, and
the original exploratory scripts/output are preserved.

The certificate reconstructs 205 full states across nine bases using
the independent column solver. A separate
[mathematical review](../results/modular_carry_centering_review.json)
checks the path, 169 full edges, the reduction modulo seven, and 93
positive modular edges including the trivial base-two case. No
universal forest proof or new accepting base follows.

```bash
python3 scripts/probe_modular_carry_centering.py
```

### Verification and next targets

All 246 tests pass in 5.406 seconds after the final implementation
changes, including the insertion domain, mutation, mixed-iteration, and
polynomial-ring isolation controls. The insertion algebra also has a
[separate reproducible review](../results/universal_core_insertion_review.json):
16 full word/reversal identities and eight width identities are checked
symbolically, in addition to the independent residual audit.

The repository artifact, local-link, English-language, whitespace, and
current hash checks are recorded in the
[checkpoint manifest](../results/grammar_temporal_checkpoint_verification.json).
The exact full-suite log is
`/tmp/lychrel-grammar-temporal-checkpoint-tests.log`. The previous
checkpoint remains a historical record; its results are not overwritten.

The next constructive question is how much of the complete primitive
language follows from the two insertion operations together with the
universal lifts, and whether the finite graph criterion suggests more
accepting bases. Other concrete routes are the untested binary two-copy
temporal targets and constraints on reachable radial carry profiles
for `021`. Long finite constant boundaries are now known to be
insufficient evidence for permanence. No new accepting base or decimal
existence proof is claimed at this checkpoint.

## Two-source constructions, complete codes, and deeper carry constraints

This continuation follows the decision to study other bases systematically
and accumulate provable structures. The earlier checkpoint above remains
a historical record. The results below replace its open two-copy binary
targets and resolve the constructive closure question for the three
shared-grammar bases. Important failed reductions and intermediate capped
graphs remain part of the evidence.

### Decouple the two sources in the insertion formulas

The earlier insertion formulas used the same source both outside and
inside the new core. The shared grammar instead suggested independent
inner cores. Literal trials on all 1,359 saved ordered same-base source
pairs supported that stronger construction, including unequal widths.
The successful run extensions and exact prototype calculations are
preserved in [core_wrapper_exploration.json](../results/core_wrapper_exploration.json).

Let S=(W,Z,F,Y) and C=(V,D,E,H) be arbitrary valid four-phase
chains in the same base, with core widths ell and m. For every r>=0,
two explicit wrappers I_r(S,C) and II_r(S,C) return with widths
`4ell+m+6+2r` and `4ell+m+7+2r`. All four phase words, their exact
widths, and every intermediate domain condition are derived in
[universal-core-wrappers.md](universal-core-wrappers.md).

The proof treats b, B=b^ell, Q=b^m, and u=b^r as independent formal
variables. Each of the eight output phase residuals is an explicit
linear combination of the outer and inner source defects in an
unrestricted 20-variable polynomial ring. This proves the identities
before specialization; literal concatenation supplies the digit ranges.
A separate validator substitutes both valid sources into a 12-variable
ring and expands independent token templates and their reversals.
Its sparse radix-16 encoding tracks all intermediate degrees to rule
out monomial collisions. Thus neither equal source widths nor a finite
run-extension bound is part of the theorem.

The saved numerical audit checks both kinds at r=0,1,3 for every
saved same-base pair: 8,154 chains, 32,616 digit-column transitions,
and 1,741,596 constructed digits. It also checks 71 raw shifts and
142 exact old-insertion specializations. With Phi denoting raw core
stepping, those specializations are
`I(S)=I_0(S,Phi(S))` and `II(S)=II_0(S,S)`.
These are universal closure operations on valid core chains. Ordinary
nonpalindromic integer families still require the separately proved
outer-shell compatibility conditions.

```bash
python3 scripts/certify_core_wrappers.py
python3 scripts/validate_core_wrappers.py
python3 -m unittest tests.test_core_wrappers -v
```

### Turn the shared grammar into a literal composition bijection

For bases 26, 1010, and 1106, the complete grammar can now be reduced
to shortest-core leaves, run-lift leaves, the two-source wrappers,
and core stepping. The shortest widths are ell=3,15,12; put
L=2ell+3. Every returning core has a unique finite code over the
symbols `1,L`, with width ell plus their total weight. This supplies
a literal explanation of the generating function
`x^ell/(1-x-x^L)` previously obtained from complete carry graphs.

Leading `1` symbols mean successive applications of Phi. In a
primitive code, `L1^t` selects a run-lift leaf; parity of t selects
the A or B type. The code `L1^tL` followed by an inner code selects
I or II by the same parity rule, with extension floor(t/2).
The [proof and decoder](shared-core-codec.md) eliminate the auxiliary
grammar languages, prove exhaustiveness, and show how distinct
initial complement digits and the normal form recover every choice.
The implementation parses nested constructions iteratively.

The independent validator obtains words from the complete original
carry graphs. Through widths 40,86,71 it checks respectively
3,020,908,677 cores: 4,605 total. It verifies unique code recovery,
all fixed widths, 18,576 integer half-step identities including
39 additional nested/boundary examples, and 4,605 identities equating
code prefix `1` with the raw core image. The 40-L examples exercise
deep nesting. These bounded checks audit the implementation; the
all-width result rests on the grammar elimination and unique decoder.

The earlier unary-completeness hypothesis fails even when every
previously constructed source, arbitrary source phases, and all
palindromic run-block mixtures are allowed. In base 26 the first
missing primitive width is 23, with codes `L11L` and `LL11`.
The proof bounds every constructor's normalized output width and
establishes phase covariance for run lifts. At width 23, the older
insertions cannot contribute, and only two palindromic block sequences
fit the remaining budget, against four complete primitive words.
An exact increasing-width closure through 40 checks 313 constructor
applications and produces 88 of 531 primitive cores. Every produced
word has a saved derivation. This supplies an explicit reason that
independent inner cores add constructive power.

```bash
python3 scripts/certify_shared_core_codec.py
python3 scripts/validate_shared_core_codec.py
python3 scripts/audit_unary_core_closure.py
python3 -m unittest tests.test_shared_core_codec -v
```

### Exclude every binary two-copy temporal target

The [two-copy theorem](binary-two-copy-boundaries.md) excludes total
growth g=12 at temporal periods p=16,18,20,22 for every binary family
with stabilized exterior digits. No exterior-width, interior-period,
or center restriction is imposed. The 26 complete overflow-necklace
graphs are acyclic, with maximum compatible radial widths 7,11,8,20
for the four periods. A growing family would require arbitrarily
long radial paths, contradicting these finite bounds.

Two implementation reductions make these complete graphs tractable.
Independent inward carry choices at overflowing phases are expanded
only after a temporal digit cycle closes. Rotations preserving the
entire requested overflow word give an exact state quotient. A smaller
overflow period does not permit replacing the temporal period: the
proof retains all requested temporal digit and carry coordinates.
The independent validator uses consecutive low-bit pairs to derive
the high digits, reconstructs every outgoing edge, and separately
enumerates all overflow masks for coverage.

The complete audit checks 713,124 states and 731,998 edges. All strict
rank inequalities hold, and the alternating positive control retains
its cycle. The original 50,000-state/15-second probes left two graphs
open; those frontiers are preserved and were not used as exclusions.
Retries and then the durable certificate close every graph under
1,000,000 states and 30 seconds per graph. There is no radial-depth cap.

Combining this result with the earlier endpoint growth bounds proves
that a nonconstant period-three outer word must add at least three
copies on each side. The next remaining targets have g=18 and
p=24,26,28,30,32,34. A separate small-period survey remains explicitly
exploratory. Aggregate carry counts yield an exact recurrence and
an infinite-path telescoping condition, but reachable edges both
increase and decrease the proposed scalar discrepancy. That failed
monotonicity argument is recorded; no all-period exclusion follows.

```bash
python3 scripts/certify_binary_two_copy_boundaries.py
python3 scripts/validate_binary_two_copy_boundaries.py
python3 -m unittest tests.test_binary_temporal_quotient -v
```

### Use consecutive raw predecessors to bound deeper carries

The previous padded image languages permit arbitrary normalization
and lose information specific to an uninterrupted last-digit-one
plateau. The [raw predecessor analysis](raw-plateau-carry-depth.md)
retains exact widths, forbids padding saturation, and requires each
of the last d predecessor steps to remain in the plateau. Its initial
state is kept distinct from every interior state.

The first result is a negative one. For every even b>=6 and k>=0,
an explicit word with one genuine raw plateau predecessor has stable
compressed endpoints `(b-4,1)` and first noncritical inner depth
`2k+1`. Either entering-carry bit can occur. All predecessor digits,
output digits, and their carry derivation are recorded. Consequently
neither near-mirror symmetry nor one actual predecessor proves the
depth-two behavior seen in the finite `021` prefix. These examples
are not claimed reachable from that particular seed.

At each fixed predecessor depth, an exact folded recognizer supplies
the critical-prefix graph. After the stable outer pair is fixed,
one edge imposes the next compressed opposite sum equal to b-1.
Graph acyclicity therefore bounds a run of carry-propagating sums
independently of total word width. Ignoring center acceptance makes
this an overapproximation of possible prefixes, which is sufficient
for exclusion. Short all-critical interiors still have to be handled
by their center and default to carry zero.

All 12 graphs for bases 14 and 1634, predecessor depths 1..6, close
under the declared 50,000-state/30-second caps. Both depth-one graphs
are cyclic. At base 1634 the maximum critical path lengths for
depths 2,3,4,5,6 are respectively 1637,55,35,19,12. In particular,
depth six has only 72 states and 70 edges. The first noncritical
inner sum, if present, occurs by depth 13. If the word reaches its
center sooner with every inner sum critical, the entering carry is zero.
This distinction avoids falsely asserting that every word has a
noncritical inner pair.

Because `F_b(01)=021`, an input state at step t>=5 has six raw
plateau predecessors whenever the `021` prefix has continued with
last digit one. The bound therefore applies to its stable-boundary
phases at arbitrary later widths. It does not prove that the boundary
persists, that the plateau is infinite, or that thirteen outer pairs
form a closed autonomous state under future updates. No orbit maps
were added; the existing base-1634 cap stays at 8190.

The full certificate saves every state and labelled edge. A shared
DAG encoding stores its 244,751 nested state nodes without recursive
duplication. The independent column-equation implementation reconstructs
all 19,662 states and 19,718 edges across the twelve graphs, with
separate depth-first cycle detection and longest-path calculation.
It checks 360 explicit family instances and 18 saved examples, and
links the theorem to 4,546 previously validated stable input states.
Independent scalar arithmetic also checks all 29,079
low-one targets in bases 3 and 6, depths 1..3, output widths 2..6,
including both center parities. Focused controls cover the two drive
bits, arbitrary-depth counterexamples, the depth-six graph, and the
rule that an unexpanded frontier cannot establish a depth bound.
Additional corruption controls reject missing edges, missing initial
states, a wrong depth offset, and non-topological state serialization.

```bash
python3 scripts/probe_raw_plateau_carry_depth.py
python3 scripts/validate_raw_plateau_carry_depth.py
python3 scripts/review_raw_plateau_images.py
python3 -m unittest tests.test_raw_plateau_images -v
```

### Verification and next research questions

All 268 tests pass in 6.002 seconds, including the new constructor,
codec, temporal quotient, raw image, and certificate-corruption controls.
The wrapper formulas and complete composition proof also received
separate mathematical reviews:
[wrapper review](../results/core_wrapper_review.json) and
[codec review](../results/shared_core_codec_review.json).
The [raw plateau proof review](../results/raw_plateau_carry_depth_review.json)
also checks the parameterized family and both center cases; its one
scope correction makes the required b>=3 assumption explicit and
records the binary counterexample outside that domain.
The [checkpoint manifest](../results/composition_checkpoint_verification.json)
records source and proof-document hashes, test evidence, and the
repository artifact audit. Its predecessor remains unchanged.

```bash
python3 -m unittest discover -s tests -v
python3 scripts/audit_composition_checkpoint.py
```

The next constructive target is to understand why other accepting bases
have different core languages and whether their graph structures admit
similarly complete constructors. The shared code supplies an exact
benchmark for that work. On the binary side, the three-copy targets
and an all-period carry-rank argument remain open. For `021`, the next
question is whether complete center acceptance sharpens the proved
depth-13 window, and whether the required radial values can be updated
without deeper information. None of these checkpoints establishes a new
accepting base, perpetual `021` evolution, or a decimal Lychrel proof.

## 19 October 2026 continuation: fixed contexts and limits of earlier constructors

This checkpoint asks why accepting bases outside the shared three-base
codec have different languages, and which additional structures admit
all-width proofs. The work produces a complete base-146 grammar, an
infinite obstruction to every finite seed set with the older constructors,
and a finite arithmetic certificate for a new context operation. Two
parallel carry investigations sharpen conditional plateau bounds and
exclude binary overflow schedules without fixing the digit return period.
All previous composition-checkpoint artifacts and proof documents remain
unchanged; this section records the subsequent results.

### Complete base-146 grammar and a finite-seed obstruction

The [constructor-obstruction proof](core-constructor-obstructions.md)
regenerates complete exact-return graphs in bases 2, 50, 98, 146, and
1286. All finish under the declared 50,000-state/20-second caps, checked
between complete expansions. These are all-width decisions, with a
separate bounded word audit. The independent carry oracle checks 29,794
states and 30,838 edges. The shortest-source counting law fails in every
one of the five bases; the first base-146 disagreement is at width 19.

Base 146 has eight useful junctions and eighteen deterministic literal
paths covering exactly 48 useful states and 58 useful edges. The complete
path table, including every odd and even center, supplies an unambiguous
finite grammar. For each useful state, an integer numerator satisfies
its exact counting equation over the denominator

```math
D(x)=1-x-x^{13}-x^{14}.
```

Checking all 48 polynomial identities, including terms above the discovery
window, proves the full-language count

```math
T_{146}(x)=x^5/D(x).
```

The extra primitive branch yields the constructor

```math
K(C)=L\,145\,C\,0\,R,
\quad L=(36,82,112,49,55,72),\quad R=(72,55,50,111,81,37).
```

With the shortest returning word $W=(36,10,92,9,37)$, every

```math
U_r=L\,145^{r+1}W0^{r+1}R,\quad r\ge0,
```

is a primitive core of width $19+2r$. Its first two digits `(36,82)`
appear nowhere else, and its endpoint digits differ. Thus it has no
nonempty proper word border. In contrast, a nontrivial old run lift or
two-source wrapper has the primitive root of its outer source as a proper
border after normalization. The proof handles both source-phase parities,
all extensions, and unequal inner and outer widths. It follows that an
unbordered primitive output can only have been supplied as a seed root.
No finite seed set with those operations can generate all the $U_r$.
This rules out repairing the old system merely by adding a few more seeds;
it does not exclude adding a finite new operation such as $K$.

The independent finite controls include all 1,235 base-146 words through
width 40, 2,470 column-arithmetic core images, 21 members of the displayed
family, and 270 normalized constructor outputs. Completeness and the
infinite obstruction follow from the grammar and proof, not these bounds.

```bash
python3 scripts/certify_core_constructor_obstructions.py
python3 scripts/validate_core_constructor_obstructions.py
```

### A source-independent arithmetic context certificate

The [fixed-context proof](fixed-core-contexts.md) independently explains
why the new branch preserves every core. It keeps a fixed width $k$ for
both exterior words. If their values and reversals are $`a,c,a^*,c^*`$,
and $p=b^k$, the two exact updates are

```math
(a,c)\mapsto((a+bc^*+1-p)/b,\ c+ba^*+b-1-(b-1)p)
```

and

```math
(a,c)\mapsto(a+c^*,\ c+a^*+1-p).
```

Starting at $(LM,0R)$, alternate these four times. Require every raw
quotient to be integral, every result to fit its width, and the final
pair to equal $(ML,R0)$. Two unrestricted polynomial identities prove
that these finite conditions preserve all four inner equations for
any inner width. The document derives each coefficient and establishes
every intermediate domain, including leading-zero words.

Contexts compose by $\widetilde L=LML'$ and
$\widetilde R=R'0R$. Their half-widths add. This is an associative
semigroup; padding $C\mapsto MC0$ is an element, not its identity.
An identity operation can be adjoined separately. The explicit base-146
certificate has half-width seven and adds fourteen digits.

Wrapper I is a universal specialization, with eight additional exact
coefficient identities after substituting its outer source equations.
The attempted extension to all wrapper-II sources fails: in a valid
binary example its second raw numerator is 135, which cannot be divided
by two. The old wrapper theorem remains valid because it allows a
boundary movement excluded by this fixed-context ansatz. The saved
population has 213 successful wrapper-I contexts and 150 successful
wrapper-II contexts, with all 63 rejected wrapper-II attempts retained.
With padding and the new base-146 context there are 377 certificates.
An independent coefficient/column audit checks 7,203 applications and
35 compositions, totaling 28,952 transitions. A separate mathematical
review checks the composition law and wrapper-I specialization.

```bash
python3 scripts/certify_core_contexts.py
python3 scripts/validate_core_contexts.py
```

A preliminary arithmetic route was deferred before the context theorem.
For the carry-coordinate recurrence in
[the symbolic base classification](parametric-core-base-classification.md),
the linear part preserves $Q(p,t)=4p^2-2pt+4t^2$. The constant translation
has coordinates $(C/4,D/4)$ with

```math
C=3h_L-4h'_R-2c_L-2c'_R-2d_L-e_L-e'_R,\qquad
D=-2h_L-4d_L+4d'_R-2e_L-2e'_R.
```

Enumerating all 256 independent bit choices gives
$\max Q(C/4,D/4)=40$, attained for example at $(C,D)=(-12,-8)$.
The [saved finite estimate](../results/core_context_exploration.json)
keeps the bit order and maximizing assignments. It ignores carry
feasibility and is only an upper bound for legal transitions. No
quantitative base-versus-width theorem was completed: the required
center-denominator estimate was not established. In particular, this
does not restore the previously disproved full-graph quadratic invariant.

```bash
python3 scripts/probe_core_context_alternatives.py
```

### Periodic overflow without imposing a digit period

The [binary schedule theorem](binary-periodic-overflow-schedules.md)
fixes only an overflow schedule and keeps every cycle in each local
exterior graph, including cycles longer than the schedule itself. A
phase-labelled recurrent lift with independently checked SCC certificates
therefore applies to all temporal digit periods, and even to arbitrary
infinite trajectories whose overflow sequence is eventually periodic.

The binary last digit alternates, and last digit one forces overflow.
Hence an admissible least overflow period is either one with all ones,
or even with one compulsory parity class. Exhaustive coverage through
least period 18 leaves exactly 126 primitive nonalternating schedules.
Every complete lifted graph eventually becomes empty. Independent
reconstruction checks 166,042 candidate states and 270,033 carry-labelled
edges. The largest first empty width is 27. Consequently an infinite
positive binary trajectory with eventually periodic overflows of least
period at most 18 must eventually alternate overflows. No periodicity of
the full digit state is assumed.

For stabilized returning families this forces minimum growth and hence,
by the earlier all-width theorem, constant outer growing interiors. A
saved period-four overflow schedule has a genuine local eight-cycle,
which illustrates why replacing overflow period by digit period would
have been unsound. The alternating control survives through width eight.

Period-20 and period-22 probes are explicitly exploratory. One period-20
schedule hit 100,000 candidates at its width-30 lift; a retry at one
million candidates closed at width 44. Those larger probes are not part
of the independently certified theorem. The derivation also preserves
exact 2-adic and real carry identities, together with a relaxed real
counterexample showing that those aggregate constraints alone cannot
prove the proposed unrestricted minimum-growth theorem.

```bash
python3 scripts/certify_binary_overflow_schedules.py
python3 scripts/validate_binary_overflow_schedules.py
```

### Preserve acceptance to sharpen raw predecessor depth

The [acceptance-aware pruning proof](raw-plateau-acceptance.md) exploits
an unconsumed predecessor digit: in an accepted continuation it must
become a center or participate in an opposite pair followed by an
accepted suffix. Recursion strictly lowers predecessor depth, so these
necessary obligations can be checked finitely. Removing a failed source
preserves the whole remaining language. Surviving states are deliberately
not assumed to be coaccessible.

For base 1634 and compressed endpoints `(1630,1)`, six raw predecessors
now give a 52-state/50-edge DAG with longest critical path nine, improving
the previous depth bound from 13 to 10. Eleven raw predecessors instead
give 42 states, 40 edges, and longest path seven, proving depth at most
eight. An all-critical interior has carry zero and compressed width at
most 22 or 18 respectively. The assumptions of these two bounds remain
separate. A base-14 six-predecessor graph supplies an additional complete
control with 144 states, 142 edges, and longest path 17.

The independent validator checks all 238 states and 232 edges and 38,772
scalar target comparisons in bases 3 and 6, predecessor depths one through
four, and output widths two through six. The identity $F_b(01)=021$
connects the results to a continuing last-one prefix. All 4,546 previously
saved stable input states meet both predecessor requirements. No orbit
steps were added; the base-1634 cap remains 8190 maps.

Full suffix searches and randomized completion attempts were capped and
found no deeper accepted witness. Their caps and unsuccessful branches
are recorded, without interpreting absence of a found witness as a
proof. The observed depth-two bound and a closed finite-window successor
rule remain open. Deeper finite probes do not prove stabilization of
predecessor languages.

```bash
python3 scripts/probe_raw_plateau_acceptance.py
python3 scripts/validate_raw_plateau_acceptance.py
```

### Turn the new core structure into ordinary Lychrel seeds

The [base-146 context shell proof](base146-context-shell-families.md)
combines the new returning cores with the previously verified outer
words of widths 80,79,80,80. Their four shell identities are checked
again directly. For each $r\ge0$, let $`(C_0,C_1,C_2,C_3)`$ be the
full context chain of $U_r$. With the verified shell words $U,V,P,Q$,
the four ordinary phases are

```math
\begin{aligned}
A(r,k)&=U\,145^k C_0 0^k V,\\
H(r,k)&=P\,0^{k-1}C_1 145^{k-1}Q,\\
C(r,k)&=U\,145^k C_2 0^k V,\\
J(r,k)&=P\,0^{k-1}C_3 145^{k-1}Q,
\end{aligned}
\quad r\ge0,\ k\ge1.
```

The four shell identities and the universal core certificate prove
$A\to H\to C\to J\to A(r,k+1)$ on this one fixed parameter domain.
Even phases have endpoint digits `(1,143)` and odd phases `(145,144)`.
Thus no phase is a palindrome, and every displayed seed is Lychrel
in base 146. The two parameters are independent, and the seed width is
$178+2r+2k$. The first member $(r,k)=(0,1)$ has 180 digits; its full
base-146 digit array and decimal integer encoding are preserved in the
[family artifact](../results/base146_context_shell_families.json).

An independent implementation checks all four shell equations, eight
context equations and final closure, the shortest core's four equations,
20 sampled core transitions, and 60 ordinary digit-column transitions
covering $`r\in\{0,1,2,5,20\}`$ and $`k\in\{1,2,7\}`$. These samples
also check 120 value/reversal polynomial expressions. They check
implementation; the all-parameter equations and unequal endpoints
are the proof. Distinctness of all numerical tails and mathematical
novelty are not asserted. An integer's decimal encoding is not evidence
that it is Lychrel under decimal reversal.

```bash
python3 scripts/certify_base146_context_shells.py
python3 scripts/validate_base146_context_shells.py
```

### Verification and next questions

The full repository suite passes **296 tests in 6.135 seconds**, including
28 new controls for literal grammar and polynomial corruption, context
domains and composition, periodic-overflow graph completeness, acceptance
preservation and capped frontiers, and ordinary shell certificates.
The [saved test summary](../results/context_checkpoint_test_summary.json)
binds the [complete test log](../results/context_checkpoint_tests.log).
The independent mathematical and arithmetic audits described above also
passed. The [context checkpoint manifest](../results/context_checkpoint_verification.json)
records current source/proof hashes and the new repository audit while
preserving the [previous composition manifest](../results/composition_checkpoint_verification.json).

```bash
python3 -m unittest discover -s tests -v
python3 scripts/audit_context_checkpoint.py
```

The next constructive question is whether a small set of new operations,
including the asymmetric context, gives a complete literal codec for
base 146. Its rational count alone does not answer that question. Other
accepting bases may require different auxiliary languages or contexts.
For binary trajectories, a parameterized obstruction for arbitrary
overflow periods remains open. For `021`, the outstanding targets are
the observed depth-two bound and an autonomous finite radial update rule.
The new ordinary families are proved in base 146; no decimal Lychrel
proof or perpetual base-1634 plateau has been obtained.

## Constructive continuation: a complete codec, an explicit base bound, and exact counterexamples

This checkpoint resolves the base-146 coding question and the proposed
depth-two implication from eleven raw predecessors. It also makes the
fixed-width finiteness theorem quantitative. Earlier certificates and
proof documents are preserved; statements of unresolved questions in
the preceding chronological entries describe their earlier checkpoints.

### Eliminate the complete base-146 grammar to obtain inverse codes

The [complete codec proof](base146-core-codec.md) reduces the eight
junction languages to the returning language T and two auxiliary
languages E and R. With the five-digit shortest core W, its image F,
the six-digit context words A and B, maximum digit M=145, and
`alpha=0 complement(F)`, `beta=0 complement(W)`, the exact equations are

```text
T = {W}     | Phi(T) | W E M W             | A M T 0 B
E = {alpha} | 0 R M  | alpha M T alpha     | 0 B E M A
R = {beta}  | E      | beta M Phi(T) beta  | 0 complement(A) R M complement(B)
```

The four alternatives in each row are terminal, symbol 1, symbol L,
and symbol K. They are disjoint by literal prefixes, terminal widths,
and the main language's endpoint classes. The only recursive call
preserving width is R to E; its next nonterminal call decreases width.
The image inverse is the exact primitive-normalization inverse already
proved for returning cores. Consequently the encoders and decoders are
mutual inverses at every width, not just on an enumerated sample.

The code alphabet is `1,L,K` with weights 1,13,14. The respective word
widths are 5,7,6 plus the code weight for T,E,R. This proves the earlier
count `x^5/(1-x-x^13-x^14)` at the literal word level. In T, K is the
ordinary fixed context; its E and R versions have different literal
positions. The codec is implemented with explicit stacks so long codes
do not depend on Python's recursion limit.

The tempting smaller construction, old leaves and wrappers plus ordinary
K and core stepping, first fails at width 32: it generates 34 of the
35 cores, missing code `LK`. More strongly, for every m>=1,

```text
H_m = T(L K^m) = W (0 B)^m alpha (M A)^m M W
```

has exactly one nonempty proper border, W. Any old construction of its
primitive root would need outer primitive source W. The arbitrary-phase
prefix formulas then force a first post-zero digit 73 or 109, whereas
H_m has 72. A K output starts `(36,82)` and cannot supply it either.
Thus no finite seed set with that smaller operation system suffices.
The two auxiliary K rules, rather than extra example seeds, give the
complete language.

The independent validator reconstructs the full original 588-state,
600-edge carry graph and all eighteen literal paths. Through width 50
it compares all 7,308 T words, 5,124 E words, and 6,104 R words directly
against graph enumeration. Integer checks cover 29,280 half-steps.
These finite checks validate implementation and transcription; completeness
comes from the grammar elimination and unique parsing proof.

```bash
python3 scripts/certify_base146_core_codec.py
python3 scripts/validate_base146_core_codec.py
python3 -m unittest tests.test_base146_core_codec -v
```

### Make fixed-width base finiteness quantitative

The [new bound](quantitative-core-base-bounds.md) starts with the exact
affine folded recurrence. Write its digit coordinates as
`p=alpha*b+beta`, `t=gamma*b+delta`. Its linear part is

```math
A=\frac14\begin{pmatrix}-3&-2\\2&-4\end{pmatrix},\qquad
Q(x,y)=4x^2-2xy+4y^2,\qquad Q(Av)=Q(v).
```

The full affine recurrence is not a Q invariant. Instead, all 256
assignments of the translation's eight carry bits have squared Q-norm
at most 40. Initial intercept norms are at most square root six.
The triangle inequality gives the strict rational estimate

```math
\|(\beta_d,\delta_d)\|_Q < (5+13d)/2.
```

All coefficients are dyadic. The nonzero initial slope denominator
has exponent s0=1 or 2, and each inward edge increases its exact
exponent by two. At the odd center the coefficient of the base has
denominator `2^(s0+2d)`; at the even center it has denominator
`2^(s0+2m)`. In each case a uniquely least 2-adic term prevents
cancellation. Dyadic rationality rules out any additional odd
denominator, giving an ordinary absolute lower bound on the coefficient.

Two exact dual norm identities bound the center intercept. For odd
width n=2d+1 its magnitude is below 13d+8. For even width n=2m it is
below 13m/2, using the last transition's offset bound four. Solving
the nonzero affine center equation gives

```math
b<\begin{cases}(13n+3)2^n,&n\text{ odd},\\13n2^n,&n\text{ even}.
\end{cases}
```

Initial padding-only states can be removed; monotonicity restores the
same bound at the original width. This covers every exact returning
core of the specified four-half-step architecture. It does not cover
arbitrary Lychrel seeds or other core periods.

At width at most 12, the largest base not excluded by size and the
known residue `b=2 (mod 4)` is 638974. The bound is conservative, with
no existence implication. Inverse integer search shows that the example
bases `10^6+2`, `10^12+2`, `2^64+2`, and `2^256+2`, conditional on
acceptance, require widths at least 13,32,55,245. No acceptance is
claimed for these examples.

The certificate saves all 256 translation assignments, three quadratic
identities, all 65 previously classified accepting paths through width
eleven, and 71 saved core controls. Independent reconstruction from the
original column equations checks 246 symbolic prefixes and 544 integer
half-steps. It imports neither the new bound library nor its generator.
The previous exploratory artifact is left unchanged: the missing
quantitative center estimate is supplied by the present proof.

```bash
python3 scripts/certify_core_base_bounds.py
python3 scripts/validate_core_base_bounds.py
python3 -m unittest tests.test_core_base_bounds -v
```

### Find exact accepted completions rather than enlarge the suffix frontier

The [completion analysis](raw-plateau-completion.md) replaces capped
suffix enumeration by an exact finite-width constraint problem. For a
low-one word `W=bV+1`, one continuing map is

```math
H=V+R_m(V)+1<b^m,\qquad V'=H+R_m(H),\qquad F_b(W)=bV'+1.
```

Two standard column additions encode this map, retaining all leading
zeros and the exact center. In base 1634, unsigned 12-bit variables
suffice: both sides of each equality are at most 3267, below 4096,
so modular overflow cannot introduce spurious solutions. Eleven
layers grow a width-eight input to a width-19 output. The implementation
uses the installed shared libz3 through ctypes; no Python solver
package is required. Independent proof validation requires no solver.

Two saved solutions have compressed endpoints `(1630,1)`, first
noncritical inner depth three, and identical four outer folded pairs

```text
(1,1), (1630,1630), (3,3), (1630,1631).
```

Their first radial sums are `[1631,1633,1633,1873]` and
`[1631,1633,1633,1632]`. The critical sums at depths one and two
propagate opposite carry drives from depth three. The exact outer
update is `v'_0=b-5+d`, giving next low compressed digits 1630 and
1629. Both next leading digits are one.

Thus eleven raw predecessors plus stable endpoints do not imply
depth at most two, and width plus those four outer pairs does not
determine the next boundary digit on this class. The drive-zero
successor also proves failure of forward invariance for the
stable-endpoint image subclass. These finite witnesses are not
asserted to lie on the seed `021` trajectory. They leave the previous
depth-eight theorem intact and narrow the sharp class-bound question
to the interval from three to eight.

Both complete eleven-edge predecessor chains, their formulas, and
all important initial attempts are saved. Integer encoding timed out;
the QF_BV sweep produced bounded `unsat`, `unknown`, and finally `sat`
results. A different prefix failed the opposite-drive width-19 query.
None of those negative or unfinished solver outcomes is promoted to
an all-width claim. Canonical witnesses use the already established
shared boundary and were found in about 0.87 and 1.07 seconds.

The independent integer validator checks 22 predecessor maps and
both successors. A separate digit-column review repeats all 24 maps,
checks every displayed witness array against the artifact, and
reviews the scope of the counterexample. No new `021` maps were
computed; its existing 8190-map cap is preserved.

```bash
python3 scripts/validate_raw_plateau_completion.py
python3 scripts/review_raw_plateau_completions.py
python3 -m unittest tests.test_raw_plateau_completion -v
# Optional rediscovery, using system libz3:
python3 scripts/probe_raw_plateau_completion.py
```

### Independent conceptual reviews

The [base-146 review](base146-core-codec-review.md) checks each reduced
production against the eighteen original paths, the inverse parsing
measure, and the finite-seed obstruction for arbitrary outer phases.
It independently verifies 400 normalized constructor prefixes and
24 members of the single-border family. The fixed-source width-32
counting gap is explicitly separated from the all-finite-seed theorem.
No correctness defect or required code change was found.

The [base-bound review](core-base-bound-review.md) reconstructs both
affine coordinates as unrestricted sparse-polynomial identities and
checks the valuation-to-absolute-value argument. It confirms both
center parities, strict constants, zero-class removal, and necessary-only
API semantics. Additional controls cover 65 zero-class sample bases,
1024 width bounds, and 2048 inverse-boundary cases. No reviewed source
or certificate was changed.

```bash
python3 scripts/review_base146_core_codec.py
python3 scripts/review_core_base_bounds.py
```

### Exclude a binary overflow family at every period

The [single-extra theorem](binary-single-extra-overflow.md) proves that
`11(01)^k` cannot be an eventually repeating overflow schedule of an
infinite positive binary trajectory for any k>=0. It includes arbitrary
digit periods and nonperiodic digit states. The earlier finite schedule
theorem supplies the small k=0,1 controls; the new argument treats
every k>=2 simultaneously.

At exterior width three, let A be the exact two-step relation `01`
and D the relation `11` on the sixteen states with even low word.
The complete Boolean relation identity `A^4=A^3` implies stabilization
for all higher powers. Both `DA^2` and `DA^3` have unique cyclic vertex
`(2,5)`. This finite identity closes the schedule-length parameter
without restricting the digit return period.

The width parameter is handled analytically. Write B=`2^m`. After
every compulsory overflow, the new state obeys
`Y'+R_m(X') >= 3B/4-1`. For the four extensions

```text
T_(a,z) = ((1+a)B/2-6, 3B/4-2+z),  a,z in {0,1},
```

the exact inverse `01` calculation gives H=`Y+R_m(X)=3B/4-2`
for all predecessors of the three bad extensions, and H=`3B/4-1`
for the good extension `(a,z)=(1,1)`. The key reversed-carry identity
is `L=R_m(output)+3Q+2C`; the terminal carry term is essential.
Its inequalities eliminate every other carry pattern and prove the
complete predecessor sets, including sufficiency.

The last `01` pair before a pulse follows a compulsory overflow.
Thus the lower bound excludes all bad extensions, and induction forces
every finite pulse prefix to

```text
S_m = (2^m-6, 3*2^(m-2)-1).
```

The coherent radial bit words are the 2-adic integers `(-6,-3)`.
They are eventually one, forcing deep high carries and a unique
exterior evolution. The first `11` takes them to `(-24,-3)`, and
each `01` doubles the magnitude of the low word while restoring
the high word -3. Hence the next pulse would have low word
`-3*2^(k+3)`, congruent to zero modulo four, instead of -6,
congruent to two. A diagonal subsequence of increasingly late finite
segments justifies this argument for actual trajectories: each fixed
prefix eventually stabilizes, without asserting an infinitely long
finite numeral.

The investigation preserves two failed scalar ranks and their exact
counterexamples, plus the width-by-width experiments that suggested
the inverse lemma. Finite return thresholds grew with width, so those
experiments alone could not prove the theorem. The final proof uses
the all-width inequalities and fixed relation identity instead.

The certificate independently reconstructs the sixteen-state seed,
revalidates the two small prior schedule certificates, and checks
43,688 compulsory-overflow transitions, 36 complete inverse sets
with 5,110 predecessors, and exact rational word formulas for
exponents three through 32. These latter bounded checks are regression
evidence for the analytic lemmas.

A [separate review](binary-single-extra-overflow-review.md) checks the
smallest-width inequality, terminal carry, converse predecessor sets,
all-cycle interpretation, and diagonal-limit reasoning. Its scalar
implementation enumerates every state and both carries at widths
four through nine, verifies the relation stabilization independently,
and directly checks an acyclic 4096-state width-seven control.
No correctness defect was found. Schedules with multiple optional
overflows remain outside this result.

```bash
python3 scripts/certify_binary_single_extra_overflow.py
python3 scripts/review_binary_single_extra_overflow.py
python3 -m unittest tests.test_binary_single_extra_overflow -v
```

### Checkpoint verification and remaining questions

The full repository suite passes **317 tests in 6.425 seconds**.
Twenty-one new tests cover codec inversion and invalid inputs,
necessary-bound arithmetic and certificate corruption, exact predecessor
chains including leading zeros, and the binary finite seed, inverse
sets, and alternating positive control. The
[saved summary](../results/constructive_checkpoint_test_summary.json)
binds the [complete log](../results/constructive_checkpoint_tests.log).
The independent validators and conceptual reviews above also passed.

The new `results/constructive_checkpoint_verification.json` manifest
binds the implementations, proof documents, artifacts, test log, and
repository audit. Its
[audit script](../scripts/audit_constructive_checkpoint.py) preserves
all frozen bindings in the
[previous context checkpoint](../results/context_checkpoint_verification.json).
Only the README and chronological experiment overview are intentionally
revised. The continued research goal remains active.

```bash
python3 -m unittest discover -s tests -v
python3 scripts/audit_constructive_checkpoint.py
```

The next structural questions are complete codecs for other accepting
bases, arithmetic organization of the bases at unbounded core width,
and using the explicit bound in complete fixed-width searches. For
binary dynamics, extend the inverse-carry argument to schedules with
multiple optional overflows. For the unresolved `021` plateau, seek
a seed-specific invariant stronger than eleven-predecessor membership
with stable endpoints, or determine the sharp uniform decision-depth
bound between three and eight. A wider autonomous radial update rule,
base-six one-run period 24, and the core return radius-six problem
also remain open.

This checkpoint adds no accepting base, numerical-tail separation,
decimal Lychrel proof, or proof that the base-1634 plateau lasts forever.
The new complete codec and parameterized obstructions are proved
structures within precisely stated classes.


## Structural continuation: base 2906, complete branch codes, and multiple binary pulses

This checkpoint turns the explicit core-base bound into a new positive
construction, completes three further core languages, and extends the
binary pulse obstruction beyond fixed periods. The plateau investigation
adds an exact seed selector and a stronger fixed-history counterexample.
All previous checkpoint sources and artifacts remain frozen. The README
and this chronological overview incorporate the new results.

### Use the analytic base bound to discover a new ordinary family

The [base-2906 derivation](base2906-smt-family.md) encodes four fixed-width
half-steps with explicit digits and Boolean carries, treating the base
itself as an unknown. The raw column equations move the two subtractive
terms to the other side, and an incremented reverse-add supplies the
other two half-steps. Their composition has target `(b-1) W 0`.
Every digit is in [0,b-1], the final carries vanish, and the strict
analytic bound makes the base interval finite at each requested width.

The integer encoding uses `ite(carry,b,0)`, keeping every constraint
linear. A separate bit-vector encoding uses two extra bits beyond the
bound's bit length; each equation side is at most 2b, so wraparound is
impossible. Excluded constants outside the interval are omitted to
prevent aliasing. These are exact column models, including centers.
The optional solver uses the installed shared libz3. Positive words
are subsequently checked by ordinary integer arithmetic without Z3.

The initial six queries use widths 12,14,16 in both encodings, the full
analytic intervals, and exclusions for fifteen previously recorded
core bases. Five return `unknown`. The width-16 integer query returns
`sat` at base 2906 in approximately 13.87 seconds. Each has a 15-second
solver limit and an independent 20-second process cap. Follow-ups at
widths 20 and 24, bases 2002 through 100000, excluding 2906 as well,
both return `unknown` under 20-second solver and 25-second process caps.
No negative classification is inferred from these seven unfinished
queries. All eight formulas are reconstructed and retained with hashes.

The discovered width-16 word is one phase of a shorter width-15 core.
Removing the single `(2905,0)` pair from its next image suggests that
source, but all four equations are checked afresh. Its most-first digits
are

```text
[726,1634,771,2827,93,2821,1507,352,
 1507,2821,92,2827,771,1634,727].
```

A complete breadth-first minimum-width prefix independently confirms
width 15 using 232 states and 306 edges and the older 256-carry oracle.
The prefix is not a complete all-width graph. The minimum concerns the
specified core equation, not all possible ordinary Lychrel seeds.

The compatible outer prefix has width 1862. Modular enumeration at
5819 gives order 2530 for -2 and exponent 668 for 3, with -1 absent
from the subgroup. A fully specified 1860-state scalar recurrence
constructs every prefix digit. Four exact outer identities then combine
with the four core half-steps. Writing M=2905, the resulting cycle is

```text
A_k = U M^k W 0^k V
H_k = P 0^(k-1) Z M^(k-1) Q
C_k = U M^k F 0^k V
J_k = P 0^(k-1) Y M^(k-1) Q
A_k -> H_k -> C_k -> J_k -> A_(k+1),  k >= 1.
```

The full intermediate core words and the construction of U,V,P,Q are
in the proof and artifact. Eight value/reversal coefficient triples
and four polynomial identities prove the transitions on the single
domain k>=1. The endpoint pairs are `(1,2903)` and `(2905,2904)`, so
no phase is a palindrome. The first seed has 3740 base-2906 digits;
its complete array and 12950-digit decimal encoding are saved. The
general polynomial engine supplies another sufficient domain k>=1878;
that conservative engine threshold does not weaken the direct k>=1
word proof.

Independent validation reconstructs the outer path, shortest-core prefix,
and coefficient identities, plus 16 ordinary column transitions at
k=1,2,7,25. The [independent review](base2906-independent-review.md)
also checks the all-parameter algebra and the exact search encoding.
It identified a validator metadata omission: `fixed_base` was not
checked against positive models. The saved discovery has no fixed-base
constraint and is unaffected. The corrected validator binds all
normalized search metadata to the specification and rejects a model
for a different requested base. Corruption controls cover this repair.

```bash
python3 scripts/validate_base2906_family.py
python3 scripts/validate_bounded_core_smt.py
python3 -m unittest tests.test_base2906_smt_family -v
# Optional finite rediscovery, saving a separate reproduction record:
python3 scripts/probe_bounded_core_bases.py
```

This adds a proved ordinary family in a base not previously recorded
here. It asserts neither literature novelty nor completeness beyond
the earlier survey ending at 2000. The decimal encoding is not a
statement about decimal reversal.

### Complete three languages and disprove the unrestricted-alphabet extension

The [branch-code proof](branch-core-codecs.md) contracts the complete
carry graphs in bases 50, 98, and 1286 into 24,60,18 recursive states.
There are 50,122,36 macro paths and 12,52,20 terminal productions.
The original graphs contain 1814,18732,8532 reachable states; their
useful subgraphs contain 174,818,184 states and 200,880,202 edges.

Useful initial and branching states are retained. Every deterministic
path supplies a literal context, and every odd or even center before
the next retained state supplies a terminal. Deterministic suffixes
may be shared; edge coverage, not disjointness, is required. Expanding
and contracting accepted paths are inverse operations. Since positional
addition uniquely determines carries, every core has exactly one path
and hence one compressed code. This is an all-width argument from
complete graphs, rather than extrapolation from sample words.

The previous unrestricted weighted alphabet model fails for all three
languages. If ell is the unique minimum width and
`F(x)=x^(-ell) T(x)`, a free alphabet would imply
`1/F(x)=1-sum_j m_j*x^j`, with all m_j nonnegative. Exact counts give
the reciprocal prefixes

```text
base 50:   1 - x - x^10 + x^11
base 98:   1 - x - x^22 + x^23
base 1286: 1 - x - x^17 - x^26 + x^27.
```

These are truncated series, not full denominators. The already forced
symbols require 3,3,14 words at full widths 18,37,34, where there are
only 2,2,13 cores. This rules out every positive weighted alphabet
with one minimum seed and the stated width statistic, even an infinite
alphabet. Restricted states and multiple seed types are outside that
negative theorem; the new codecs provide a complete restricted model.

The [literal tables](branch-core-literal-tables.md) print every production.
Independent validation reconstructs all original transitions and centers,
then checks compression coverage and the reciprocal convolutions.
Every 6,798 core through width 60 and 90 longer codes passes integer
returns and both codec directions; the longest tested widths are
521,1545,1326. Counts agree through width 100. Five regression tests
include 1100 nested padding contexts. The
[independent conceptual review](branch-core-codec-review.md) checks the
all-width inference, suffix sharing, terminal coverage, unique parsing,
and precise scope of the count obstruction.

```bash
python3 scripts/validate_branch_core_codecs.py
python3 -m unittest tests.test_branch_core_codecs -v
```

### Allow arbitrarily many binary pulses and unbounded gaps

The [multiple-pulse proof](binary-multiple-extra-overflows.md) writes
A=`01` and D=`11` for overflow pairs beginning with even low digit.
For an eventually isolated pulse sequence

```text
D A^k0 D A^k1 D A^k2 ...,  every ki >= 1,
```

infinitely many pulses force ki to tend to infinity. In particular,
optional overflows have density zero and numeral length divided by
elapsed steps tends to one half. No existence of such a sparse-pulse
trajectory is claimed. A different theorem excludes any infinite tail
of `D^2 A^ki` clusters with arbitrary positive gaps, even unbounded
and nonperiodic gaps.

At each fixed exterior width the exact relations are `D^r A^+`, r=1,2.
Positive transitive closure includes all intermediate states. Only
pulse endpoints are restricted when recurrent states are lifted to
the next width. All cycles are retained, including cycles longer than
one macro step. The candidate/edge/cyclic counts are

| Width | Isolated pulses | Double clusters |
| ---: | --- | --- |
| 3 | 16 / 54 / 4 | 16 / 31 / 4 |
| 4 | 16 / 40 / 6 | 16 / 57 / 4 |
| 5 | 24 / 53 / 5 | 16 / 32 / 2 |
| 6 | 20 / 27 / 3 | 8 / 8 / 1 |
| 7 | 12 / 7 / 1 | 4 / 0 / 0 |

The isolated language has the unique width-seven pulse state `(122,95)`.
The prior all-width inverse `01` lemma forces every fixed wider pulse
prefix to `S_m=(2^m-6,3*2^(m-2)-1)`. If a fixed gap k recurred
infinitely, a diagonal subsequence of those fixed-length segments would
have radial endpoints `(-6,-3)` in the 2-adic limit. Exact `D A^k`
evolution instead changes the low word to `-3*2^(k+3)`, contradicting
the next pulse modulo four. Thus each fixed gap occurs finitely, which
is exactly ki tending to infinity. Double clusters are already excluded
by the empty width-seven macro graph.

The width-three identity `D^3=empty` and the earlier single-extra theorem
complete the case split for every repeating `D A^k D A^l`, k,l>=0.
Any remaining nonalternating periodic candidate must mix singleton and
double D runs, with at least three optional overflows in a repeating
pair word. The restriction is on overflow schedules, without assuming
periodicity of the digit states.

The attempted union of the two macro languages fails: at width seven,

```text
(2,111) --D^2 A^4--> (6,98) --D A--> (2,111)
```

is a formal local cycle. It is not an actual infinite trajectory.
Its canonical overflow word `0101010111011111` is excluded only at
width 27 by the older fixed-schedule certificate. This records why
separate cluster exclusions cannot simply be united.

The 5122-byte certificate independently verifies 148 theorem candidates,
309 macro edges, and 1368 positive-closure entries. The alternating
positive control adds 60 candidates, 186 edges, and 562 closure entries.
Four regression tests cover the exact language operators and controls.
A [separate review](binary-multiple-overflow-review.md) checks the
quantifiers, endpoint-only lifting, fixed-gap diagonal argument,
and the remaining mixed-language scope.

```bash
python3 scripts/validate_binary_multi_extra_overflow.py
python3 -m unittest tests.test_binary_multi_extra_overflow -v
```


### Separate fixed predecessor depth from exact seed ancestry

The [history analysis](raw-plateau-history.md) starts from the compressed
map `H=V+R(V)+1`, `V'=H+R(H)`, with the exact no-overflow domain for H.
Fixed-width reversal preserves value modulo b-1, so

```text
V_(k+1) = 4*V_k + 2 (mod b-1)
V_k = 4^k*d + 2*(4^k-1)/3 (mod b-1).
```

The quotient is an integer before reduction; division by three modulo
b-1 is not assumed. A width-n word can have at most n-2 continuing raw
predecessors, because the width-one low-one word maps to a word ending
in two. At that maximal depth its ancestor has width two and equals
`1+b*d`. In every even base b>=4, its first continuation requires
`0<=d<b/2`. Multiplication by 4 is invertible modulo the odd modulus
b-1, and the allowed interval contains at most one residue representative.
Thus the output residue uniquely identifies the ancestor, and different
width-two ancestors cannot merge at a common later width.

The zero ancestor gives `F(01)=021`. Accordingly, maximal exact history
plus the residue `2*(4^(n-2)-1)/3` is equivalent to reachability from the
continuing `021` branch at width n. There are at most b/2 maximal-history
words at each width. The theorem is conditional on history growing
with width; the residue alone cannot establish that history or prove
continued survival. Parity residues modulo b+1 are also derived, but
are automatic in the image classes and do not separate these witnesses.

The old width-19 witnesses have compressed residues 478 and 1475
modulo 1633, different from the seed's 1396. Both return solver `unsat`
when asked for a twelfth predecessor at the same exact word; these
are bounded solver observations, not certified nonmembership proofs.
A new positive query instead gives a width-20 word with twelve genuine
predecessors, stable endpoints, and first decisive depth three. Its
radial sums begin `[1631,1633,1633,1951]`, giving drive one. The exact
thirteen-word chain is saved and all twelve maps are independently
checked by integer arithmetic. Its residue 1346 differs from the
width-20 seed residue 687. Increasing fixed history to twelve therefore
still does not establish the observed depth-two behavior.

A separate complete frontier calculation sharpens the earlier uniform
bound. Six states occur after seven critical edges in the accepted
P_11 prefix graph. Five have no center or surviving next pair. State
38 permits exactly `(l,l)` or `(l,l+1)`, with `33<=l<=850`, giving
1636 candidate pairs. Its previous high digit is two, so every decisive
sum is `l+2<1633`: drive zero. Exhaustive center checks at all six states
and all these successors exclude word widths through 21. Consequently,
positive-drive depth is at most seven, and any accepted depth-eight
word must have drive zero and width at least 22. Whether such a word
exists remains open; the overall bound remains eight.

The independent frontier validator reconstructs 19,602 complete pair
candidates. Separate scalar controls check all 817 admissible width-two
ancestors in base 1634 for at most 32 maps each: 25,774 continuing maps
and 465 stable input words, none with decision depth above two. This
finite control does not prove a bound. Its zero-ancestor branch reaches
only the already saved input step 31 of `021`; the original 8190-map
trajectory cap is unchanged.

All focused failed attempts are retained. Deep-frontier queries give
bounded `unsat` or `unknown`; residue-matched fixed-history completions
remain `unknown`; the opposite-drive P_12 and positive-drive P_16
queries are also unfinished. Three explicitly bounded one-coordinate
radial slices check 8,167 candidates without the requested hit. A wider
frontier scan stops at a 30-second process cap. None of these finite
negative or unfinished searches is used for an all-width inference.

```bash
python3 scripts/validate_raw_plateau_history.py
python3 -m unittest tests.test_raw_plateau_history -v
```


### Independent review, complete test run, and next structural questions

The base-2906 independent review reconstructs the literal word algebra
without importing the shell or coefficient constructor, checks all
4 starts and 232 processed BFS states, and compares 18 small exhaustive
core searches with both SMT encodings. All 28 declared artifact bindings
and all 8 query metadata/formula bindings agree. Its fixed-base validator
finding is repaired and covered by a regression test.

The binary review independently builds the complete even-low state
spaces at widths 3 through 7, without recurrence lifting. All 15 cyclic
sets for A+, DA+, and D^2 A+ match the certificate. It checks 87,296
individual projection steps and 65 forced fixed-gap segments, and
replays the mixed witness's earlier schedule certificate through empty
width 27, covering 39,372 states and 66,342 edges. The review explains
why width-dependent tail thresholds suffice and why the diagonal limit
must fix the gap before choosing subsequences.

```bash
python3 scripts/review_base2906_independent.py
python3 scripts/review_binary_multiple_overflows.py
```

The full repository suite passes **337 tests in 11.946 seconds**.
Twenty new tests cover the positive SMT witness and query metadata,
the literal base-2906 family, branch codecs and their count obstruction,
multiple-pulse language operators, and exact plateau ancestry/frontier
controls. The [saved summary](../results/structural_checkpoint_test_summary.json)
binds the tested implementations and the
[complete log](../results/structural_checkpoint_tests.log). Mathematical
validators and independent reviews also pass.

The [structural checkpoint](../results/structural_checkpoint_verification.json)
binds the new proofs, source files, results, test record, and repository
audit. Its [audit script](../scripts/audit_structural_checkpoint.py)
rechecks all frozen bindings from the
[constructive checkpoint](../results/constructive_checkpoint_verification.json),
except the intentionally updated README and chronological experiment
overview. English-script and hidden-character screening, Python/JSON
syntax, local links, embedded formula hashes, and whitespace checks
pass. This remains a progress checkpoint of the active research goal.

```bash
python3 -m unittest discover -s tests -v
python3 scripts/audit_structural_checkpoint.py
```

The next targets are arithmetic relations among accepting bases beyond
2000, more efficient exact variable-base searches, and smaller useful
presentations of the complete restricted codecs. The binary frontier
now consists of mixed singleton/double pulse runs and possible sparse
nonperiodic isolated pulses. For base 1634, fixed-depth history still
needs a stronger seed-specific invariant; the exact residue selector
requires maximal history, and depth-eight attainability is open.
Base-six one-run period 24 and the core return radius-six problem also
remain open. This checkpoint gives no decimal Lychrel proof or perpetual
base-1634 plateau proof.


## Symbolic width fifteen, base 27026, mixed pulses, and uniform buffers

This continuation prioritizes exact structures across bases. The
previous structural checkpoint remains frozen; only this chronological
overview and the README are updated. The new results have explicit
width, language, or predecessor-depth scopes. All important algebra,
rejected constructions, resource limits, and reproduction commands are
recorded in the linked English proof documents and artifacts.

### Classify all bases at bounded core width by symbolic elimination

The [new symbolic recurrence](parametric-core-layers.md) retains the
original exact affine digits and interval/progression base domains.
For legal paired digits,

```text
y_L - y_R = e_L - e'_R - b*(e'_L - e_R).
```

If the two large carry bits differ, the legal digit-difference interval
forces the digits to be zero and b-1. Therefore the ordinary choice
`e'_L=e_R` is supplemented by the opposite choice only on the exact
sum-equality domain `S_y=b-1`, with unequal old e carries. The same
argument applies to the z pair. Solving the pair sums eliminates two
digit variables; every reconstructed digit receives exact integrality
and range checks. The original even and odd centers are retained.
This proves equivalence to the original 256-carry transition before
any search is run. The fixed-numerical-base four-successor bound is
not assumed to hold for a symbolic union of bases.

The complete search through width fifteen has successive layer sizes
`4,46,252,1061,4225,16712,66165,263356`. It visits 351,821 symbolic
states and generates 351,817 edges, with 180 retained accepting paths.
The one-million-state cap is not reached; the run takes about 32.32
seconds. Merging identical states with identical exact domains at the
same depth preserves existence, not all word counts. Every accepted
base domain is a singleton. The complete base/minimum-core-width list is

```text
2:2, 26:3, 50:7, 98:14, 146:5, 482:8,
1010:15, 1106:12, 1286:7, 2906:15,
27026:13, 34706:11, 51326:15.
```

The two new repository bases are 27026 and 51326. Their odd-center
equations are respectively `(27026-b)/16384=0` and
`(51326-b)/65536=0`. Both full digit/carry witnesses are saved. There
is no upper base cutoff, but omitted bases may have wider cores.

An independent validator imports neither the new elimination nor its
traversal. It rebuilds every complete layer with the original 256-carry
generator, matching canonical hashes of the exact frontier sets, all
acceptances, and all minimum widths. The replay completes in about
561.47 seconds. Separate integer equations verify all 180 positive
paths, including 1,014 path edges and all four half-steps per return.
The [conceptual review](parametric-core-layers-review.md) additionally
checks both exceptional carry signs, domain completeness, both center
parities, and the scope of parent merging. The two symbolic traversals
share the frozen domain arithmetic, whose previous independent audit
remains a stated dependency.

```bash
python3 scripts/search_parametric_core_layers.py --maximum-width 15
python3 scripts/validate_parametric_core_layers.py
python3 scripts/review_parametric_core_layers.py
```

### Turn the base-27026 core into an ordinary Lychrel family

The [same proof document](parametric-core-layers.md) gives every digit
of the new construction. Modulo 54059, the order of -2 is 27029 and
three occurs at exponent 22532, while minus one is absent. The outer
arithmetic theorem gives minimum prefix width 4497. A finite recurrence
defines the full outer word U through 4,495 distinct scalar states;
fixed-width reversal then defines V, P, and Q. Four exact outer
identities couple these words to the width-thirteen core W and its
three intermediate words Z, F, and Y.

With M=27025, the four literal phases are

```text
A_k = U M^k W 0^k V       H_k = P 0^(k-1) Z M^(k-1) Q
C_k = U M^k F 0^k V       J_k = P 0^(k-1) Y M^(k-1) Q
A_k -> H_k -> C_k -> J_k -> A_(k+1), for every k >= 1.
```

Concatenation gives exact value and reversal polynomials in q=b^k.
The independent validator derives all eight polynomials literally,
checks all four coefficient identities, and checks the fixed digit
bounds. Unequal endpoints `(1,27023)` and `(27025,27024)` prove that
every phase remains nonpalindromic. Induction proves ordinary Lychrel
behavior for every A_k. The first seed has 9008 base-27026 digits;
its 39,918-digit decimal encoding names the integer, not a decimal-base
reversal theorem. The artifact contains the full digit array and encoding.

The general polynomial engine has the conservative sufficient threshold
k>=4511; the literal argument proves k>=1, including empty k-1 runs.
Sixteen complete digit-column transitions at k=1,2,7,25 serve as
implementation controls. Minimum core width is thirteen in this
architecture; global seed minimality and literature novelty are not
claimed. For the other new core base 51326, the complete -2 orbit
modulo 102659 has order 5100 and omits three. That excludes this outer
architecture at every prefix width, while leaving other constructions
open.

```bash
python3 scripts/certify_parametric_shell_family.py
python3 scripts/validate_parametric_shell_family.py
python3 -m unittest tests.test_parametric_core_layers -v
```

### Explain failed carry splices without extrapolating repetitions

The [base-2906 carry analysis](base2906-carry-structure.md) finds an exact
accepted base-26 prefix of the 2906 path. The width-fifteen paths for
1010 and 2906 share only carry vertex `01101100`, at depths four and
two. Both cross-splices fail digit inequalities for every base. Shared
carry bits alone do not identify the affine digit coordinates.

A fixed catalogue contains exactly the 65 older width-eleven accepting
paths and the shortest 1010 and 2906 paths: 57 vertices, 78 edges,
and seven cyclic strongly connected components, all simple cycles.
Only two cyclic components meet the 2906 backbone. From its unmodified
prefix, the two-cycle forces `5b<=-382`; the four-cycle forces a
nonnegative digit requiring b<=8 while its prefix requires b>=2906.
Both fail within their first traversal. Considering the first inserted
excursion therefore excludes arbitrary positive repetitions at arbitrary
multiple sites in this precise catalogue. The catalogue is not silently
enlarged by the new width-fifteen classification.

The 1010 path's own two-cycle, with its prefix and suffix held fixed,
allows exactly one traversal. Zero traversals fail a suffix bound;
the second traversal fails before any suffix. A separate fixed-Q1,
width-fifteen edit ball of radius five finds only the original 2906
path and the known base-26 word `W 0^3 complement(W) M^3 W`.
Its seven frontier counts are `16,71,276,1066,4177,4421,4925`.
The new checker independently verifies 16 rational traces, 90 symbolic
edges, six empty-prefix proofs, seven integer witnesses, and the entire
catalogue. It checks accepted edit paths and distances but does not
independently re-enumerate that edit frontier; that limited scope is
explicit in the artifact.

```bash
python3 scripts/validate_base2906_carry_structure.py
```

### Exclude alternating singleton and double binary clusters

Let A=01 and D=11 denote binary overflow pairs. The
[mixed-language theorem](binary-mixed-pulse-languages.md) excludes every
infinite positive trajectory eventually following

```text
D A^k0 D^2 A^l0 D A^k1 D^2 A^l1 ... , all k_i,l_i >= 1.
```

The gaps may be independently chosen, unbounded, and nonperiodic.
Two explicit macro phases enforce singleton/double alternation. Exact
finite reachability computes all positive powers A+, without a gap
cutoff. Retaining every cyclic endpoint and all four one-bit lifts
preserves every possible higher-width cycle; intermediate states are
not restricted to that endpoint set. The complete recurrent graph is
empty at exterior width 27. An actual infinite trajectory eventually
has disjoint width-27 exterior blocks and would give an infinite path
in a finite acyclic graph, which is impossible.

The certificate independently reconstructs 21,564 candidate vertices,
194,395 macro edges, and 154,713 pair relations, with 3,222,984 closure
visits. An intermediate width-six result forces every recurrent
singleton gap to equal one, but the final certificate retains full A+
at both phases and does not assume that restriction. Ordinary alternating
and unrestricted mixed-union controls survive their stated small widths.
The width-seven formal mixed cycle is preserved as a control and is
not mistaken for an actual infinite trajectory.

The first run hits its 20,000-pair-state cap during width nineteen
and supplies no exclusion. The complete retry permits 100,000 such
states, peaks at 21,326, and stops at empty width 27 before the requested
width limit forty. Candidate, relation, closure-visit, edge, and time
caps are also explicit; no partial layer is accepted as a proof.
Five tests include corrupted certificates and every forced cap.

Together with the earlier isolated-pulse, double-cluster, and D^3
results, the theorem excludes every periodic `D A^k D A^l D A^m` for
k,l,m>=0. Remaining nonalternating periodic pair words need at least
four optional overflows and a cluster order beyond strict alternation;
the smallest remaining cyclic run order is `(1,1,2)`. No arbitrary
mixed-order or eventual-alternation theorem is asserted.

```bash
python3 scripts/validate_binary_mixed_pulses.py
python3 -m unittest tests.test_binary_mixed_pulses -v
```

### Defeat the fixed-history plus residue invariant constructively

The [constant-center lemma](uniform-plateau-buffers.md) works in every
even base b>=4. With least-first digits, equal-width flanks, and L>=4,

```text
F([1]+A x^L B) = [1]+A' T_b(x)^(L-3) B',
|A'|=|B'|=|A|+2.
```

Continuation and both new flanks are independent of L. The two constant
regions reset the incoming carry because 2x and 2h cannot equal the
odd critical sum b-1. Here `c=floor(2x/b)`, `h=2x-(b-1)c`,
`d=floor(2h/b)`, and `T_b(x)=2h-(b-1)d`, congruent to 4x modulo
b-1. The protected output center has exactly L-3 digits. An initial
center of length at least 3k+1 therefore allows any nonnegative
insertion E to propagate through k checked maps, for both parities of E.

A single bounded SAT query finds the base-1634 ancestor
`[1,0,0,852,22^37,1633,476,892]`. Eleven exact maps leave a protected
center `390^4`, raw width 55, stable endpoints, and decisive radial
depth three with drive one. The query has a 15-second solver cap and
18-second process cap; its roughly 8.99-second SAT result is used only
as a positive witness. No solver negative result enters the theorem.

Insertion changes the final compressed residue to `550+390E` modulo
1633. The required seed residue is `q(n)=2*(4^(n-2)-1)/3`. Its period
is 385, and `gcd(385*390,1633)=1`. Writing E=s+385t reduces matching
to 385 exact linear congruences. Their smallest nonnegative solution
is E=1574. Every E=1574+628705j consequently produces a P11 word at
raw width `1629+628705j` with the correct seed residue and depth three.
The automatic parity residue modulo 1635 also matches, hence so does
the combined residue modulo b^2-1.

This infinite family disproves the proposed all-width implication from
P11, stable endpoints, and both residues to depth at most two. It does
not assert arbitrary history depth or an infinite trajectory. The first
member differs from the frozen actual seed state at input step 1626:
its compressed endpoints are `(1630,1)` instead of `(953,0)`. No later
family member is asserted to be off-orbit. The maximal-history selector
still requires n-2 predecessors; eleven do not supply those predecessors.
The actual seed trajectory cap remains 8190 maps.

Independent integer arithmetic checks 22 chain maps, two next maps,
24 protected phase words, all 385 congruence classes, both residues,
and the saved seed comparison. Finite exhaustive controls cover 4,058
flank/digit configurations and 16,232 complete raw maps across bases
4,6,10,14 and center lengths 4,5,6,9. Those controls support the
implementation; the carry-reset proof establishes arbitrary insertion.

```bash
python3 scripts/validate_uniform_plateau_buffers.py
python3 -m unittest tests.test_uniform_plateau_buffers -v
```

### Independent conceptual reviews

The [binary review](binary-mixed-pulse-review.md) independently derives
the projection carry `floor((a+z+h)/2)` and verifies that overflow and
phase survive projection. It explains why every full-graph cycle is
retained by the candidate lift and why arbitrary independently varying
gaps are covered. Controls check 5,440 projections, all sixteen D^3
sources at width three, the width-seven mixed cycle, and the four-A
return. All cyclic zero-gap cases of the three-pulse corollary are
covered. This review does not replace the complete closure/SCC audit.

The [buffer review](uniform-plateau-buffers-review.md) independently
derives both terminal-carry conditions and the exact L-3 overlap.
It verifies 36 original integer raw maps and builds twelve separate
symbolic flank certificates, with 48 rational coefficient equalities
proving every insertion E>=0 for the explicit chain. A complete
628705-step arithmetic-period scan independently recovers all 385
matching classes and minimum insertion 1574. Both insertion parities
and both b+1 residues are checked. Eleven predecessors are established,
not proved to be the maximum history of these words.

All three independent conceptual reviews report no defect in the
stated theorems or their quantifiers. They preserve the author sources
and bind the reviewed source bytes in their reports. The root also
reruns the standalone carry-structure, uniform-buffer, and binary-mixed
validators successfully; the completed full old-256 symbolic replay
is retained without an unnecessary second expensive run.

```bash
python3 scripts/review_parametric_core_layers.py
python3 scripts/review_uniform_plateau_buffers.py
python3 scripts/review_binary_mixed_pulses.py
```

### Full verification and remaining research targets

The full repository suite passes **351 tests in 15.041 seconds**.
The [complete test log](../results/parametric_checkpoint_tests.log) and
[source-bound summary](../results/parametric_checkpoint_test_summary.json)
record all fourteen new regression tests and the unchanged source bytes
of all 314 Python files during the run. The new tests cover exact
symbolic successor sets and corruption rejection, the literal family,
constant-center propagation and residues, and binary language/cap controls.

The [repository audit](../results/parametric_repository_audit.json)
checks 473 current file bindings and all 403 frozen bindings of the
preceding structural manifest. Only the intentionally updated README
and chronological experiment overview are excluded from preservation.
English-script, hidden-character, whitespace, syntax, and local-link
checks pass; embedded formulas and all four saved SMT2 files are also
checked. Mathematical validators remain separate from file-integrity
auditing. The new progress manifest is saved as
`results/parametric_checkpoint_verification.json`; the preceding
structural manifest and its bound sources remain unchanged.

```bash
python3 -m unittest discover -s tests -v
python3 scripts/audit_parametric_checkpoint.py
```

The next arithmetic target is a structural explanation of the accepted
bases, using the new exact affine paths and the complete width-fifteen
classification. Extending core width is a possible tool, not by itself
a theorem about infinitely many accepting bases. The 2906 first-insertion
obstruction rules out the stated catalogue-pumping route and suggests
studying changes of carry backbone or digit-coordinate invariants.

For binary trajectories, the next unsolved mixed cluster order is
`(1,1,2)` and general nonperiodic mixtures remain open. A proof must
preserve arbitrary gaps and all digit cycles, as the present phase
construction does. For the base-1634 plateau, the explicit residue-matched
P11 family requires stronger seed-specific information than fixed history
and the two elementary reversal residues. Maximal history is sufficient
for the exact selector, but a finite continuation invariant remains
unknown. Depth-eight attainability, the core radius-six problem, and
base-six one-run period 24 are unchanged. This is a progress checkpoint
of the active research goal; it establishes neither a decimal Lychrel
number nor perpetual survival of the base-1634 `021` plateau.

## Arithmetic progression obstruction and three-cluster normal form

This continuation prioritizes provable cross-base structure. Every
important intermediate argument, unsuccessful restricted search, and
resource cap is retained in the linked English notes and artifacts.
The preceding parametric checkpoint is preserved; only this chronological
log and the README are revised. No new ordinary Lychrel family is claimed
in this round.

### An infinite outer family that fails at the core

The [quotient construction](quotient-outer-family.md) starts from the
necessary outer equation `2b+7 | 3*(-2)^a-1`. Taking the whole positive
numerator as the modulus forces divisibility by four in the earlier
family. A quotient congruent to five modulo eight instead makes the
modulus three modulo eight, consistent with the required core class
`b=2 mod4`. Thirteen supplies such a quotient:

```text
a_j = 8+12j
M_j = (3*2^a_j-1)/13 = 2*b_j+7
b_j = (384*4096^j-46)/13
b_0 = 26; b_(j+1) = 4096*b_j+14490.
```

Every base is two modulo twelve; all later members are 26 modulo 128.
The first values are 26, 120986, and 495573146. These elementary
congruences are necessary filters, not core-existence evidence.

The exact minimum outer prefix width is `a_j`, for every j. Write
`q=-2`, `a=a_j`, and `M=M_j>=59`. The inequality
`3*2^(a-4)+1<M` follows from `14<9*2^(a-4)` and rules out both an
earlier inverse-three hit and a minus-one hit through exponent a-4.
An inverse-three hit at a-r, r=1,2,3, would make M divide one of
`-3,3,-9`. A minus-one hit at a-r, r=0,1,2,3, would make M divide
one of `4,-5,13,-23`. These are nonzero and smaller than M. Thus
the exact outer arithmetic criterion applies with first exponent a.
No primality assumption or enumeration of the full multiplicative
orbit enters this all-index proof. Seven saved controls, j=0,...,6,
check 315 earlier exponents and 28 original outer integer identities.

Numerical core probes used a 60,000-state and eight-second cap. Base
26 accepts its width-three core `[6,14,7]`; both larger sampled bases
close complete rejecting 44-state graphs. Exact symbolic exploration
then closes the entire domain `b=26 mod128, b>=154` with 48 states
and 48 edges. The graph's shortest-depth layers contain 4,12,16,16
states and respectively 16,16,16,0 outgoing edges. It has 37 dead
states and only the zero-boundary padding self-loop. Forty states
retain the original domain; four refine to `154 mod256`, and four
to `26 mod256, b>=282`.

Twelve possible odd-center equations and three possible even-center
equations have no root on this domain. The exact equations, complete
affine states, and domains are saved. Merging identical state/domain
pairs across depths is valid because successors and center acceptance
depend only on that pair. The complete graph therefore covers all core
widths and arbitrary padding. An independent Fraction implementation
checks every one of the 256 carry choices at every state: 12,288 choices
in total, with complete outgoing sets, reachability, and both center
parities. Together with the base-26 positive control, this proves:

```text
Among all integer bases b=26 mod128, the specified four-half-step
returning core exists if and only if b=26.
```

All later members of the infinite outer family consequently fail this
architecture. This is a complete arithmetic-progression theorem, not a
sample-based extrapolation. It leaves different return periods and
other Lychrel constructions open.

The adjacent `90 mod128, b>=90` symbolic domain remains incomplete.
With an atomic-source threshold of 3,000, its last full source expansion
reaches 3,010 states, of which 2,245 are pending. It includes the known
accepting base 2906. That capped exploration supplies no negative claim.
The separate `154 mod256` domain closes with 44 states and 44 edges.

```bash
python3 scripts/validate_quotient_outer_family.py
python3 -m unittest tests.test_quotient_outer_family -v
```

### Classify controlled carry insertions and isolate Diophantine targets

The [width-fifteen catalogue experiment](width15-carry-pumping.md)
forgets digit coordinates in the 180 saved accepting paths to obtain
73 carry vertices, 132 edges, and 1,024 simple cycles. Repeating one
chosen simple cycle at one insertion position, with a fixed accepting
suffix, gives 245,322 distinct templates. Shared-prefix caching reduces
their exact evaluation to 2,496 edge-domain queries. It does not relax
any digit inequality, integrality condition, or acceptance requirement.

The final classification is:

| Conclusion for every repetition count | Templates |
| --- | ---: |
| Only the original base, by a full numeric-state loop and rigidity | 369 |
| No positive insertion, by an impossible prefix at repetition at most four | 244900 |
| Only the zero-insertion base-two case, by norm or divisor bounds | 38 |
| Unresolved beyond the checked first 32 repetitions | 15 |

The impossible-prefix counts at repetitions 1,2,3,4 are respectively
244578,286,13,23. Every longer repetition contains that same invalid
prefix. Forty-three cases initially reached only a finite base domain;
continuing those domains proves their subsequent prefix failures.
They are included in the final exclusions. This distinction preserves
the original finite observations and the later all-repetition argument.

Each fixed carry self-loop has linear part
`A=[[-3,-2],[2,-4]]/4`. Centering at its affine fixed point preserves
`Q(u,v)=4u^2-2uv+4v^2`. Substituting the retained suffix gives a
center line; Cauchy--Schwarz in Q gives an exact necessary quadratic
inequality in b. Twenty-five distinct state/suffix forms are retained.
For two orientations, the additional identity
`(32K)^2-(16(b-1)+45)^2=375` bounds b by nine. The associated
progressions then leave only base two, which disappears from the prefix
domain within two inserted loops. These arguments resolve 38 templates.

For the shortest base-51326 loop, the center residual is
`(C_n*b+D_n)/(65536*4^n)`, with both sequences satisfying
`X_(n+2)=-7X_(n+1)-16X_n`. A Wronskian identity and oddness imply
`C_n | 5555` at any integer center base. The scaled quadratic norm is
a nonsquare modulo 101, so 101 cannot divide C_n. Since `C_n=7 mod8`,
only `C_n=-1` or `C_n=55` remains possible, for every n.

For the shortest base-27026 loop, a nonzero fixed-point residual adds
the characteristic root four. The correct recurrence is
`X_(n+3)=-3X_(n+2)+12X_(n+1)+64X_n`. The dual quadratic form gives
the identity, with `E=4^n`,

```text
38*C_n^2 -29*C_n*D_n +8*D_n^2 +586320*C_n*E
 -281280*D_n*E +1758438400*E^2 = 0.
```

An integer base requires `C_n | D_n`, hence `C_n | 25*149*461`.
A closed 25-step modular orbit removes factor 149 for all n; comparing
5-adic valuations removes divisibility by 25. The same residue seven
modulo eight leaves exactly `C_n=-1` or `C_n=-2305`.

These are all-index necessary target equations, not their solutions.
The 15 unresolved templates have nine distinct state/suffix forms:
six templates from base two, six from base 1106, two padded versions
of the 27026 loop, and one from 51326. Their first 32 positive
repetitions give no new accepted base. Arbitrary mixed or nested
excursions and other carry paths remain outside this experiment.

The independent audit reconstructs all 1,024 cycles, replays all
245,322 templates, recomputes 1,657 successful and 839 empty edge
domains, and checks all 25 norm certificates and both recurrence
reductions. The two focused original cores also pass integer return
controls. A compressed audit retains every outcome and edge query.

```bash
python3 scripts/validate_width15_carry_pumping.py
```

### An arbitrary-gap necessary form for binary order (1,1,2)

Write A=01 and D=11 for two-step overflow labels, not numeral digits.
The [new binary theorem](binary-three-cluster-normal-form.md) considers
every infinite tail

```text
D A^a_i D A^b_i D^2 A^c_i ... , a_i,b_i,c_i >= 1.
```

The gaps may be independently variable, unbounded, and nonperiodic.
Exact positive-power closure of A permits every finite positive gap.
A three-phase macro graph tracks the successive run lengths 1,1,2;
all cyclic states survive each exterior-bit lift. Projection preserves
overflow labels and the gap length, so wider actual trajectories cannot
escape the retained graphs. Every infinite finite-state path eventually
stays in one SCC, where the recurring gap restrictions apply.

Width six forces the second singleton gap to be one. At width fourteen,
the three recurring source counts are 119,146,241. The two singleton
phases have 531 and 779 internal gap-one edges, and no internal edge
with gap at least two. The double phase has no internal edge with gap
one, two, or three. Therefore eventually

```text
a_i = b_i = 1, c_i >= 4.
```

At width fifteen, complete boundary sets of sizes 236,286,424 force
low/high blocks `00000110/11000000`, `0110110/1101100`, and
`1111110/1111111`, respectively. Low blocks are displayed most-first
despite representing the low end of the numeral. These are common
prefixes of the certified sets, not unique states at every width.

A sparse product automaton provides an equivalent implementation with
seven control nodes. Its final node in each cluster consumes A either
by staying or by advancing, so every completed gap is positive. Pure
A-loop SCCs describe an unfinished infinite gap and are discarded;
all internal vertices and edges of SCCs with recurring cluster starts
are retained. Both representations have exactly equal boundary sets
at every width 3--15. A normalized automaton with the proved gaps has
the same boundary sets at widths 14 and 15.

Each complete normalized block has c+6 pairs and c+10 overflows over
2c+12 additions. Since c>=4, its growth ratio is at most 7/10. A
partial block adds at most four optional overflows; its bounded error
vanishes asymptotically. Thus the length growth liminf and limsup lie
between 1/2 and 7/10. A periodic schedule with exactly four optional
overflows, after the preceding exclusions, must have form
`(DA)^2 D^2 A^k`, k>=4. This language is not excluded or constructed.

All unsuccessful extensions remain separate from the certificate:
the initial macro run caps at width 16 with 200,000 edges; a normalized
supermacro caps at width 18 with one million edges; the sparse product
completes width 19 but needs 283,728 candidates at width 20, above its
200,000 cap. Fixed k=4,5,6 controls respectively cap at width 26,
retain 2,044 states at width 28, and cap at width 19. A broader short
segment retains states at widths 3--8 and gives no general rule about
every singleton preceding a double. No capped or nonempty graph proves
an infinite trajectory. The certificate's independent product replay
checks 38,152 candidates, 101,670 edges, and 35,832 pair relations,
alongside the complete macro and normalized controls.

```bash
python3 scripts/validate_binary_three_clusters.py
python3 -m unittest tests.test_binary_three_clusters -v
```

### Complete insertion arithmetic and an obstruction to short returns

The [uniform-buffer arithmetic proof](uniform-buffer-arithmetic.md)
extends residue correction to every even b>=4, including nonunit and
zero center digits and the case `3 | b-1`. Put M=b-1 and
`q(n)=2*(4^(n-2)-1)/3`, with integer division before reduction.
Choose T with `4^T=1 mod(3M)` and write E=s+Tt, `0<=s<T`.
Matching a width-n residue r with center x is exactly

```text
T*x*t = q(n+s)-r-s*x (mod M).
```

With `g=gcd(T*x,M)`, there is a solution precisely when g divides
the right side; each such s supplies one t class modulo M/g. This
classifies all insertion lengths modulo `T*M/g`. Under a continuing
protected-center map, `(r,x,n)` becomes `(4r+2,4x,n+1)` modulo M.
Since four is a unit, the complete successful insertion set is unchanged.
The quantity `J=3r+2` also scales by four.

In base 1634, `M=23*71` and four has orders 11 and 35 at those
primes. These generate all nonzero squares; their coprime orders let
the phase requirements combine. At precisely the primes dividing x,
`3r+2` must be a nonzero square. This is necessary and sufficient,
independent of starting width. The counts are:

| Center gcd with 1633 | Center digits | Matchable residues | Classes per matchable residue | Insertion period |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1540 | 1633 | 385 | 628705 |
| 23 | 70 | 781 | 35 | 27335 |
| 71 | 22 | 805 | 11 | 8855 |
| 1633 | 2 | 385 | 1 | 385 |

The continuing family `[1,1542,23^(4+E),0]` has residue one modulo
23, so its J is the nonsquare five. No insertion ever matches the
seed residue. For unit centers every finite protected history can
instead be residue-corrected; this provides no missing predecessors.

Consider fixed equal flanks A,B and the same center digit x, with
`F^R([1]+A x^L B)=[1]+A x^(L+R) B` for every sufficiently large L,
all R maps continuing. The bulk and residue updates force

```text
(4^R-1)*x = 0 (mod M)
(4^R-1)*J = 3*R*x (mod M).
```

For base 1634 set `m=1633/gcd(x,1633)`. These imply
`m*ord_m(4) | R`. A single seed-compatible family member makes J
a unit, strengthening this to `385*m | R`. In particular, unit
centers require `628705 | R`, and every seed-compatible center type
excludes periods 1--384. This is an arbitrary-flank-width necessary
condition. It does not construct a return or exclude nonperiodic or
more complicated boundaries.

Separately, 128 exact maps from the earlier matched nonseed ancestor
end at raw width 1746 with protected center length 1227. All 129
states retain the required seed residue and differ in saved exterior
digits from corresponding actual seed steps 1615--1743. The stable
phases 7--12 have decision depths 1,1,1,1,3,1; phase eleven is the
old P11 counterexample. The endpoint at phase 128 is not a P128
depth-three counterexample. The actual seed cap stays at 8190 maps.

The complete restricted one-flank predecessor family has 3,267 cases
and no match to the specified ancestor's radial vector. Twelve
period-one formulas for endpoint center digits and flank widths 1--6
return bounded `unsat`, with three-second solver and five-second
process caps. Their formulas are reconstructible and hash-bound;
their negative responses are not used as all-width theorems.

Independent validation checks 1,256 small-base parameter cases and
53,560 insertion values, the full 628,705-value insertion period,
all 128 genuine integer maps, 129 saved seed comparisons, and the
3,267 predecessor controls. Six targeted tests pass.

```bash
python3 scripts/validate_uniform_buffer_arithmetic.py
python3 -m unittest tests.test_uniform_buffer_arithmetic -v
```

### Independent conceptual reviews and validation boundaries

The [quotient-family review](quotient-outer-family-review.md) finds no
conceptual defect. In addition to reviewing the complete exponent
ranges, it rederives all four initial boundary classes by enumerating
64 outer carry assignments over the entire half-line `b=154+128k`.
Exact affine digit inequalities and integrality leave precisely those
four classes. It independently reconstructs the graph shape and all
center equations and replays the 12,288-choice validator read-only.

The [carry-pumping review](width15-carry-pumping-review.md) imports no
existing arithmetic implementation. It rederives all 25 norm
certificates, both recurrence operator identities, the Wronskian and
norm algebra, every conic coefficient, and the complete modular orbit.
It confirms the stated limitations on repetitions and template scope.
Neither target equation is silently treated as solved.

The root review also checks the arbitrary-gap SCC and projection
argument, the sparse graph's recurring-cluster acceptance condition,
the bounded partial-block error in the growth bound, and the uniform
buffer's insertion and return-period congruences. No conceptual defect
is found. The binary and buffer standalone mathematical validators
are replayed read-only and exactly reproduce their saved result objects.
All author files remain unchanged after their package freezes.

```bash
python3 scripts/review_quotient_outer_family.py
python3 scripts/review_width15_carry_pumping.py
```

### Full verification and the remaining questions

The full suite passes **366 tests in 16.807 seconds**. The
[test log](../results/arithmetic_checkpoint_tests.log) and
[source-bound summary](../results/arithmetic_checkpoint_test_summary.json)
record fifteen new tests and unchanged bytes for all 334 Python files
during the run. Focused corruption and cap controls accompany the
mathematical positive and negative cases; the complete pumping replay
is recorded separately from the unit-test count.

The arithmetic repository audit replays **448 frozen bindings** from
the parametric checkpoint, excluding only the intentionally revised
README and chronological experiment log. It checks all current source
bindings, parses the new JSON and compressed certificates, reconstructs
all twelve bounded buffer formulas, and screens English script, hidden
characters, whitespace, Python syntax, and local links. These integrity
checks do not substitute for the independent mathematical validators.
The new manifest records the test sources, proof documents, artifacts,
review conclusions, and explicit research limits. Earlier manifests
and their bound files remain unchanged.

```bash
python3 -m unittest discover -s tests -v
python3 scripts/audit_arithmetic_checkpoint.py
```

The arithmetic frontier is now more precise: solve the two-target
recurrence equations for the remaining loops, investigate carry changes
beyond single-cycle fixed-suffix insertion, and seek accepting structures
outside the rejecting progression. The outer quotient construction
alone cannot supply a new core in its later bases. The neighboring
symbolic domain remains capped and should not be read as an exclusion.

For binary trajectories, `(DA)^2 D^2 A^k`, k>=4, is the remaining
four-optional-overflow periodic form; the arbitrary-gap version and
more general mixed orders are unresolved. Growing retained graphs
provide neither existence nor all-width survival. For the base-1634
plateau, residue correction can preserve any already available finite
unit-center history, but does not manufacture that history. Short
fixed-fringe periodic returns face the new period divisors; aperiodic
boundaries and stronger seed-specific invariants remain possible routes.

Depth-eight attainability, core return radius six, and base-six one-run
period 24 are unchanged. This is another research progress checkpoint
of the active exploration goal, not a proof of a decimal Lychrel number
or perpetual survival of the base-1634 `021` seed.

## Odd-prime matrix lifting and a complete dyadic core-base sieve

The previous goal turn made concrete progress: it closed an unbounded
base progression, proved a binary necessary normal form, and reduced
two unresolved carry loops to finite recurrence target sets. At the
opening of this continuation, all 502 bindings of the arithmetic
checkpoint were independently rehashed and matched. That checkpoint
and all its frozen files are preserved, apart from the two chronological
overviews. The work below attacks the unresolved target equations rather
than extending their finite repetition budget.

### Solve the base-27026 target equations for every index

The [new proof](base27026-self-loop.md) begins with the frozen necessary
condition `C_n in {-1,-2305}` and the exact cubic recurrence

```text
C_(n+3) = -3*C_(n+2)+12*C_(n+1)+64*C_n
(C_0,C_1,C_2) = (-1,-39593,81327).
```

Its companion matrix is
`T=[[0,1,0],[0,0,1],[64,12,-3]]`. A complete nine-state orbit modulo
19 omits residue 13, excluding -2305 at every index. Closing the
entire recurrence state, rather than only its first coordinate, makes
this an all-index periodic argument.

For the other target, the exact identity is

```text
T^3 = I+3B
B = [[21,4,-1],[-64,9,7],[448,20,-12]].
```

With `ell=(1,0,0)` and `v=(-1,-39593,81327)^T`,
`ell*B*v=-239720=1 mod3`. Modulo three the initial sequence cycles
through 2,1,0, so a hit of -1 can occur only at n=3m.

For any odd prime p, integer matrix B, integer vectors ell,v, and
`ell*B*v!=0 mod p`, the matrix binomial theorem proves

```text
v_p(ell*((I+pB)^m-I)*v) = 1+v_p(m),  m>0.
```

The linear term has exactly that valuation. For k>=2, the identity
`k*binom(m,k)=m*binom(m-1,k-1)` makes every higher term divisible by
at least `p^(v_p(m)+k-v_p(k))`, and `k-v_p(k)>=2` for odd p.
It cannot cancel the first term. This is an all-index proof; checking
a sample of m values would not replace it.

Applying this lemma gives the stronger exact result
`v_3(C_n+1)=v_3(n)` for every positive n. Thus `C_n=-1` occurs only
at n=0. Together with the mod-19 exclusion, no positive traversal
of this self-loop has an integer center base. The identical state
and suffix in source rows 131 and 142 cover both padded templates.

An initially plausible 2-adic valuation formula failed at n=8 and
was discarded. The small-prime discovery scan and its one-million-state
per-prime cap are recorded separately from the short complete orbit
used in the theorem. Independent checks cover both template identities,
the exact matrix identity, 1,002 finite valuation controls, and 8,128
binomial controls. The controls audit transcription; the binomial
lemma proves the unbounded claim.

```bash
python3 scripts/validate_base27026_self_loop.py
```

### Solve the base-51326 target equations for every index

The [second loop proof](base51326-self-loop.md) uses
`X_(n+2)=-7*X_(n+1)-16*X_n`, initial C values -1 and 56727, and
the frozen necessary target set `{-1,55}`. The initial pair modulo
19 has period three, with first coordinates 18,12,8, excluding 55.
Modulo 17 the initial pair has period eight, with first coordinates
16,15,13,9,1,2,4,8; a hit of -1 therefore requires n=8k.

For `T=[[0,1],[-16,-7]]`, exact multiplication gives

```text
T^8 = I+17B
B = [[3071,1561],[-24976,-7856]].
```

The projected derivative is `88547776=12 mod17`, a unit. Matrix
lifting now proves `v_17(C_(8k)+1)=1+v_17(k)` for every positive k.
Consequently -1 occurs only at n=0 and 55 never occurs. The retained
center equation therefore has an integer base only before insertion,
at the original base 51326. This resolves one additional old template.

The independently written proof also gives the lifting lemma by
induction on prime powers, followed by a unit power. Its higher-term
divisibility is valid at p=3 as well as larger odd primes. A failed
shortcut is retained: the three-step initial-vector period modulo 19
does not imply `T^3=I mod19`, which is false here. The actual proof
uses the full verified matrix congruence modulo 17 and the nonzero
projected derivative. The independent validator reconstructs all
seven original carry-prefix edges, the recurrence operator identity,
the frozen two-target implication, both closed modular orbits, and
the matrix lift. Sixteen modular lifting controls and 22 bounded
exploratory periods are separate implementation checks.

The root review finds both odd-prime lifting proofs sound, including
the zero-index exception, all-index divisibility, and the distinction
between a vector period and a full matrix period. These two packages
alone reduce the old fifteen unresolved templates to twelve; they
do not classify mixed or nested excursions or other prefixes.

```bash
python3 scripts/validate_base51326_self_loop.py
```

### Keep finite base exceptions inside the symbolic graph

The [dyadic sieve](dyadic-core-base-sieve.md) starts from the complete
four initial boundary classes on every `b=2 mod4` progression. Early
scans detached finite base domains to look for stable infinite-domain
regions. Those scans were only discovery evidence: closing the remaining
graph would not settle the detached bases. Their source and observations
at moduli 128 and 256 are archived with that precise limitation.

The exact repair is to retain every branch and, only when a domain is
the singleton `{beta}`, replace its two affine coordinates by their
integer values at beta. The domain and carry bits stay unchanged.
Evaluation commutes with every future digit equation and center test,
so different affine formulas with equal values at beta represent the
same numerical state. This prevents spurious infinite coefficient
growth in a finite-base cycle without losing a feasible carry path.
Finite nonsingleton domains retain their exact intervals and progressions.

Nine complete graphs now give the following all-width theorem:

```text
No four-half-step returning core exists when
  b=10 or 14 mod32;
  b=22 or 38 mod64;
  b=30,70,194,218 mod256.
In b=26 mod128, the sole accepting base is 26.
```

Their respective state/edge counts are
`40/40,31/31,56/56,82/91,128/137,48/48,110/110,88/88,60/60`:
643 states and 661 edges in total. All queues close below a 2,000-state
threshold and ten-second per-domain limit. Of the states, 227 have
singleton domains. The base-26 positive branch is fully retained and
passes the original integer control `[6,14,7]`; its larger graph agrees
with the earlier proof that considered only b>=154.

The independent Fraction validator enumerates all 256 assignments at
all 643 states, totaling 164,608 carry choices. It reconstructs exact
target domains and singleton values, compares complete outgoing sets,
checks both center parities and all reachability, and finds acceptance
only at base 26. Closure, exact evaluation, and depth induction provide
the arbitrary-width quantifier; no observed maximum depth is extrapolated.
Three focused tests pass, including omitted singleton-edge corruption
and both incomplete-cap cases.

The progressions are disjoint and occupy 30 of the 64 possible residues
two modulo four within modulus 256. Only 34 remain, plus the isolated
exception base 26. Combining them with the earlier `b!=1 mod3` condition
gives exactly 68 allowed classes modulo 768, hence a core-base counting
bound `C(X)<=17*X/192+O(1)`. This is an upper asymptotic density bound;
no natural-density existence or attainment is claimed. The independent
outer-shell density-zero theorem has a different scope and remains valid.

A subsequent bounded scan of all 126 classes for moduli 8 through 256
uses the full singleton evaluation. Fifty-one graphs close and 75 hit
the 2,000-state threshold. All 30 closed classes at modulus 256 belong
to the nine certified progressions; no additional accepting base is
observed. Capped classes remain unclassified. This scan does not establish
a zero-density law or an infinite family by increasing the modulus.

```bash
python3 scripts/validate_dyadic_core_sieve.py
python3 -m unittest tests.test_dyadic_core_sieve -v
```

### Independent review of the finite exceptional branches

The [dyadic-sieve review](dyadic-core-base-sieve-review.md) finds no
conceptual defect. It independently reconstructs numeric carry columns
at all 227 singleton states, without importing the symbolic engines
or their Fraction validator. All 58,112 carry assignments and 245
edges entering singleton domains agree with the certificate. The
exceptional bases are 10,14,22,26,38,70,102; only 26 accepts. The review
also checks all surviving residue classes and gives the explicit bound
`C(X)<=68*floor(X/768)+69`. This supplements the full symbolic audit;
checking finitely many exceptional bases alone would not prove the
unbounded progressions.

```bash
python3 scripts/review_dyadic_core_sieve.py
```

### Resolve the last twelve templates by two conic reductions

The [remaining-loop proof](carry-pumping-remainder.md) reduces seven
saved state/suffix forms to two normalized equations `C_n*b+D_n=0`.
Algebra IDs 6,10,11 cover six base-1106 templates; IDs 7,8,12,13
cover six base-two templates. Exact cubic operator identities and
the first three normalized terms prove these equivalences for every
index. Matching a finite list without that recurrence would be insufficient.

Both groups obey `X_(n+3)=-3*X_(n+2)+12*X_(n+1)+64*X_n`. Their initial
coefficient pairs are respectively

```text
1106: (1,-1106), (6761,-34722), (-22767,-40306)
2:    (-6335,12670), (14249,185646), (-182703,179678).
```

With `E=4^n`, the independently reconstructed dual quadratic forms give

```text
278*C^2+91*C*D+68*D^2+228864*C*E+645120*D*E
    +630194176*E^2 = 0;      630194176 = 2^20*601
38*C^2-29*C*D+8*D^2+1046400*C*E-537600*D*E
    +8303411200*E^2 = 0;     8303411200 = 2^18*5^2*7*181.
```

The recurrence proves `C_n=1 mod8`, so C is odd and nonzero. Substitution
of `D=-b*C` restricts C to odd divisors of the last coefficient. In the
base-two case, `25|C` would imply `25|D`; every other conic term then
vanishes modulo 125, while the last term has 5-adic valuation exactly
two, a contradiction. The signed divisors that are one modulo eight
therefore give the necessary target sets `{1,601}` and
`{-6335,-7,1,905}`.

Complete state periods modulo 17 exclude 601 in the first group and
1,-7 in the second. A complete period modulo 19 excludes 905. A return
to either original target requires `n=8k`. For the common cubic transfer,

```text
T^8 = I+17B
B = [[1615,924,-91],[-5824,523,1197],[76608,8540,-3068]].
```

The projected derivatives are `8320576=11 mod17` and
`19561024=8 mod17`. The odd-prime lifting lemma consequently proves
`v_17(C_(8k)-1)=1+v_17(k)` in the first group and
`v_17(C_(8k)+6335)=1+v_17(k)` in the second, for every positive k.
Neither original target recurs. Each retained center equation has an
integer base only at zero insertion, at its original base.

This closes the cases for which the earlier absolute norm estimate
gave no cutoff. The scale factors, conic derivation, signed-divisor
filter, failed norm route, and bounded discovery periods are retained
in the proof document. The independent validator checks all seven
forms, both conics, three proof periods, the matrix lift, and 64
exploratory periods. Root review separately derived both conics by
rational matrix inversion and dual norms, multiplied the transfer
matrix, and recomputed the derivative residues and target-index sets.
No discrepancy was found.

```bash
python3 scripts/validate_carry_pumping_remainder.py
```

### Complete the controlled carry-pumping catalogue

The [integrated theorem](complete-carry-pumping-catalogue.md) now covers
every one of the 245,322 frozen width-fifteen insertion templates for
every nonnegative repetition count:

| Outcome | Templates |
| --- | ---: |
| Original base accepts at every repetition count | 369 |
| Only zero insertion accepts, at the original base | 244953 |
| Unresolved | 0 |

The three new proof packages cover exactly the old fifteen unresolved
records, in disjoint groups of 2,1,12. Together with 244,900 prefix
failures and 38 previous norm exclusions, they give the second row.
The first row consists of actual numeric-state loops; one valid
traversal and induction prove every repetition at the original base.
Fixed-carry rigidity excludes a different accepting base on each such
path. The integration audit rechecks all distinct template IDs, the
original classifications, zero-insertion acceptances, component source
bindings, and the complete base-51326 prefix/loop/suffix/parity record.
It is a coverage audit, not a substitute for the component proofs.

The quantifiers remain restricted: repeat one chosen simple cycle at
one position of a frozen accepting path, retaining its original suffix.
Mixed or nested cycles, changed prefixes and suffixes, and unrestricted
carry walks remain open. An arbitrary closed walk need not be a power
of a simple cycle. Further cross-base construction searches should
therefore change this controlled architecture rather than increase its
repetition cutoff.

```bash
python3 scripts/integrate_carry_pumping_catalogue.py
```

A separate conceptual integration review checked the count arithmetic,
exact `2+1+12` partition, and scope. It identified one wording ambiguity:
scalar equivalence holds within each of the two normalized remainder
groups, not between the groups. The theorem document now says so
explicitly, and the integration artifact was regenerated. No mathematical
or coverage discrepancy was found.

### A conditional binary zero-buffer barrier

The [zero-buffer theorem](binary-zero-buffer-barrier.md) addresses the
remaining binary cluster normal form. If an integer of length at least
`2m`, with `m>=16`, has low m-bit block 6 and high m-bit block
`3*2^(m-2)`, its arbitrary middle cannot change the next overflow-pair
word

```text
D A D A D^2 A^q,    q=floor((m-14)/2),    A=01, D=11.
```

At a normalized recurring first-singleton start, the double-cluster
gap is thus at least `max(4,q)`. The existing forced width-eight prefix
does not imply the required deeper buffers.

The proof first constructs the positive finite radial shadow `(x,z)=(6,3)`.
After an explicit prefix, its ordinary pairs follow the all-index family

```text
Z_r=3*(2^r-1), X_r=2^(r-2)*Z_r,
U_r=(X_r,Z_r), V_r=(2*X_r,Z_r),
U_r --A--> V_r --A--> U_(r+1), r>=4.
```

Four explicit run words and their reversed words expand to exact
Laurent-polynomial identities, proving the recurrence for every r.
The failed extension to r=3 is retained as a negative control. The
shadow has the infinite pair word `DADADD A^infinity`; it is a formal
exterior trajectory, not an integer with two infinite tails.

For coupling to finite integers, radial words `x,z<2^(p-1)` have zero
inner known bits. The high-block sum is even, so neither possible carry
from the arbitrary middle changes its overflow. An overflow preserves
p radial bits; a nonoverflow preserves p-1. The proof explicitly retains
both carries rather than assuming that the middle sends zero. Without
the zero guard, even the overflow need not agree; without dropping a
bit after nonoverflow, the high words need not agree.

The first twelve additions require successively `m>=4,5,...,15` and
consume two bits of common precision. Subsequent ordinary pair j has
maximum source/intermediate bit length `13+j`. Its first step is coupled
when `m>=16+2j`, and both steps when `m>=17+2j`. For the final pair,
only the first step needs coupling: its second overflow is compulsory
by the low-digit parity rule. This gives `q=floor((m-14)/2)`, including
the endpoint case m=16. If buffers deepen at all sufficiently late
normalized starts, then the gaps tend to infinity, optional overflows
have density zero, and length divided by addition count tends to 1/2.
The hypothesis that buffers deepen has not been proved.

The attempted doubled-palindrome finite-graph invariant fails at every
saved width 15 through 19: the minimum nonzero difference valuation
stays eight. The document records state counts and explicit witnesses.
Those finite states need not extend to infinite trajectories, so this
failure refutes the proposed finite-graph argument only. The previous
200,000-candidate cap is retained; no search limit was raised.

The empty-middle family also imposes an essential scope limit:

```text
n_m=3*2^(2m-2)+6,
n_m+reverse(n_m)=9*(2^(2m-3)+1).
```

The latter has binary word `1001 0^(2m-7) 1001`, a palindrome after
one addition. Thus the overflow theorem concerns continued arithmetic
and is not a certificate of avoiding palindromes. The independent
validator checks four all-index word identities, 21,844 local cases
with both carries, and 882 actual integers over 26,754 additions;
240 of those integer cases reach a palindrome. Five focused tests pass.
Root review checked the symbolic recurrence, coupling, precision loss,
final-pair parity, and this immediate-palindrome control.

```bash
python3 scripts/validate_binary_zero_buffer.py
python3 -m unittest tests.test_binary_zero_buffer -v
```

### Independent review of the binary precision boundary

The [separate binary review](binary-zero-buffer-barrier-review.md) finds
no defect in the stated conditional theorem. It derives the four word
polynomials from disjoint affine intervals of set bits, independently
of the original run-concatenation implementation, and proves the literal
reversals by reflecting those intervals. This gives sharper sufficient
nonoverflow maxima `225/256` and `405/512`, with the same strict overflow
minima `45/32` and `93/64`.

The review checks why an arbitrary interior carry cannot cross an even
overflow threshold, why nonoverflow consumes one radial bit, and why
the final pair can use parity without full second-step coupling. This
last distinction is essential at even m: for m=16 the first ordinary
pair is forced although its second-step full coupling guard would need
m>=17. No agreement with the entire shadow after that final step is
claimed when the guard is unavailable.

Focused independent controls cover 68 incoming-carry cases and 66
integers over 1,188 additions, including middle lengths 17 and 64.
The five saved failed-invariant witnesses are checked arithmetically;
their graph membership and the full owner sweeps are not recomputed by
this review. The immediate-palindrome family, subsequence versus full
sequence distinction, and conditional growth limit are all retained.
No owner proof, source, certificate, or historical search cap is changed.

```bash
python3 scripts/review_binary_zero_buffer.py
```

### Full verification and the next research boundary

The complete suite passes **374 tests in 27.451 seconds**. Its
[saved log](../results/lifting_checkpoint_tests.log) and
[source-bound summary](../results/lifting_checkpoint_test_summary.json)
record eight additional tests and unchanged bytes for all 352 Python
files throughout the run. The independent mathematical validators and
conceptual reviews provide evidence separate from the unit-test count.

The lifting repository audit checks 671 current source/artifact bindings
and preserves all **500 frozen bindings** from the arithmetic checkpoint,
excluding only the intentionally revised README and chronological
experiment log. It also checks Python and JSON syntax, local links,
English-script and hidden-character screening, whitespace, and the
twelve earlier reconstructed buffer-formula hashes. The archived early
dyadic probe source is retained with its finite-domain limitation.
File integrity and finite controls are not substituted for the all-index
proofs.

The new progress manifest is `results/lifting_checkpoint_verification.json`.
It binds the current tested implementation, proofs, reviews, artifacts,
test log, repository audit, and previous checkpoint. Every final manifest
binding is independently rehashed after assembly; the final manifest,
audit, and logs are parsed and text-screened again. The continuing
exploration goal remains active.

```bash
python3 -m unittest discover -s tests -v
python3 scripts/audit_lifting_checkpoint.py
```

The completed controlled catalogue changes the next experiment: use
mixed or nested cycles, change the prefix/suffix backbone, or change
the return architecture. Repeating one of the classified simple cycles
more often cannot produce a new accepting base. The full dyadic scan
leaves capped progressions unclassified; accepting structures there
require new evidence rather than extrapolation from incomplete queues.

For binary trajectories, a possible next theorem would force deeper
zero buffers at recurring normalized starts, or control starts that
remain away from the positive shadow. The existing width-eight prefix,
failed doubled-palindrome invariant, and immediate-palindrome examples
show precisely why the current conditional barrier does not settle the
remaining `(DA)^2 D^2 A^k` language or its arbitrary-gap version.

The base-1634 plateau ancestry and survival questions, depth-eight
attainability, core return radius six, and base-six one-run period 24
remain unchanged. No new decimal Lychrel proof or unrestricted
carry-language classification is claimed in this checkpoint.

## Streaming terminal centers, a large explicit family, and graph barriers

The opening integrity check independently rehashed all 544 bindings in
`results/lifting_checkpoint_verification.json`; all matched. Its SHA-256
was `660d503fe3a5069ffac3edf5167ed037f8f2a6ecfdc8e7f37e2325323aabb2a9`.
The old implementation,
proofs, and artifacts stay frozen; only this chronological log and README
are updated. Repository documents, derivations, comments, and experiment
records remain in English; chat communication remains in Chinese.

### A complete all-base core classification through width 17

A first extension attempt intersected the surviving dyadic classes with
`b!=1 mod3`, giving 68 progressions modulo 768. This exact density sieve
increased the symbolic frontier because a single dyadic affine path
usually split into two mod-3 progressions. At depth seven the run hit
1,000,004 next states after 251,190 of 527,291 sources, in 155.672 seconds.
The completed earlier source counts were 272, 1,090, 2,445, 4,252,
10,363, 35,066, and 133,614. Its saved report is explicitly incomplete;
no minimum-width or width-17 exclusion follows from that partial layer.
The failed producer and report are retained unchanged.

The successful reduction is exact terminal-center streaming. At source
depth d, test the odd center of width `2d+1`, the outgoing edge's even
center of width `2d+2`, and the target's odd center of width `2d+3`.
When no successor can meet the requested width, discard the target
only after these tests. Equal state/domain pairs still merge before
the terminal layer. Future transitions depend only on those data, so
merging preserves existence. The last targets need no retained frontier.
The proof, reconstruction indices, and failed sieve argument are in
[the terminal-center note](terminal-core-centers.md).

With the existing one-million-next-state threshold and 180-second
production budget, the search completes in 126.695 seconds. It stores
351,821 source states across depths zero through seven, with maximum
frontier 263,356, and checks 1,402,622 legal edges. There are 1,050,805
terminal odd-center queries and 296 saved positive paths. This is the
complete base/minimum-core-width list through width 17:

```text
2:2, 26:3, 50:7, 98:14, 146:5, 482:8, 1010:15,
1106:12, 1286:7, 2906:15, 27026:13, 34706:11,
51326:15, 52866:16, 4073906:17.
```

The base remains symbolic over its exact interval/progression domain;
there is no numerical base cutoff. Minimum widths concern only the
specified four-half-step returning core. The new witness words at
bases 52866 and 4073906 are saved in full in the note and artifact.

The independent validator uses the original exhaustive 256-carry
transition generator, importing neither the new producer nor its
eliminated successor implementation. It reconstructs every frontier
and terminal query, all 296 integer four-half-step returns, and 1,942
positive path edges. Sixteen disjoint source partitions reproduce the
serial union of targets and sums of counters/digests. The replay takes
199.891 seconds; no discovery-time cap was applied to the validator.
A previous serial attempt was deliberately interrupted with exit 130
after completed depths zero through four. Its source, partial log, and
attempt record are preserved; it supplies no full validation conclusion.
Three focused tests compare both terminal parities with the old method
at widths one through six and enforce state/time cap reporting.

### An ordinary Lychrel family in base 4073906

The width-17 core at base 4073906 admits a compatible outer shell.
Modulo `m=8147819`, exact exponentiation certifies

```text
ord_m(-2)=3896772,
(-2)^3104802=3,
-1 is absent from the subgroup generated by -2.
```

The order is checked at every prime divisor `2,3,11,53,557`; its unique
order-two element is 7085059, not m-1. The outer theorem therefore gives
shortest prefix width `791970`. The detailed proof includes the full
finite backward digit recurrence, scalar recurrence, modular residues,
and all four outer equations. Minimality refers to this architecture,
not a globally shortest Lychrel seed.

The resulting [ordinary Lychrel family](base4073906-shell-family.md)
has four literal phases, valid for every shell parameter k>=1. In each
full four-addition cycle k increases by one. Concatenation gives exact
quadratic identities in `X=b^k`; a second formal symbol `C=b^(a-1)`
keeps the outer coefficients compact. Four outer equations and four
small core equations cancel all coefficients. The first/last digit
pairs are `(1,b-3)` and `(b-1,b-2)`, unequal and nonzero in every phase.
This proves ordinary reverse-and-add nonpalindromicity for every step.

The first seed has **1,583,958 base-4073906 digits**. Its complete
sequence is in `results/base4073906_seed_digits.txt.gz`, with decimal
values of the base digits, most significant first, one per line. The
compressed file is 5,672,631 bytes. Finite arrays and linear-time carry
columns avoid expanding a huge decimal integer. The seed is specified
exactly, not merely by endpoint samples or a fingerprint.

The independent validator reads every saved digit, reconstructs the
791,968 scalar states separately, derives and checks the outer words
by columns, checks modular order/nonmembership, and reconstructs the
small core. It independently concatenates the formal phase words and
their reversals, then proves all four coefficient identities. Eight full
ordinary transitions at k=1 and k=3 are additional finite controls;
the producer used k=1 and k=2. The all-k theorem rests on the identities
and induction, not on these samples. The new family is proved in a base
new to this repository; no literature novelty or decimal result is claimed.

The other new core base, 52866, fails the current outer architecture:
modulo 105739, `(-2)^25780=1`, but `3^25780=54160!=1`. If 3 were any
power of -2, its 25780-th power would be one. This is an all-exponent
obstruction and separates core acceptance from full Lychrel construction.

```bash
python3 scripts/search_terminal_core_layers.py --maximum-width 17
python3 scripts/validate_terminal_core_layers.py
python3 scripts/certify_base4073906_shell.py
python3 scripts/validate_base4073906_shell.py
```

### Mixed simple-cycle words at frozen anchors

The [mixed-word experiment](mixed-carry-words.md) changes the previous
single-cycle language: ordered words of two through seven rooted simple
cycles may return to earlier choices and repeat adjacent symbols, but
must use at least two distinct cycles. The fixed 1,116 anchors retain
their original prefixes, suffixes, and center parities from the 180-path
width-15 catalogue. Every prefix is recomputed on the full symbolic
base domain before applying its postponed center condition; it is never
restricted prematurely to the original singleton accepted base.

All these mixed words reject in every integer base. The count
`40,964,258,975,581,556,308,482` is a count of formal templates, not
integers. Exact empty-prefix pruning leaves 5,178 feasible frontier
records and 4,592 mixed suffix checks. The independent replay checks
all 44,927 distinct edge queries, including 16,753 empty domains,
and 1,116 zero-insertion controls. Five corruption tests pass.

The completed depth-seven frontier has 2,187 words, exceeding the
2,000-word threshold for starting another layer. Depth eight was not
attempted; the separate 50,000-edge-query threshold was not reached.
No arbitrary-length conclusion follows. A concrete two-cycle affine
commutator and an unbounded legal-prefix progression with a strictly
negative center equation are preserved in the note. Root review checks
the coverage induction, rooted-cycle inventory, full-base prefix
initialization, retention of pure words for later mixing, and the
edge-dependent even center. No scope or coverage defect was found.

### A 2-adic hierarchy that cannot close under the existing state keys

The [new hierarchy](dyadic-hierarchy.md) follows carry self-loop
`00001100` after its actual boundary prefix. After n repetitions its
exact legal base domain is

```text
b >= L_n,  b = beta modulo 2^(2n+4),
8*beta^2+29*beta+38 = 0 in the 2-adic integers.
```

Odd affine numerators give a unique congruence lift at every step.
A 2-adic eigenrow of the centered carry matrix identifies the limiting
root. A preserved positive quadratic form bounds every required digit
slope strictly between zero and one, proving a nonempty unbounded legal
tail for each finite prefix. The exact real thresholds give L_n.
The auxiliary square identity `P_n=q_n^2`, with
`q_(n+2)=q_(n+1)-4q_n`, follows from operator identities and initial data.

Every finite prefix has arbitrarily large legal bases, but no fixed
positive base lies in every domain: its positive polynomial value
cannot be divisible by all powers of two. Reduced affine denominators
increase strictly, so each root cylinder has infinitely many distinct
reachable state/domain keys. Raising any finite threshold cannot close
these literal graphs. This proves a representation barrier, not a
core exclusion or an improved global density bound. A different finite
abstraction or exact accelerated transition remains possible.

Independent controls check 65 exact domains, 64 carry edges, root
lifting through modulus `2^132`, 256 numeric bases, and the polynomial
and operator identities. These controls audit the all-index proof;
finite samples do not establish its unbounded quantifiers.

### Binary local returns at every width

For every exterior width w>=7, the current independent-interior-carry
relation has a closed walk from `(6,3*2^(w-2))` with overflow-pair word

```text
D A D A D^2 A^c,    every c >= 2w-8,    A=01, D=11.
```

The [all-width proof](binary-buffer-return.md) projects the positive
radial shadow, follows it to a landing state, inserts any number of
ordinary-pair self-loops, and uses two exact reset pairs. Its closed
walks survive projection and recurrent-component pruning at every
width. Thus increasing width cannot make this particular arbitrary-gap
local graph empty. An actual middle supplying the chosen carries has
not been constructed.

The reset time grows with width. In the coherent zero-buffer limit it
escapes every fixed time window, leaving the nonrecurrent positive
shadow. The existence of local returns at all widths therefore does
not prove a coherent recurrent infinite orbit, a fixed-gap return, or
a Lychrel number. Fixed-gap and fixed-period exclusions have different
quantifiers and remain compatible with this result.

A separate width-19 local cycle with gap seven retains exact zero-buffer
depth eight, refuting strict deepening within that finite graph only.
It does not settle buffer growth along actual integer trajectories.
The validator checks 90 walks over 11,820 raw steps and 12,288 projection
cases; four tests pass. A [separate review](binary-buffer-return-review.md)
rederives the projection carries, landing/reset identities, SCC survival,
and escaping recurrence distinction, with 80 shadow projections,
100 one-bit projections, ten returns over 1,966 steps, and all 26 steps
of the depth-eight witness. It verifies 22 source/artifact bindings.

### Independent reviews and verification boundary

The [large-family review](base4073906-shell-review.md) independently
reconstructs the full seed and all outer columns, expands the eight
word/reversal polynomials by suffix contributions, and checks the four
identities and parameter domain. It confirms exact subgroup order,
architecture-specific minimality, and every-phase nonpalindromicity.
Two review wording ambiguities were corrected before freezing: a residue
is different from one, rather than nonunit; the concatenation multiplier
is a base power of the summed later widths. No owner theorem changed.
The review checks eleven bindings and finds no conceptual defect.

The [2-adic review](dyadic-hierarchy-review.md) derives the loop backwards
from the digit columns and checks boundary reachability, unique lifting,
the eigenrow, real bounds, and the infinite-graph quantifiers. Elimination
uses injectivity of multiplication by 120 in the field of 2-adic numbers;
it never divides by 120 in a finite residue ring. Independent controls
rebuild 65 domains and 512 digit bounds, enumerate roots through exponent
10, compare the two root descriptions through exponent 160, and check
22 numeric prefixes over 377 edges. It verifies thirteen owner bindings
and saves twelve review bindings. No conceptual defect was found.

The [terminal-center review](terminal-core-centers-review.md) separately
checks the finite-depth coverage, state/domain merge argument, parity
indices, and all-base scope. Its focused controls support the completed
exhaustive validator; they do not replace or claim to repeat the global
256-carry search. Core existence remains separate from a compatible
outer shell and an ordinary Lychrel construction.

It independently replays all 296 positive integer returns and 1,942
symbolic path edges, enumerates 4,352 carry assignments on seventeen
selected universal domains, and checks 254 nonempty edge domains. Three
partition controls cover stored targets and both terminal parities.
All twenty review bindings match. The review explicitly records that
the complete traversals share affine/domain and odd-center primitives;
the earlier independent Fraction arithmetic checks remain dependencies.
No conceptual defect was found.

### Full suite, preservation, and next questions

The complete suite passes **386 tests in 34.260 seconds**. The saved
log `results/excursion_checkpoint_tests.log` and source-bound summary
`results/excursion_checkpoint_test_summary.json` record unchanged bytes
for all **373 Python files** throughout the run. The twelve additional
tests supplement the independent mathematical validators and conceptual
reviews; a unit-test count is not used as proof of an infinite claim.

The excursion audit preserves all **542 frozen bindings** from the
lifting checkpoint, excluding only README and this chronological log.
It checks current source/artifact bindings, Python and JSON syntax,
local links, English-script/control/whitespace screening, twelve
reconstructed buffer-formula hashes, and the format of every one of
the 1,583,958 compressed seed digit lines. The archived interrupted
validator source and log, failed sieved search, and complete seed remain
bound evidence. Prior audit writers are never rerun to replace their
frozen reports.

The new progress manifest is `results/excursion_checkpoint_verification.json`.
It binds the tested implementation, proofs, reviews, results, archived
files, test log, audit, and previous checkpoint. Every final binding is
independently rehashed after assembly. Final JSON and logs are parsed
and text-screened again. The continuing exploration goal remains active.

```bash
python3 -m unittest discover -s tests -v
python3 scripts/audit_excursion_checkpoint.py
```

The next useful core experiment is exact acceleration of the 2-adic
chains together with their exits, a sound finite abstraction, or a
changed prefix/suffix backbone. The infinite-key theorem rules out
literal graph closure by a larger finite cap along the root cylinders.
Mixed words beyond seven traversals and nested excursions remain open;
the complete core-width classification stops at seventeen.

The binary arbitrary-gap local model now has an all-width nonemptiness
proof. A stronger argument must constrain actual interior carries or
establish a uniform return property. Fixed-gap survival, local returns
with gaps escaping to infinity, and actual recurrent trajectories remain
distinct claims. The base-1634 survival and ancestry questions, depth-eight
attainability, core return radius six, and base-six one-run period 24 are
unchanged. No decimal Lychrel proof or unrestricted carry-language
classification is claimed.

## Exact chain acceleration, all exits, and actual binary return compatibility

The preceding goal turn made concrete progress: it constructed a proved
ordinary Lychrel family in base 4073906 and completed the specified
all-base core classification through width seventeen. At this turn's
start, the final excursion manifest was independently rehashed again:
all 598 bindings matched, with manifest SHA-256
`fd6815e93b816aae953b7b64146b87037a1e75a1764d06ab65caa18433a322d6`.
This continuation preserves all its frozen evidence except README and
this chronological overview, and pursues the structural questions left
by the two infinite-graph barriers.

### Exact stopping times instead of expanding the repeated chain

The former hierarchy kept an exact real lower threshold at each level.
A reconnaissance calculation through 1,501 levels, n=0 through 1500,
found that its least legal base always equaled the least positive root
residue already imposed by integrality. This observation suggested a
stronger theorem but did not establish it.

The [acceleration proof](dyadic-chain-acceleration.md) retains the full
quadratic invariant, including constants in b. For the centered state
`z=(p,t)-(b-1)*(2/15,8/15)`, it is

```text
Q(z_n)=4*z1^2-2*z1*z2+4*z2^2=(8*b^2+29*b+38)/120.
```

Exact dual-norm comparisons imply `-1<p_n<b-1`, `0<=t_n<b`, and
`0<=p_n+p_(n+1)<b-1` for every formal index and every real b>=2.
The six squared margins and their positive expansions after b=s+2
are written out. Once a transition is integral, the low digit cannot
lie strictly between -1 and zero, and parity forces its remaining
digits integral. Every digit inequality follows automatically.

Therefore the exact legal domain after n repetitions is simply
`b>=2, b=beta mod2^(2n+4)`, where beta is the unique 2-adic root of
`f(b)=8b^2+29b+38`. For b=2 mod16 the precise maximum is

```text
N(b)=floor((v_2(f(b))-4)/2).
```

Other bases cannot enter this fixed boundary prefix. The inequality
`f(b)<=32*b^2` gives `4^n<=2*b^2` for every legal prefix and hence
`N(b)<=bit_length(b)`. The final attempted self-loop fails a specific
low-digit numerator divisibility test modulo four. Its finite stopping
is compatible with non-loop exits, which must not be discarded.

Centering also gives an exact matrix-power jump with matrix
`[[-3,-2],[2,-4]]`. The coefficient formulas and modular inverse compute
both the state and unique base residue without enumerating all earlier
states or successively lifting roots. Binary exponentiation uses a
logarithmic number of integer matrix products; this is not a claim of
logarithmic bit complexity, since the coefficients have O(n) bits.

The conditional loop-length distribution among b=2 mod16 follows
exactly from the residue domains: the density with N>=n is 4^(-n),
the density with N=n is 3/4^(n+1), and the limiting mean is 1/3.
The proof controls the finite-count error by O(log B/B) before summing
the infinite geometric tail. These densities concern a chosen carry
prefix, not accepting cores or Lychrel numbers.

### Every first exit, including the exceptional small bases

The [all-exit proof](dyadic-exits.md) eliminates 240 of the 256 next
carry words using the original digit inequalities. Every possible word
is `0 g 0 f 1 e 0 h`. Its eight digit expressions and next state are
explicit affine functions of the hierarchy coordinates p,t and the
four bits. If d_n=4^(n+2), its exact integrality class is

```text
b = r_(n+1)+d_n*(e-1+2*g) mod4*d_n.
```

All sixteen symbolic choices have an unbounded legal tail, whose exact
minimum is retained. The four e,g pairs give the four lifts of the
parent base class. At a fixed integer base, parity fixes e and g,
leaving at most four choices; the small-base digit exceptions are real.

Combining these exits with the new full norm yields a stronger fixed-base
implementation. Set `e=1-p%2`, `F=b-1-t+ceil(p/2)`, `g=F%2`, and
`L0=floor(F/2)-p`. Then the complete next-edge set consists of

```text
carries = 0 g 0 f 1 e 0 h,
next_state = (L0-h,F+f),
f,h in {0,1}, h<=L0, f<=b-1-F.
```

Three additional exact squared margins prove every other digit bound.
Every accessible base greater than two has exactly two or four edges;
base two has two at n=0 and one at n=1. The endpoint of the repeated
loop is therefore not a dead end of the complete carry graph. The new
`exit_edges` operation combines this full successor set with the jump.
It gives an accelerated chain and its first exits, not a finite closure
of all paths reachable afterward.

The independent exit validator checks 65 hierarchy levels, all 16,640
carry assignments, and 1,040 exact outgoing domains. A separate bounded
suffix experiment keeps the base symbolic at n=0 through 8 and suffix
length at most five. Its complete replay covers 49,188 frontier states
and 3,142,656 carry assignments, finding ten saved integer witnesses
only in bases 2 and 27026. The known base-27026 suffix starts at n=0;
levels two through eight have no acceptance within this suffix bound.
No all-n or arbitrary-suffix exclusion follows from that finite result.
The observed growth from one to four to sixteen slope pairs after
successive exits refutes a single-common-slope abstraction beyond the
first edge.

### All-index center termination on the hierarchy itself

The full norm settles two previously open direct center equations.
An odd center requires `p=4t-2(b-1)` and an even center requires
`7p+2t=2(b-1)`. Both lines pass through the affine fixed point. Their
restrictions of Q are respectively `60*z2^2` and `60*z1^2`, so either
integer center would require

```text
8*b^2+29*b+38=32*k^2,
(16*b+29)^2-(32*k)^2=-375.
```

The four positive factor pairs of 375 leave only integer base b=2.
The odd equation still has no integer t. The even equation forces
p=0,t=1, which occurs only at n=0 of the two legal binary chain states.
Its fixed-width core is `[0,0,0,1]`. Thus **no hierarchy level is an odd
center, and this one binary case is the only outgoing even center**,
for all n. The core's leading zeroes are permitted by the fixed-width
core architecture; no new ordinary integer seed is inferred from it.

The independent acceleration validator checks the norm and all nine
squared margins, 129 exact column domains, separately lifted roots,
4,096 numeric bases, fourteen large-index jumps, and 8,190 direct loop
attempts. At 142 states it independently enumerates all 36,352 next
carry assignments and recovers exactly 563 legal edges. It also
reconstructs the complete four-factor-pair center argument and checks
the binary core by integer arithmetic. Five focused tests cover invalid
parameters, exact stopping boundaries, a 257-step jump, residue lifts,
and the small-base exit exceptions.

```bash
python3 scripts/probe_dyadic_exits.py
python3 scripts/validate_dyadic_exits.py
python3 scripts/certify_dyadic_chain_acceleration.py
python3 scripts/validate_dyadic_chain_acceleration.py
```

### All repetitions on the newly discovered core backbones

The three saved new-base paths in bases 52866 and 4073906 induce a
23-vertex, 24-edge graph with just two self-loops. Removing them leaves
a directed acyclic graph. They supply three single-loop insertion
positions, all on the width-sixteen base-52866 path. The two early
positions describe the same repeated word on opposite sides of its
original self-loop. The two width-seventeen backbones are acyclic in
this induced graph. These statements do not concern cycles supplied
by unrelated backbones or the full legal carry graph.

The [new-backbone proof](new_core_excursions.md) excludes all positive
repetition counts at all three positions over every integer base.
For the early loop, a preserved conic reduces possible integer-center
coefficients to `{-715,-11,5,13}`. The reduction retains a 5-adic bound
and a complete 2,143-state normalized orbit modulo 8573. A complete
modulo-17 orbit leaves only -11; an exact matrix identity gives
`v_3(C_n+11)=v_3(n)` for n>0, excluding its recurrence.

For the terminal loop, a Wronskian and a quadratic norm reduce the
possible coefficients to `{-275,-11,5}`. Modulo three and seventeen
leave only -11 at indices 8k. The identity `T^8=I+17B`, with unit
projected derivative, gives `v_17(C_(8k)+11)=1+v_17(k)` for k>0.
Only zero insertion accepts, in the original base 52866.

Simultaneous early and terminal insertions admit the exact two-parameter
transfer identity `R(n,m)=ell*M^(n+m+5)*u+ell*M^m*g`. Its coefficients
have a cubic recurrence in n and a quadratic recurrence in m. Modulo
three, their rows force n=1 mod3 to be impossible for **every m**.
The remaining n=0 and n=2 rows require respectively b=0 and b=2 mod3.
Those are necessary conditions, not accepting families. Only the
origin accepts in the finite 9-by-9 control rectangle; no full joint
all-index exclusion is claimed.

The independent checker reconstructs three original integer cores,
24 prefix edges, 2,163 complete modular-orbit states, two lifting
identities, 258 finite recurrence terms, and 81 joint controls. A separate
agent conceptually reviews the conic, Wronskian/norm, valuation arguments,
and joint recurrence. It identifies one prose scaling omission: the
centered row multiplier is `262144*E`, not `262144`. The owner corrects
that wording, retains the already-correct E-squared conic formula, and
regenerates the bindings. No mathematical conclusion changes.

```bash
python3 scripts/new_core_excursions.py
python3 scripts/new_core_excursions_validate.py
```

### Exact binary middles and an actual decreasing-buffer return

The [middle compatibility theorem](binary-return-compatibility.md)
restores the missing internal carries to a prescribed exterior walk.
Write an actual integer as `Y*B*C+M*B+X`, with B=2^w, C=2^m, and a
fixed-width middle M. The low block supplies carry alpha; the middle
sum `M+R_m(M)+alpha` determines the high incoming carry h. After an
overflow delta, its updated width is m+delta and its value includes
the low bit discarded from the high sum. Keeping that width, even
when the inserted bit is zero, is essential for the next reversal.

This deterministic recurrence is a necessary and sufficient test for
one chosen finite middle to realize every carry in a specified finite
walk. It is not a decision procedure over all possible middle lengths.
For an empty middle it forces h=alpha. Palindromicity is checked
separately by endpoint reversal and the middle's fixed-width symmetry.

An attempted intrinsic reset obstruction fails. Middle `1111` realizes
the reset and recovery at every exterior width w>=3, without a palindrome
in the four additions. Middle `11` realizes the same carries but hits
a palindrome, so compatibility alone is insufficient. Two longer
short-history witnesses are preserved too.

At width seven, seed **201487878**, with fourteen-bit middle value 1260,
realizes all 24 additions of the constructed `DADADD A^6` return without
a palindrome. It ends at 13194577772550 with middle width thirty.
An independent exhaustive check of 17,644 candidate middles establishes
that length fourteen and value 1260 are first for this particular
prescribed walk and enumeration. Reapplying that same carry walk to the
actual output fails at raw index 21: the expected high carry is one,
but the evolving middle supplies zero.

Continuing the actual arithmetic, the trajectory completes eighteen
initial normalized segments. One preserves buffer depth fifteen;
another, from pair 84 to pair 106, decreases it from **17 to 15**.
These are actual integer returns, not merely local-graph cycles. They
refute unconditional strict deepening and unconditional nondecrease
at each normalized return. They do not refute an eventual theorem
restricted to a hypothetical infinite normalized tail.

The trajectory departs from the normalized language at pair 511.
The saved 4,096-addition control reaches 2,374 bits without a palindrome;
this is a bounded observation, not a Lychrel proof. Larger historical
negative middle searches are explicitly nonessential exploration and
are not promoted to all-length impossibility. Independent validation
covers 21,142 one-step cases, the minimum-middle search, both uniform
reset controls, the entire saved trajectory, and the depth witnesses.
Four focused tests pass.

```bash
python3 scripts/certify_binary_return_compatibility.py
python3 scripts/validate_binary_return_compatibility.py
```

### Independent binary review and a shallow-depth qualification

The [separate compatibility review](binary-return-compatibility-review.md)
finds no defect in the main realization or actual-return results. It
rederives the column decomposition, empty-middle case, inserted high bit,
and uniform reset; repeats all 17,644 candidate middles and 4,096 actual
additions; and checks the mandatory second overflow in every pair of
all eighteen initial normalized segments. Both complete depth-control
words are `110111011111 (01)^16`. Literal extraction of the endpoint
blocks confirms depths fifteen, seventeen, and fifteen independently
of the owner's depth helper. Sixteen bindings match.

The review records one domain qualification: the description of depth
as the largest width whose low block is literally 6 requires depth at
least three. The generic helper returns two for integers 14 and 62;
at width two the low reference is truncated and cannot literally be 6.
Every claimed normalized-return witness has depth at least seven, so
none of those results changes. The qualification is preserved in the
new review while the source-bound owner files remain unchanged.

The root also reviews the all-exit elimination, its exact residue lifts,
and the bounded suffix scope. The new full-norm argument independently
checks its simplified fixed-base successors using all 256 original
carry assignments, retaining the binary boundary cases. The acceleration
and direct-center proofs rely on exact quadratic identities and finite
factorization, not the sampled chain lengths or suffix frontier pattern.

### Final conceptual review, verification, and next research boundary

A separate agent then performs a read-only conceptual review of the
acceleration proof. It checks all nine squared margins, their signs and
boundary cases, the exact valuation stopping rule, the complete center
factorization, and the conditional density and mean argument. No
mathematical defect or additional qualification is found. This review
is separate from the independent arithmetic validator; no repository
file is changed by the reviewer.

The full command `python3 -m unittest discover -s tests -v` passes
all **395 tests** in 37.178 seconds of unittest-reported time
(39.089 seconds wall time). SHA-256 maps before and after the run
confirm that all **387 Python files** remain unchanged. The complete
test log and tested-source map are saved as
`results/acceleration_checkpoint_tests.log` and
`results/acceleration_checkpoint_test_summary.json`.

The final repository audit checks **889 current source bindings**,
preserves all **596 frozen bindings** of the excursion checkpoint,
reconstructs twelve historical formula hashes, and rechecks all
1,583,958 digit lines of the earlier compressed seed. English-script,
control-character, whitespace, local-link, Python/JSON syntax, and
`git diff --check` checks pass. README and this chronological log are
the only intentionally revised prior checkpoint documents. The audit
is saved as `results/acceleration_repository_audit.json`; file integrity
checks do not replace the separate proofs, validators, or tests.

The new manifest, `results/acceleration_checkpoint_verification.json`,
retains the old proof and artifact maps and binds the new results,
current implementations, tests, audit, and overview documents. It
contains **64 proof documents**, **169 artifacts**, and **630 file-hash
bindings**, each independently rehashed after assembly. Its final
decoded JSON strings and associated logs are separately screened too.

The next mathematical boundary is now precise. The repeated dyadic
branch and every first exit are accelerated and its direct centers
are classified, but arbitrary suffixes after an exit remain open.
The joint two-anchor recurrence still has the n=0 and n=2 modulo-three
strips to resolve. In binary, exact finite-middle compatibility and
actual decreasing-depth returns require any proposed infinite
construction to control the evolving middle across successive returns;
unconditional per-return depth monotonicity cannot provide that proof.
This is a research progress checkpoint. The continuing exploration
goal remains active, and no new decimal or infinite binary realization
claim is made.

## All-index suffix obstructions and finite bounds for a binary return

The preceding goal turn made concrete research progress. This continuation
starts by independently rehashing all **630 bindings** in
`results/acceleration_checkpoint_verification.json`, whose SHA-256 is
`80373b88b72665c0690405311a43358315ff5c9b15188bfc0ca788b7dd58d229`.
All bindings match. Earlier proof, implementation, test, and artifact
files remain frozen; only README and this chronological log are revised.

### A fixed-suffix arithmetic reduction and the complete two-edge result

The [short-suffix proof](dyadic-short-suffixes.md) now classifies every
suffix of at most two carry edges at every legal hierarchy index and
every integer base. The only acceptances have n=0 and b=2: the even
core `0001` after `00001100`, and the odd core `0010001` after
`00011100,00111101`. These are fixed-width components, not new ordinary
Lychrel seeds. Every positive hierarchy index rejects all these short
suffixes, including departures from the repeated branch.

The first reusable step is a general parity lemma. Pulling any fixed
odd center through k edges gives `(a*p+c*t+d*b+e)/4^k`, with a odd;
an even center has the last-edge row `(-7,-2)/4` and the same induction.
Thus the canonical hierarchy numerator

```text
C_n=a*P_n+2*c*R_n+16*d*4^n
```

is odd for every n and every fixed finite suffix. There is no eventual
2-adic stabilization assumption. Both C and D satisfy the exact cubic
recurrence `[-3,12,64]`. A separate agent independently derives this
parity argument and the general six-term conic formula, and compares
that formula with all 502 short-suffix groups before packaging.

The preserved dual quadratic form supplies a conic in C,D,E=4^n.
If its primitive E-squared coefficient Z is nonzero, any integer center
requires C to divide Z. This reduces a fixed suffix to finitely many
signed odd targets. The explicit formula, its centered coefficient
matrix, and the Z=0 qualification are retained in the proof. The lemma
does not claim a decision procedure for all possible suffix lengths.

Carry symmetry gives exactly 1,094 word/parity cases through two edges.
The second edge is deliberately overenumerated over all 256 carry
choices, so a rare large-index legal edge cannot be missed. Equal
initial numerator triples give 502 recurrence groups while retaining
every original word for its later digit check. In 448 groups, exact
norm inequalities force b<=15; the exact hierarchy congruence leaves
only b=2, with n=0 or1. The other 54 groups all have Z nonzero.

The exploratory modular sieve inspected odd primes below 500 with a
200,000-transition cap. Thirty-four groups still had targets. The
remaining values were not treated as evidence of actual centers.
Backward recurrence reveals many of them as values at negative
indices. Complete small modular orbits and the identity

```text
T^3=I+3*B,
v_3(ell*((I+3*B)^k-I)*v)=1+v_3(k), k>0
```

finish all 42 surviving target cases. Thirty-seven anchors are at
-1,-2,or-3; the other five are at zero,one,or two. Negative indices
are auxiliary recurrence values, not negative-length carry paths.
The binomial valuation argument proves that those values cannot recur
at any relevant nonnegative index. The exact candidate replays leave
four word cases: two accept in base two, one binary word fails a digit
bound, and the remaining base-18 word also fails a digit bound.

The independent validator imports none of the producer, norm, symbolic
coordinate, hierarchy, or acceleration helpers. It rebuilds all 1,094
cases from the original columns, all 502 primitive conics and norm
polynomials, 836 states of the rejection orbits, all 42 lifting
certificates, and the four final numeric paths. It checks both literal
cores by the full four-half-step integer arithmetic. The finite modular
states prove all-index exclusions because each full recurrence state
returns to its start; a cap alone would not suffice.

```bash
python3 scripts/certify_dyadic_short_suffixes.py
python3 scripts/validate_dyadic_short_suffixes.py
```

### Three infinite slices of the joint insertion problem

The [joint-insertion proof](joint-core-insertions.md) excludes all
integer centers on m=1 for every n, m=2 for every n, and n=2 for every
m. Together with the existing axis and modulo-three exclusions, any
new accepting pair must have n,m>=3, n=0 or2 modulo three, and b=n
modulo three. These conditions are necessary, not accepting families.

The derivation represents the shared matrix power as
`H^n=a_n*H+b_n*I`, where `b_n` here is a recurrence coordinate, not the
numeral base. With S=4^n,

```text
b_n^2-7*a_n*b_n+16*a_n^2=S^2,
W_n=2^20*S*(-101120*S-180835*a_n+45845*b_n),
Q_n=2^21*S*(32512*S+106985*a_n-27775*b_n).
```

These determinant and norm identities hold for all n. Two strict
dual-norm margins prove W_n<0 and Q_n>0, so no degenerate invariant
case is being omitted. For each specified n, integer centers must have
C[n,m] dividing the odd part of the normalized determinant. Prime
divisors whose normalized norm is a quadratic nonresidue are excluded.
The target set changes with n, so this is not a uniform finite set
covering the whole parameter plane.

At n=2, norm nonresidues remove seven and 211, the constant modulo-three
residue removes three, and C=5 modulo eight leaves only the target five.
A complete eight-state orbit modulo 17 excludes it. At m=1, a conic
and 5-adic cancellation argument leave only `{5,-18648835}`; a complete
nine-state orbit modulo 19 excludes both. At m=2, its own conic leaves
eight targets, excluded by complete orbits modulo 17,19,and23. All five
proof orbits together have 45 states. The independent validator also
reconstructs both suffix functionals, conics, exact factorizations,
primality checks, nonresidues, and strict margins. Controls through index
64 check transcription; no enlarged joint rectangle supplies a theorem.

The root conceptually reviews the varying determinant, odd-divisor and
nonresidue reductions, both 5-adic arguments, and the remaining-region
statement. Reusing the old fixed determinant for both insertion counts
is explicitly rejected and documented.

```bash
python3 scripts/joint_core_insertions.py
python3 scripts/joint_core_insertions_validate.py
```

### Any finite middle leaves one prescribed binary walk within 29 returns

The [binary recurrence obstruction](binary-middle-recurrence.md) treats
the specific carry-labelled width-seven return `DADADD A^6` that the
actual seed 201487878 realizes once. It has 24 additions and increases
middle width by sixteen. The earlier failure to repeat it for that one
seed did not exclude other middle values or lengths. The new theorem
does: no finite middle can complete more than **29 consecutive copies**
of this prescribed walk, or more than **27** when its initial width is
at least twenty. These are upper bounds, not claims of attainment.

For r retained bits at both ends of the middle, the low update is
determined by the prescribed low carry, and the high update retains
both possible central incoming carries. The prescribed high carry,
overflow, and inserted middle bit are enforced at every one of the
24 steps. This gives a necessary relation for any unretained central
part. It deliberately retains extra possibilities when the two blocks
touch; such an overapproximation remains sound for exclusion.

All 24 steps are composed before a return edge is pruned. At each
inward width every retained vertex has all four bit extensions, and
every candidate source gets its complete relational image. SCC-internal
edges are retained for the next width. The width-ten graph has no edges.
The independent validator checks 268 candidate vertices, 1,152 return
edges, and 162,629 phase-reachable states counted with multiplicity.
It derives controls from the actual saved integer additions and checks
inward arithmetic using full exterior blocks, rather than importing
the producer's inward recurrence or SCC implementation.

The finite bound explicitly handles transient paths. In the condensation
DAG, a cyclic component has cost equal to the deeper-layer path bound,
an acyclic singleton has cost zero, and an intercomponent edge costs
one return. Weighted longest paths, evaluated from inward width ten
out to one, give bounds `0,1,6,8,9,11,25,26,26,27`. Two initial returns
make every finite middle long enough for all ten retained widths,
giving the global bound 2+27=29. A coarser rank-product bound of 2881
is retained as a cross-check, not the main result.

The root reviews the disjointness condition, all-branch composition,
four-way bit lifting, SCC projection, and transient-aware induction.
In particular, emptiness of the final recurrent graph alone would not
justify a bound based only on its vertex count; the condensation costs
are essential. No mathematical defect is found in this argument.
Five focused tests include full-column comparisons, touching blocks,
zero leading bits, missing-branch and altered-bound rejection, and
explicit incomplete-cap behavior.

The original raw-phase discovery reached an empty core at total width
seventeen and is recorded as reconnaissance, not an independently
replayed proof dependency. The durable macro certificate closes at
inward width ten, below its 1,000-candidate limit; its largest candidate
set has 56 vertices. No numerical scan over middle lengths is used.

This theorem does not treat every walk with the same overflow word,
other carry assignments, varying return gaps, or nonconsecutive
occurrences. It neither forces a palindrome nor proves an infinite
compatible middle. Those distinctions are preserved in the proof.

```bash
python3 scripts/certify_binary_middle_recurrence.py
python3 scripts/validate_binary_middle_recurrence.py
python3 -m unittest tests.test_binary_middle_recurrence
```

### Cross-review and a combined bound of 28 returns

The separate joint-slice reviewer checks the two fixed-m conics and
5-adic reductions, the n=2 determinant and nonresidue argument, all
45 modular states, and both strict dual-norm margins. The review finds
no conceptual defect. Before the final freeze, the author catches a
prose-only simplification in the m=2 fixed-point value: the correct
expression is `(-5093*b+13133)/16384`. The integer offset coefficients,
conic, producer, and validator were already correct. The author updates
the proof and regenerates both reports; the reviewer confirms the
corrected expression. No earlier frozen file changes.

Combining the new binary bound with a preserved result sharpens it
slightly. The earlier exhaustive minimum-middle certificate for this
same prescribed width-seven walk excludes every middle of widths zero
through thirteen. Its test is carry compatibility alone: it does not
discard a candidate merely for meeting a palindrome. The root replays
all 17,644 candidates through the first width-fourteen witness and
checks equality of all 24 prescribed control tuples with the new
certificate. The minimum width is again fourteen.

If a middle completes even one prescribed return, its initial width
was therefore at least fourteen, and its new width is at least thirty.
The new theorem allows at most 27 further returns after that point,
because thirty exceeds the required disjointness threshold twenty.
Thus the two independently verified results together give the stronger
uniform bound **1+27=28 consecutive copies** for any finite middle.
The standalone new certificate retains its valid bound of 29, which
does not depend on the earlier minimum-middle enumeration. Neither
bound is claimed to be attained. The strengthened bound has the same
fixed-walk scope and supplies no obstruction for variable controls.

### Verification lifecycle

The first complete suite passes 400 tests in 39.121 seconds, with
396 Python files unchanged during that run. The joint-slice validator
then receives additional explicit recurrence and nonresidue-list
assertions. A post-test hash comparison detects that one changed
Python file, so the earlier run is not treated as verification of the
final source state. The full suite is rerun after the new validator
and its report are stable. The final test artifact replaces the
pre-freeze result and binds the actual final implementation bytes.

The final rerun passes **400 tests** in 39.517 seconds of unittest time
(41.542 seconds wall time). All **396 Python files** are unchanged
during the run and match the final source map afterward. The log and
source map are `results/obstruction_checkpoint_tests.log` and
`results/obstruction_checkpoint_test_summary.json`.

The repository audit verifies **922 current source bindings** and
preserves all **628 frozen bindings** of the previous checkpoint.
It also checks syntax, English-script/control/whitespace screening,
local links, twelve reconstructed formula hashes, and all 1,583,958
lines of the earlier compressed seed. Mathematical validation remains
separate from these integrity checks. The audit is saved as
`results/obstruction_repository_audit.json`.

The final manifest, `results/obstruction_checkpoint_verification.json`,
binds **67 proof documents**, **179 artifacts**, the implementation and
test maps, the audit, and both revised overview documents. All **652
file-hash bindings** are independently rehashed after assembly, and
the final decoded JSON and logs pass a separate text screen.

The next research boundary remains mathematical, not computational
verification: longer or arbitrary dyadic suffixes, possible degenerate
conics, the two-anchor region n,m>=3 with the stated congruences, and
binary returns with varying control words. No new accepting base or
ordinary Lychrel family is claimed in this checkpoint. The continuing
exploration goal remains active.

## All-length conic nondegeneracy and the joint diagonal

This continuation keeps the priority on provable structures in other
bases. At entry, all 652 bindings of the preceding obstruction manifest
are independently rehashed. The 650 bindings outside README and this
chronological log remain frozen. New proof packages are added rather
than changing the historical statements that identified open cases.
Chat remains Chinese; all repository material remains English.

### Removing the fixed-suffix degeneracy exception

The previous universal conic reduced a fixed suffix to finitely many
divisor targets only when its constant Z was nonzero. The new
[nondegeneracy proof](dyadic-suffix-nondegeneracy.md) removes that
exception for every genuine odd/even center suffix from `00001100`,
with no bound on suffix length, hierarchy index, or numeral base.
Its exact statement in the canonical normalization is
`v_3(Z_raw)=2`; the primitive constant has valuation zero.

The center row is `(-1,4) A^k` for odd centers and
`(-7,-2) A^(k-1)` for even centers, with
`A=[[-3,-2],[2,-4]]`. The dual norm is respectively
`60*16^k` and `15*16^k`. The scalar `2a+8c` is always divisible by
fifteen, by the characteristic recurrence and its first two values.
These observations alone are insufficient: the abstract one-edge row
and offsets `(a,c,d,e)=(11,-14,7,-2)` really do give Z_raw=0.
The exploratory norm equation `X^2+15S^2=5H/8`, where S=d+e and
X=2J-9S, therefore cannot be excluded without using the carry constraints.
All of these intermediate formulas and the counterexample are retained
in the proof document.

An attempted vector telescoping argument used the exact decomposition

```text
x' = (A/4)*x + b*U(new)+V(new)-U(old)-b*V(old),
U(s) = ((-3h_l+2c_l+2d_l+e_l)/4,
        (2h_l+4d_l+2e_l)/4),
V(s) = ((-4h_r-2c_r-e_r)/4, (4d_r-2e_r)/4).
```

At the formal substitution b=1 the translation is g(new)-g(old),
where g=U+V. This did not supply a homogeneous conjugacy: shifting
coordinates by g leaves a term involving `(A/4-I)*g(old)` because the
linear part is A/4, not the identity. The successful replacement is a
scalar congruence.
The row ell=(2,1) is fixed by A modulo three. For carry state s define
`P(s)=(c_l-c_r)+2(d_l-d_r)+(e_l-e_r)+2(h_l-h_r)`.
The edge translation obeys `ell*(u+v)=P(new)-P(old)` modulo three.
Genuine terminal equalities give terminal constant -P, and the initial
potential is zero. The pullback therefore forces d+e=0 modulo three
at every length. The proof includes exact integer versions of the
edge and terminal identities, not just numerical residue checks.

Writing J=15j and K=15h, the first summand of Z_raw is divisible by
27, while 3000H has exactly two factors of three. They cannot cancel.
The gcd of the six canonical conic coefficients also has exactly two
factors of three, so the primitive Z is a nonzero 3-adic unit.
Every integer center has odd C_n dividing Z. Each fixed suffix thus
has a finite signed odd-divisor target set, without a degeneracy
qualification. This does not yet decide all recurrence target hits,
and the collection of all finite suffixes is still unbounded.

An independent validator reconstructs the affine maps directly from
original digit columns. It checks all 65,536 old/new carry pairs,
64 odd terminals, and 1,024 even terminal pairs; verifies the local
induction identities; reconstructs all 17,477 center-compatible words
of lengths zero through two without first-exit filtering; and checks
52,431 exact conic substitutions from an independent hierarchy
recurrence. Its ordered-record digest agrees with the producer.
These finite controls verify transcription; the local identities and
induction establish the unbounded theorem. Four focused regression
tests pass, including the zero-edge odd case and the false abstract
offset generalization.

```bash
python3 scripts/certify_dyadic_suffix_nondegeneracy.py
python3 scripts/validate_dyadic_suffix_nondegeneracy.py
python3 -m unittest tests.test_dyadic_suffix_nondegeneracy
```

### A uniform exclusion for equal insertion counts

The new [joint diagonal proof](joint-core-diagonals.md) excludes
**every n=m>0** on the specified base-52866 two-anchor backbone.
At n=m=0 the unique integer center is still base 52866. All indices
are covered; the result is not an enlarged diagonal scan.

On the diagonal the center coefficients become quadratic forms in
`S=4^n,a_n,b_n`, where `a'=b-7a`, `b'=-16a`, and
`b^2-7ab+16a^2=S^2`. Working modulo the odd C, divide only by the
unit S and reduce both center equations using this conic. Eliminate
y without dividing by its potentially nonunit coefficient. An exact
integer polynomial Bezout identity then gives a fixed divisor bound
independent of n. The proof writes out every polynomial and explains
why the elimination works over composite residue rings as well.

After the known mod-three and mod-eight restrictions, exactly 864
signed divisor targets remain. Ten complete recurrence orbits,
containing 219 states in total, leave only C=-11. A six-coordinate
matrix identity and a unit projected derivative give
`v_3(C[n,n]+11)=v_3(n)` for every n>0. Hence that last target occurs
only at the origin. The fourth-order diagonal recurrence is proved
by a row operator identity, not fitted to the saved controls.

The original raw-resultant route was valid but left 3,240 targets
and needed a larger final modulus. The normalized explicit Bezout
identity gives a smaller certificate. This failed simplification and
the need to avoid division by nonunits are documented. Integer
controls through index 64 are retained separately from the proof.
An independent validator rebuilds six seed pairs and four diagonal
pairs from digit columns, checks the transfer and annihilation,
multiplies the Bezout polynomials, verifies the prime factorization
and target list, replays every modular state, and checks the lifting
identity. Both production and independent validation pass.

No new accepting pair is found. Any additional acceptance in this
joint family must now be off the diagonal, with n,m>=3,
n=0 or 2 modulo three, and base B=n modulo three.

```bash
python3 scripts/joint_core_diagonals.py
python3 scripts/joint_core_diagonals_validate.py
```

### Arbitrary binary gaps expose a boundary-relaxation limitation

The [variable-return package](binary-variable-returns.md) replaces the
fixed waiting count by every finite number k>=0 of the prescribed
waiting loop. Its relation is exactly `Q o L* o P`: a 20-addition
prefix, the reflexive-transitive loop closure, and the final four
additions. Each finite closure is completed before it contributes a
macro edge. Recurrent lifting preserves all internal SCC edges and
all four inward-bit extensions; intermediate states are unrestricted.

The decisive result is algebraic. Projecting the complete carry-labelled
walk `W_w(j)` from exterior width w>=7 to width seven gives
`W_7(2(w-7)+j)`. The proof expands the positive-shadow recurrence into
seven explicit powers-of-two expressions, proves their residues by
divisibility at the stated symbolic thresholds, and checks the reset
and recovery carries separately. In particular, the final halved high
block alone would not distinguish its two possible incoming carries;
the full inward-block carry equation forces the correct zero carry.

Taking w=7+r supplies a formal zero-state self-loop at inward width r
for every gap k>=2r. Its projection remains a zero-state self-loop at
each previous level and therefore survives every recurrent lift.
Consequently, increasing the width or frontier cap cannot make this
particular arbitrary-gap relaxation empty. This is a proof of a
method's limitation, not an infinite integer construction.

The order of quantifiers matters. The local witnesses can use longer
waits as r increases. Along k=2r the next reset time is 20+4r, which
tends to infinity; on each fixed time interval their limit follows
the positive shadow and waits forever instead of completing another
return. Local loops at every finite width therefore do not supply
one finite middle or infinitely many compatible completed returns.
This explains precisely why the successful fixed-gap exclusion does
not extend just by replacing the wait with a loop closure.

The package also derives the actual deterministic branch rule at
`K_w=(0,3*2^(w-2)-1)`. For an m-bit middle M and C=2^m, the first
required carry exists only if `M+R_m(M)>=C`. Set
`U=M+R_m(M)-C` and `V=U+R_m(U)+1`. If V<C, the waiting pair keeps
exterior K and gives new middle C+V; if V>=C, it resets to J and
gives middle V-C. Both new middles have specified width m+1, including
a leading zero after reset. The next recovery still has its own
compatibility conditions. This exact rule is a concrete constraint
for future work on actual middles, not yet an invariant for full
variable returns.

Eight complete inward macro layers contain 600 candidate vertices,
26,527 edges, and 1,589 evaluated loop-source rows. At width nine,
280 candidates require more than the unchanged 1,000 loop-source
cap, so that partial layer is discarded. The separate zero-source
closure is complete through width twelve and reaches the same cap
at width thirteen. Neither cap result is treated as a rejection.

For the twelve completed zero-source models the saved subset orbits
close with period one. Their accepted gap languages are all k>=a_r,
where a_r is zero through r=7, one for r=8,9,10, three at r=11, and
five at r=12. This describes all gaps in those finite-width relaxed
models; it does not extrapolate the thresholds to larger widths or
claim actual middle realizability. A historical bounded width-thirteen
probe is explicitly separated from the unfinished full closure.

An independent validator reconstructs full-block additions using the
frozen independent reversal checker, replays the complete loop tables,
closures, macro graphs, SCC data, and subset cycles, and independently
reproduces both cap failures. It checks 63 separately constructed
projection controls comprising 6,048 raw additions, all seven symbolic
residue rows, and 1,533 full-integer waiting/reset cases. The root's
conceptual review finds the projection, quantifiers, carry disambiguation,
and actual-middle branch rule sound within the documented scope.
Five focused tests pass, including missing-branch rejection, zero-loop
closure, actual leading-zero resets, and explicit incomplete caps.

```bash
python3 scripts/certify_binary_variable_returns.py
python3 scripts/validate_binary_variable_returns.py
python3 -m unittest tests.test_binary_variable_returns
```

### Cross-review and verification lifecycle

A separate agent independently reviews the diagonal proof after
completing its nondegeneracy theorem. The review recomputes the
quadratic transfer, both fourth-order row annihilations, the integer
Bezout identity and prime factors, every target and all 219 modular
states, and the lifting derivative 198915664. It verifies that only
units S, 256, and 3 are inverted under their stated hypotheses, while
the potentially nonunit coefficient u is never inverted. No defect
is found. The root separately reruns the independent diagonal checker.

All three new mathematical packages are frozen before the full-suite
run. The root's independent nondegeneracy validator, rather than the
producer alone, reconstructs every saved record digest and conic
substitution. File integrity, mathematical validation, and regression
testing remain separate checks. The following final checkpoint records
their actual results without treating this research continuation as a
complete solution of the broader Lychrel problem.

The complete suite passes **409 tests** in 43.253 seconds of unittest
time (45.312 seconds wall time). All **406 Python files** have identical
hashes before and after the run. The exact log and tested source map
are `results/nondegeneracy_checkpoint_tests.log` and
`results/nondegeneracy_checkpoint_test_summary.json`.

The repository audit verifies **956 current source bindings** and all
**650 preserved bindings** from the obstruction checkpoint. It also
checks English-script/control/whitespace screening, syntax, local
links, the inherited reconstructed formula hashes, and all 1,583,958
lines of the previously constructed compressed seed. The final
manifest binds 70 proof documents, 189 artifacts, the source and test
maps, the audit, and both updated overview documents. Mathematical
proofs and their independent validation remain distinct from these
integrity checks.

The next mathematical questions are now narrower: classify longer
fixed suffixes with the unconditional divisor reduction, resolve
shifted diagonals or other off-diagonal insertion families, and use
actual middle compatibility instead of the proved-insufficient
arbitrary-gap boundary relaxation. No new ordinary Lychrel family
or decimal existence result is claimed in this continuation. The
research goal remains active.

## Four-edge suffixes, exact index lifting, and actual binary waits

This continuation preserves the nondegeneracy checkpoint and advances
four related questions. All statements below retain their specified
carry architecture. No decimal existence result or new ordinary
Lychrel family is asserted.

### Exact suffix coverage through four edges

The [four-edge proof](dyadic-four-suffixes.md) classifies every suffix
of length at most four after the fixed boundary and any legal early
hierarchy index, over all integer bases. The inherited one- and
two-edge binary cores are joined by exactly two four-edge binary
cores, `0010010001` at index zero and `0001001010001` at index one.
There is no three-edge acceptance. These are fixed-width cores with
significant leading zeros, not ordinary seeds.

This proves a sharp structural bound: nonbinary acceptance in this
branch requires at least five suffix edges. The known base-27026
word `01001001,11010010,10110001,00110111,00111111` at index zero
achieves five and is independently replayed through the full core
identity. The statement has no base or hierarchy-index cutoff.

The exhaustive word space is compressed without dropping words. Each
edge has fixed linear part A/4, so the center offsets are affine in
the independent carry bits. The first edge has four free bits; each
internal edge has eight. Odd centers add six final bits; even centers
add two, with their final c,d pairs copied in reverse from the preceding
edge. Thus k-edge words have 8k-6 or 8k-10 free bits. The coefficient
of each offset pair in the finite Laurent product
`X^d0 Y^e0 product_i(1+X^u_i Y^v_i)` counts its exact multiplicity.
The dynamic count table preserves collisions and zero increments.

The four batches contain 262,144, 16,384, 67,108,864, and 4,194,304
word/parity cases, respectively for three-odd, three-even, four-odd,
and four-even. Their distinct form counts are 19,772, 3,140, 632,988,
and 115,076. In total, 71,581,696 cases reduce to 770,976 forms.
This is an exhaustive symbolic aggregation, not a random sample.

For H=4a^2+2ac+4c^2, J=15d+2a+8c, K=15e-2a-8c, the necessary
norm inequality becomes

```text
N(b)=(8J^2-8H)b^2+(16JK-29H)b+(8K^2-38H) <= 0.
```

For positive leading coefficient, the saved bound B satisfies
`N(B+1)>0` and `N'(B+1)>0`. This settles 744,201 forms with proved
base bounds at most 852; the exact dyadic chain theorem then bounds
the possible hierarchy index by three. This bounded part follows
from inequalities, rather than an imposed search limit.

The other 26,775 forms use primitive conics. The numerator pair is
first divided by its positive common gcd g. Substitution into the
conic multiplies its quadratic coefficients by g squared and linear
coefficients by g before primitive normalization. This order is
necessary to obtain a valid divisor constant for the scaled pair.
The certificate retains 576 full modular orbits with 13,976 states,
shared only when their entire initial state and modulus agree.

Remaining targets occur at exact anchors between -5 and 6. The
three-edge exploratory anchor range initially stopped at -3 and left
56 exceptions; all were resolved at -4. In the four-edge exploration,
eight targets survived primes through 97: seven were eliminated at
107 and the last at 139. Every used orbit closes within the unchanged
10,000-state cap. Negative anchors are auxiliary recurrence values,
not negative-length paths. Positive-anchor uniqueness also excludes
earlier indices, using the unit derivative at those earlier indices.

There remain 194 form candidates, representing 30,493 word/parity
cases. They yield 76 distinct numeric frontiers, with 292 complete
layers and 1,209 retained digit states in total. All 16 permitted
first exits and all 256 later carry choices are checked against the
original digit equations, with no frontier cap. Equal center forms
are not assumed to have equal digit feasibility. Only the two new
binary cases accept. Every saved numeric layer has its edge count
equal to its retained-state count, so no two paths merge in this
particular enumeration. Induction from the single initial state
therefore shows that retaining one witness per state has not hidden
additional accepting words; the four-core list is exhaustive.

The independent validator imports no producer arithmetic. It builds
formal affine expressions directly from digit columns, reconstructs
all multiplicities, and additionally enumerates all 278,528 three-edge
cases individually. It checks the norm alternatives, conic scaling,
closed modular states, all 4,611 exact anchors, and every numeric
frontier. Both inherited binary witnesses, both new binary witnesses,
and the nonbinary sharpness witness are replayed independently.
The compressed certificate and separate validation result retain the
source bindings and all proof records needed for reproduction.

```bash
python3 scripts/certify_dyadic_four_suffixes.py
python3 scripts/validate_dyadic_four_suffixes.py
python3 -m unittest tests.test_dyadic_four_suffixes tests.test_dyadic_four_suffixes_independent
```

### A universal isometry of hierarchy indices

The [index-isometry proof](dyadic-index-isometry.md) makes the lifting
step uniform for every genuine fixed suffix. Canonical residues are
`C_n=d-n` and `D_n=1-d+n` modulo three. For
`v_n=(C_n,C_(n+1),C_(n+2))`, the recurrence transfer satisfies
`T^3=I+3B`, and the projected derivative is
`21C_n+4C_(n+1)-C_(n+2)=1` modulo three at every integer n.
The binomial expansion has a unique lowest-valuation term, giving

```text
v_3(C_m-C_n)=v_3(m-n), for all distinct integer m,n.
```

Negative indices live in Z[1/2]. They are algebraic auxiliaries; no
negative-length carry interpretation or integrality at all primes is
assumed. A rational unit rescaling preserves the valuation identity,
with the corresponding inverse unit in the lifting formula.

The initial index digit for target z is `n_1=d-z` modulo three,
with slope minus one. Starting with the next digit, the slope is
plus one: `C_(n+t*3^r)=C_n+t*3^r` modulo `3^(r+1)` for r>=1.
Confusing these signs would give an incorrect lifting algorithm.
The reusable module computes the unique possible index class by
modular matrix exponentiation instead of constructing huge integers.

A target occurs at most once over all signed integer indices. Thus
an exact negative anchor excludes all nonnegative occurrences. However,
every integer target has a compatible index residue at every finite
precision. These residues alone do not decide whether the 3-adic limit
is a nonnegative ordinary integer. The proof explicitly preserves this
limitation; exact anchors, other modular obstructions, or index bounds
remain necessary.

The independent validator checks 69 forms from raw columns, 8,280
signed-index valuation comparisons, 20 finite permutations, 48 lifting
traces, and five exact anchors. A separate read-only conceptual review
checks the rational ambient ring, binomial valuation bound, sign change,
unit rescaling, and finite-precision limitation. It also runs 1,125
additional signed/unit/precision controls without modifying the package.
The controls verify implementation; the symbolic identities prove the
all-index result.

```bash
python3 scripts/certify_dyadic_index_isometry.py
python3 scripts/validate_dyadic_index_isometry.py
python3 -m unittest tests.test_dyadic_index_isometry
```

### Every fixed joint offset is nondegenerate

The [fixed-offset proof](joint-core-offsets.md) extends the previous
joint diagonal reduction to `(n,m)=(k,k+h)` and `(k+h,k)` for every
fixed h>=0. Quadratic coefficient forms and the invariant conic yield
explicit polynomials F_h and G_h of degrees three and four. Elimination
never divides by the potentially nonunit coefficient of the remaining
variable. The integer Sylvester adjugate gives a Bezout identity and
a necessary divisor bound independent of k.

The essential new theorem is that this resultant never vanishes for
any offset. Both coefficient transfers have full period eight modulo
17. All 16 states preserve the polynomial degrees and have nonzero
Sylvester determinants. Periodicity therefore proves nondegeneracy
for every h. It also excludes `17 | C` at every integer center in the
whole joint family. Each offset has its own finite target set; no
single offset-independent target list or terminating all-offset
classification is inferred.

Four complete exclusions are obtained for h=1,2 in both directions.
The target counts are 162, 1,080, 486, and 648. Altogether, 32 closed
orbits with 549 states eliminate all 2,376 targets, without a lifting
remainder. Attempts to use a single modulus 7, 11, or 13 had retained
zero determinants in some offset states; all 168 states of these
failed attempts are retained rather than silently discarded.

The proof includes every offset transfer, quartic row-annihilation
induction, integer Bezout polynomial, and prime factorization. The
independent validator reconstructs the raw carry seeds, verifies all
identities and modular cycles, and rechecks the 673 preserved bindings
from the previous checkpoint. The root separately reviews the proof
and reruns that validator.

Together with the inherited slices and diagonal exclusion, any new
joint acceptance must satisfy `n,m>=3`, `|n-m|>=3`, `n=0 or 2 mod3`,
and `base=n mod3`. The remaining off-diagonal quadrant is unresolved.

```bash
python3 scripts/joint_core_offsets.py
python3 scripts/joint_core_offsets_validate.py
```

### Actual finite binary middles can wait forever

The [binary waiting proof](binary-waiting-loops.md) replaces the previous
boundary-only witnesses with actual finite middles. At exterior
`K_w=(0,3*2^(w-2)-1)`, w>=3, the literal words

```text
A_t=1^t1010^t, B_t=1^(t+1)1010^t
G(A_t)=B_t, G(B_t)=A_(t+1).
```

satisfy both prescribed carries in every waiting pair. Direct word
expansions prove these identities for all t>=0; exterior digit
mismatches exclude palindromes in every raw phase. The resulting
ordinary binary family is exactly a previously known shell in new
coordinates. This disproves universal termination of actual waits,
but an infinite wait completes no further reset or variable return.

For padding `E(M)=1M0`, exact arithmetic proves equivalent waiting
domains and `G(E(M))=E(G(M))`. Hence padding preserves the exact exit
time and exit branch; it cannot create arbitrarily long finite waits.
At reset, `H(E^p(M))=0^p H(M) 0^p`. The leading-one conjugacy
`G(1W)=1 F_2(W)` also has exactly equivalent domains. After one
successful loop every middle begins with one, so the waiting problem
reduces to the existing raw binary core map.

Every reset middle R of width n begins with `00` and ends with `0`.
Writing `Q=R+reverse_n(R)` and `T=Q+reverse_n(Q)` proves `Q<2^n`
and `T<2^(n+1)`. Thus every reset completes the visible exterior
recovery. Its second carry can be one, because that bit is absorbed
into the middle while the exterior still returns correctly. The
prescribed zero carry requires `T<2^n`. One padding pair guarantees
this condition; an early estimate requiring two pairs was unnecessarily
weak. The example M=63 at width six gives R=30 at width seven,
Q=90, and T=135: visible recovery succeeds with carries `(0,1)`.
Padding once gives final middle 270 at width ten and carries `(0,0)`.

The intermediate recovery is palindromic exactly when Q is. Zero
padding preserves this condition. The middle `11` resets through a
palindrome, whereas `1111` has nonpalindromic reset/recovery at every
exterior width and padding count. Correct exterior recovery alone
therefore does not ensure a nonpalindromic ordinary trajectory.

All 8,191 initial middles of widths zero through twelve, including
leading zeros, are classified by exact exit or a proved normalized
cycle: 4,159 first-carry failures, 2,966 resets, 1,066 indefinite
cycle entries, and zero unresolved cases. Nine reached cycles each
have two loops and one absorbed padding pair. The largest visited
normalized width is 14 and the largest outcome time is 13 loops;
the fixed caps of 64 maps and width 64 are never reached. No claim
is made for every initial width or every possible aperiodic orbit.

The independent full-integer validator checks all classified inputs,
17,326 classification pairs, 6,141 padding cases, 768 recovery cases,
1,023 leading-one conjugacy cases, and 40 family controls at exterior
widths 3, 7, and 20. The root reruns it and reviews the infinite-word
proof, exact domain equivalence, and the distinction between visible
recovery and a prescribed carry. No larger relaxed boundary graph or
GPU scan is used.

```bash
python3 scripts/certify_binary_waiting_loops.py
python3 scripts/validate_binary_waiting_loops.py
python3 -m unittest tests.test_binary_waiting_loops
```

### Verification lifecycle and remaining questions

The independent four-edge review found no mathematical defect. A
concurrent edit briefly replaced the producer's two regression tests
with the independent review tests, invalidating a source hash. Both
sets are preserved in separate files; the producer is regenerated
with the final test bytes before official validation. This is a
source-binding repair, not a changed classification or a suppressed
arithmetic failure.

The next questions are longer suffixes beyond the sharp five-edge
threshold, joint offsets at least three, and actual middle dynamics
with infinitely many completed returns. The universal index theorem
helps certify target uniqueness but does not decide arbitrary targets.
Padding identities eliminate shortcuts based on merely adding buffers.
The overarching research goal remains active.

The full suite passes **425 tests** in 43.566 seconds of unittest
time (45.760 seconds wall time). All **421 Python files** have
identical hashes before and after that run. The exact log and tested
source map are `results/sieve_checkpoint_tests.log` and
`results/sieve_checkpoint_test_summary.json`.

The repository audit passes **1,011 current source bindings** and all
**673 preserved bindings** from the nondegeneracy checkpoint. It
checks source syntax, English-script/control/whitespace screening,
local links, inherited formula hashes, and all 1,583,958 compressed
seed digit lines. A separate read-only review confirms the new
compressed-certificate and source-map handling.

The final manifest, `results/sieve_checkpoint_verification.json`,
retains 74 proof documents and 201 artifacts, binds the tested source
map and both updated overviews, and records proof scope, independent
reviews, failed approaches, and remaining questions. Its file bindings
are separately rehashed after assembly. These integrity checks are
kept distinct from mathematical proof and independent arithmetic
validation. This is a research checkpoint; the broader goal remains
active.

## Five-edge completeness, packed bands, and actual completed returns

The preceding sieve checkpoint is independently rehashed at the start
of this continuation: all 706 bindings pass. Its 704 non-overview
bindings remain frozen; only README and this chronological log are
updated. This turn produces a complete five-edge classification,
a stronger all-length carry lattice, smaller all-offset divisibility
bounds, and an actual completed-return interface. These results do
not settle the overarching Lychrel exploration goal.

### A convex envelope avoids enumerating billions of assignments

The [five-edge proof](dyadic-five-suffixes.md) begins with 34 odd-center
and 30 even-center Boolean carry bits, representing 18,253,611,008
word/parity assignments. Every form is affine in these bits. The
positive-leading-coefficient region of the norm inequality can be
covered before enumerating exact forms: iteratively take the convex
hull of P and P+v for each affine increment v.

For each permitted d column, an exact rational polygon slice bounds e.
The lattice condition d=2 modulo four and the inherited congruence
d+e=0 modulo three restrict its integer endpoints. Choose the endpoint
K*=15e-s opposite in sign to J=15d+s. Once J*(J*b+K*) is positive,
its squared center expression is a lower bound for every admissible e.
Three exact inequalities at B+1 certify a uniform forbidden half-line:
the signed expression, norm quadratic, and derivative must be positive.
All remain positive at larger b. This derivation and the negative-J
case are written explicitly in the proof.

Independent bounds on J and K first gave 166496 and 25717. The polygon
alone gave 85825 and 12693. Keeping the d lattice reduces these to
5580 and 2127, respectively for odd and even centers. These are safe
common bounds, not maximum accepting bases. The final envelopes have
36 and 32 vertices and 16,253 and 7,011 positive d columns. Every legal
base and hierarchy index below these bounds is then checked exactly.
The remaining nonpositive region has 265 odd and 133 even d columns.

The independent arithmetic validator does not call the polygon routine.
For every saved supporting halfplane, it minimizes its linear form
exactly over all Boolean choices using a sum of negative increments.
This proves containment. It derives each vertical slice by intersecting
halfplanes and checks every column inequality. The distinction between
convex containment and exact discrete support is preserved throughout.

### A stronger carry lattice makes exact band compression practical

The [packed-band proof](suffix-band-compression.md) derives the new
all-length congruence `d+e=0 modulo 15`. The earlier modulo-three
potential is joined by the exact modulo-five identity

```text
(1,1)*(u+v)=R(new)-R(old),
R(s)=2c_l-2c_r+6d_l+4d_r+3e_l-3e_r-h_l-4h_r.
```

Since `(1,1)A=-(1,1)` modulo five and four is minus one there,
formal substitution b=1 preserves `p+t+R(s)`. It is an algebraic
specialization, not a numeral system. Odd-center pullback constants
are `-4^k R(start)`; even-center constants are `3*4^(k-1) R(start)`.
The last even edge's denominator is included in the latter expression.
Both vanish because the initial carry potential is zero. Combining
with the same canonical modulo-three normalization proves the
modulo-fifteen theorem at every suffix length.

For the permitted first-edge architecture, d=2 modulo four. Thus
increment coordinates `x=Delta d/4` and `y=(Delta d+Delta e)/15` are
integers in a lattice of index sixty. Complement variables with
negative x increment, then discard a partial x only if all remaining
increments cannot bring it into the requested band. For each x,
pack its y-count polynomial into one arbitrary-precision integer.
Forty-bit odd fields and thirty-two-bit even fields exceed the total
assignment count per coefficient, so integer addition cannot carry
between coefficient fields. Negative y origins are aligned before
shifting; zero increments correctly double counts.

The resulting tables contain 438,106 odd and 99,593 even forms, with
word multiplicities 1,050,956,596 and 71,774,797. Peak packed storage
was approximately 9.44 MB and 1.49 MB in the exploratory runs. The
method remains exact, but no polynomial complexity or manageable
future arithmetic is inferred from these observations.

Independent OR bitsets process the original signed variables in the
reverse order and reconstruct all 537,699 support points. Every one
of the 398 d-column multiplicity totals is independently checked;
34 individual five-edge counts use meet-in-the-middle controls, and
all 115,076 older four-edge even multiplicities are compared with
ordinary tuple-keyed counting. Individual five-edge multiplicities
are not all independently recomputed: their guarantee is the exact
no-carry packing proof, supplemented by these stated controls. The
classification depends on full support, which is independently
reconstructed exhaustively.

A separate read-only review checks the modulo-five identity and both
terminal denominator factors, field-width proof, complement bijection,
pruning, and independent-validation scope. It reruns the independent
validator without rewriting its artifact and reports no defect.
The local identity checks cover all 65,536 carry pairs, 64 odd centers,
and 1,024 even center pairs; induction supplies the unbounded result.

### The complete five-edge arithmetic reduction closes

For every retained five-edge d column, the first three canonical C
coefficients have gcd one. The conic pair is therefore already
primitive regardless of e. All 537,699 exact band forms have nonzero
conic constants; their largest odd parts are 564,668,875 and
99,046,375. Complete signed divisor enumeration covers 16,627,930
target occurrences. There are 76,629 exact anchor hits, at indices
-6 through 6. The discovery window was -12 through 18; neither
window is an index cutoff on the classification.

The universal index-isometry theorem proves each target's uniqueness.
Negative anchors exclude all nonnegative hits; positive anchors leave
one exact candidate. Every other target is excluded by a complete
modular recurrence orbit. All saved excluding orbits close, with
1,014 orbits and 72,376 states in total.

Only one target survived the initial moduli through 139:
`-45329225` for form `(1451,3346,-2494,11689)` and odd conic constant
226646125. Its complete modulo-149 orbit has 1,850 states and retains
it; its complete modulo-151 orbit has 75 states and excludes it.
The retaining control is saved alongside the excluding proof. No
orbit cap is increased, and no incomplete orbit is used.

The conic branch leaves 1,154 form candidates and 898 distinct index/base
pairs. The norm envelopes supply 467 pairs. Their union has 1,241
pairs, each checked through exactly five full digit layers without a
frontier cap. All 6,205 layers, containing 24,671 states in total,
have edge count equal to state count. Induction from one initial state
proves that no histories merge, so storing one path per state loses
no accepted word.

Exactly six length-five suffix occurrences accept: five binary ones
and the known base-27026 core, all at hierarchy indices zero or one.
One binary occurrence is the width-thirteen value-593 core already
present at four edges; moving an initial repeated loop into the
hierarchy changes its decomposition but not its core. After this
explicit deduplication, the complete at-most-five list has **eight
binary fixed-width cores and one base-27026 core**. There is no new
ordinary Lychrel family. The independent validator reconstructs raw
column expressions, every convex bound, conic, target, anchor, orbit,
numeric frontier, full core witness, and the core deduplication.

```bash
python3 scripts/certify_suffix_band_compression.py
python3 scripts/validate_suffix_band_compression.py
python3 scripts/certify_dyadic_five_suffixes.py
python3 scripts/validate_dyadic_five_suffixes.py
python3 -m unittest tests.test_suffix_band_compression tests.test_suffix_norm_envelopes
```

### Actual completed returns require the broader carry interface

The [completed-return proof](binary-completed-returns.md) gives an
exact partial map for the specified width-seven visible return path.
At an overflow whose exterior high sum before the middle carry is
even, both possible high carries give the same visible high block.
The carry becomes the inserted middle bit. Therefore the full middle
update is `M+reverse_m(M)+alpha`, with width m+1; fixing or discarding
the carry would lose valid actual trajectories.

Thirteen of the twenty prefix steps have this free-carry form. The
other seven are necessary carry gates. The complete table proves
necessity and sufficiency for reaching the waiting exterior K, and
the prefix increases middle width by fourteen. Only prefix phases
1,3,7,9 can be palindromic; the corresponding middle reversals decide
these four gates exactly.

At K, strip the mandatory leading one and use the raw binary core
map. A lower exit leaves the interface; an ordinary core step gives
a waiting loop; an upper exit resets. The exact reset/recovery formulas
then give the S middle, and the twenty-operation prefix either exits
or reinjects a new core. Each reinjection adds sixteen core bits in
24 raw additions; k preceding waiting loops add k bits and 2k
additions. Nonpalindromicity also requires the intermediate recovery
sum Q to differ from its reversal. Infinite waiting and infinitely
many completed returns remain distinct outcomes of this explicit map.

The source middle 311 at width eleven, seed **25205638**, completes
a nonpalindromic 24-addition visible return with final middle
905472 at width twenty-seven. Prefix carries at indices 0,1,3,5
are one, whereas the frozen prescribed word uses zero. This is an
exact counterexample to automatically applying the old fixed-carry
repetition bound to all visible returns, even at the same gap and
length. No minimum seed or middle claim is made.

Waiting padding does not commute with the completed return. For the
reset source 255 at width eight, padding counts 0,2,3 yield respectively
next-prefix failure at phase 2, full success, and failure at phase 14.
All followed phases in these controls are nonpalindromic. Thus padding
can change the reinjection domain itself. Even a finite identity
`W -> E^g(W)` would need a separate equivariance proof before it could
be iterated forever. A different control, middle 87 at width nine,
completes the visible return but hits a recovery palindrome, exposing
another insufficient criterion.

The independent full-integer validator imports no package arithmetic.
It checks all 511 small prefix inputs, 1,023 small cores, seven exact
return controls and eight reset/reinjection controls. The root reruns
it and reviews the free-carry inserted-bit calculation, all domain
gates, width increments and palindrome phases. Six focused tests
preserve alternate carries, leading zeroes, empty cores, padding
failure, and explicit finite-cap incompleteness. No infinite sequence
of nonpalindromic completed returns is asserted.

```bash
python3 scripts/certify_binary_completed_returns.py
python3 scripts/validate_binary_completed_returns.py
python3 -m unittest tests.test_binary_completed_returns
```

### Removing projection factors strengthens every offset bound

The [joint-resultant proof](joint-offset-resultants.md) replaces the
large general offset resultant by a much smaller necessary divisor.
For offset coordinates `(a_h,b_h)` with
`a'=b-7a`, `b'=-16a`, and `Q=16a^2-7ab+b^2=16^h`, define

```text
V_terminal=430260736*a^2-194976496*a*b+27908023*b^2,
V_early=432918391*a^2-195735826*a*b+27908023*b^2.
```

At every integer center on either fixed-offset line,

```text
C divides 5^(5+2*epsilon_h)*V_h,
epsilon_h=1 when h=4 modulo five, and zero otherwise.
```

This is an all-offset theorem. The quadratic sequences are positive,
satisfy `V_(h+3)=33V_(h+2)-528V_(h+1)+4096V_h`, and obey the strict
bounds `23000000*16^h < V_h < 29000000*16^h`. The magnitude bound is
on C, not on the running index; it does not suppress possible
oscillatory cancellation by an unproved growth estimate.

The key step is to use four unimodular row projections `(C,D)`,
`(D,C)`, `(C+D,D)`, `(C-D,D)`, always working modulo the original C.
For each, elimination gives the exact resultant factorization

```text
Res(F_j,G_j)=-2^112*3^2*5^5*Q^3*J_j^2*V.
```

The cubic J_j is the projection factor `Res(u_j,v_j)`. It cannot
simply be cancelled from a divisibility statement. Instead, C divides
all four resultants and hence their gcd. Homogeneous cubic resultant
identities show that the common projection factor has no odd prime
factors except three and five: the gcd of three pairwise cubic
resultants is `2^215*3^3*5^7` in the terminal direction and
`2^237*3^4*5^7` in the early direction. At every odd prime at least
one of a,b is a unit because Q is a power of two. The homogeneous
adjugate identities use that fact and require no division by J_j.

The remaining five-adic valuation needs the conic constraint. Common
projective zeros modulo 25 exist at t=1,6,11,16,21. However they all
make `Q(1,t)=(t-1)^2` vanish modulo five, so none can represent an
offset with Q=16^h. Therefore the projection gcd has five-adic
valuation at most one. A complete period-ten coordinate orbit modulo
five determines that valuation exactly: it is one precisely at
h=4 modulo five. Factors two and three can be removed using the
previously proved unit conditions on C. This proves the smaller
bound without an offset cutoff.

An exact quadratic transfer matrix proves the cubic recurrence for V.
Positive definiteness of V and of both differences with 23 million Q
and 29 million Q proves positivity and the strict bounds. No numerical
eigenvalue estimate is used. The two quadratic forms are related by
`V_early(a,b)=V_terminal(a,7a-b)`, and this reflection preserves Q.

The new divisor bound excludes all twelve entire lines h=3 through
8 in both directions. Only 300 signed targets remain after the
inherited C=5 modulo eight condition; 51 complete modular orbits
with 915 states eliminate them all. Prime factorizations are checked
exactly. Together with the prior slices, diagonal and offsets one
and two, any new joint acceptance must have `n,m>=3`, `|n-m|>=9`,
`n=0 or2 modulo three`, and `base=n modulo three`.

The failed simplifications are retained. The C and D projections
alone leave extra prime factors; adding C+D still leaves eleven in
the terminal direction, and C-D is needed. Primitive offset
coordinates alone do not bound the five-adic valuation: the modulo-25
projective zeros exist, and the unit norm is essential. Complete
joint recurrence tables modulo 5,25,125 each have twenty common-zero
index pairs, so that separate reconnaissance does not establish a
uniform bound on the five-adic valuation of C. It is not used in
the successful proof.

The producer verifies all eight polynomial factorization identities
coefficient by coefficient in the integer quotient ring with
`S^2=Q(a,b)`. Independent verification uses exact rational Gaussian
determinants and polynomial interpolation with proved degree bounds:
fifteen terminal evaluations determine degree-fourteen homogeneous
forms, while twenty-nine rational-conic parameter evaluations
determine degree-at-most-twenty-eight pullbacks. The inverse rational
parameter and separate a=0 points justify coverage of every offset,
rather than extrapolation from a finite list of h values. The
validator also replays the original recurrences, gcd identities,
prime factors, every modular orbit, and all 704 preserved bindings.

```bash
python3 scripts/joint_offset_resultants.py
python3 scripts/joint_offset_resultants_validate.py
```

### Conceptual cross-review and next mathematical questions

A separate five-edge review checks every convex supporting column,
the signed endpoint inequality, complete sign partition, exact
negative-anchor uniqueness dependency, both final exception orbits,
and all 6,205 no-merge layer counts. It independently confirms that
width-thirteen core 593 occurs twice and that deduplication leaves
eight binary cores plus one base-27026 core. No mathematical or
coverage defect is found. A validation hash observed during the
final producer rewrite is refreshed by the subsequent complete
validation run; all final source bindings agree.

The root reviews the joint proof's rational-conic parameterization,
homogeneity, composite-ring elimination, homogeneous adjugate powers,
unit-norm restriction at five, and positive quadratic bounds. It
also reviews the exact binary prefix, core escape and reinjection
domains, inserted free carries, width accounting, and palindrome
gates. File integrity and regression testing remain separate from
these mathematical checks.

A separate read-only joint-resultant review checks all eight
factorizations, the explicit cubic projection factors and their
pairwise resultants, the common projective roots modulo 25, and the
complete coordinate cycle modulo five. Its final validator review
confirms that the fixed-degree Sylvester matrices justify the
interpolation bounds, the operator identities cover every offset,
and the controls come from the original joint recurrences. All 129
actually scanned prime orbits are replayed, including those that
exclude no additional target. No mathematical or coverage defect is
found. The root then reruns the frozen standalone validator and
confirms its passing report and unchanged five-file package hashes.

The new frontier is six-edge and longer suffixes, joint offsets at
least nine, and nonpalindromic actual trajectories of the core map
with reinjection. The convex/packed split gives a scalable next
experiment but does not classify every suffix length. The smaller
resultant gives one target list per offset, not one finite list for
all offsets. The exact binary interface admits more carries than
the frozen obstruction and still needs an invariant or an infinite
construction. No new ordinary family, decimal existence theorem,
or literature novelty is claimed in this continuation.

### Full regression and checkpoint integrity

The full standard-library suite passes **439 tests** in 43.482 seconds.
SHA-256 snapshots before and after execution agree for all **436 Python
files**. The exact invocation, complete output, timing, and tested-source
map are saved in `results/frontier_checkpoint_tests.log` and
`results/frontier_checkpoint_test_summary.json`.

The repository audit verifies **1,067 current source bindings** and
preserves all **704 non-overview bindings** from the previous sieve
checkpoint. Only `README.md` and this chronological log are revised
among the previously bound files. Python syntax, JSON and compressed
JSON parsing, local documentation links, English-script and control
character screening, twelve reconstructed formula hashes, and all
1,583,958 compressed seed digit lines pass their checks. The audit is
rerun after this final overview edit.

A separate packaging review checks the audit, test-source snapshots,
manifest coverage, and final independent rehash procedure. It identifies
one missing assembly gate: the four mathematical validation reports'
success statuses must be asserted before writing a verified checkpoint.
Those explicit assertions are added; all four current reports already
have the required successful statuses. This packaging correction changes
no theorem, certificate, or tested repository Python source.

`results/frontier_checkpoint_verification.json` binds the proof and
artifact maps, source snapshots, test summary, and audit. A separate
final pass rehashes every binding and screens the final checkpoint text.
These integrity checks supplement the independent arithmetic validators
and conceptual proof reviews; they do not replace them. The continuing
research goal remains active.

```bash
python3 -m unittest discover -s tests -v
python3 scripts/audit_frontier_checkpoint.py
```

## Primitive conics, six-edge support, and flexible-return obstructions

The frozen frontier manifest is independently rehashed at the start:
all 737 bindings agree, with manifest SHA-256
`9ba53290d8cd0243bb136b26055c046fcad92251ef6ee878e71df782b5f73454`.
The next checkpoint preserves its 735 non-overview bindings. This
continuation advances all-length arithmetic, six-edge enumeration,
joint offsets, and actual binary returns. It does not assert a new
ordinary family or a decimal existence theorem.

### Replace per-form normalization by an all-length theorem

The [primitive-conic proof](suffix-primitive-conics.md) begins with the
observation that every sampled canonical center row has gcd one. The
proof does not extrapolate those samples: the row transfer has
determinant 16, preserves an odd first and even second coordinate,
and is invertible modulo every odd prime. Its two primitive initial
rows therefore remain primitive at every length.

For the initial C triple, eliminate d using
`L=C1-4C0=5a-14c` and `M=C2-4C1=13a+66c`. The exact identities
`66L+14M=512a` and `-13L+5M=512c`, together with odd C values,
force `gcd(C0,C1,C2)=1` for every integer d. The numerator transfer
has determinant 64 and preserves oddness, extending the result to
every consecutive nonnegative-index triple. The six-entry C,D
normalization factor is consequently one at every suffix length.

The raw conic's first three coefficients have gcd 225, while the
mixed and constant terms are divisible by 225 using the row norm
identities. Its content is exactly 225, without a per-form gcd.
The all-length modulo-fifteen carry potential gives integer
`u=(d+e)/15`. Set `j=d+(2a+8c)/15`; then the remaining quadratic
reduces to `75F`, with `F=j^2-9ju+24u^2` and
`4F=(2j-9u)^2+15u^2`. The primitive constant is

```text
Z=19200F-800*16^k  for odd centers,
Z=19200F-200*16^k  for even centers.
```

It is always one modulo three and divisible by 25. For k>=2 its odd
part is 25 times the odd part of `3F-32*16^(k-2)` or
`3F-8*16^(k-2)`. The boundary cases retain the original formula.
F is positive definite, but Z can be negative because of its subtracted
length term. Passing these algebraic conditions does not prove that
an offset is a feasible carry word.

The independent validator checks the integer matrix and polynomial
identities, 645 implementation controls through length 64, and every
one of the 537,699 frozen five-edge band constants by complete ordered
digests. A separate read-only review confirms the unbounded induction,
normalization, residues, and homogeneous divisibility argument. Three
focused tests protect the zero-edge case, the old exceptional target,
and rejection of noncanonical row scalings.

### Six edges: exact extrema and compact Boolean fibres

The [six-edge package](suffix-six-support.md) covers
4,672,924,418,048 affine word/parity assignments. Its odd and even
rows have 42 and 38 independent bits. The nonpositive-norm bands are
`d=6262..10486` and `d=-1518..594`, each in steps of four.

Full two-dimensional multiplicities are unnecessary for acceptance
coverage. One bit per supported offset, grouped by d, gives exact
Boolean fibres: merging uses OR rather than integer addition.
Negative d increments are complemented by a bijection, and a row is
pruned only when its remaining d range cannot hit the target band.
The resulting support has 8,752,356 odd and 1,966,651 even forms.
Separate scalar packed products give exact band word totals
248,073,274,489 and 15,914,205,417. Individual form multiplicities
are deliberately not computed or claimed.

The useful additional reduction is exact conditional extrema. Keeping
only the minimum and maximum e at every reachable d is closed under
skip/take updates: each reported extremum is attained, while interior
holes remain possible. This uses two values per column rather than a
complete form table. All 74,674 odd and 33,754 even reachable columns
are retained. Their extrema sharpen the positive-leading norm base
bounds from 106009/15348 to **96963/14529**, using exact signed endpoint,
positive-value, and positive-derivative inequalities. The worst rows
are `(6258,-79218,68727)` and `(-1522,-33428,33667)`.

The independent support checker reverses the original signed variable
order and transposes the packing: x bits within y rows, instead of
y bits within x rows. Every reconstructed point is checked against
the certificate, and equal cardinality proves equality of the entire
10,719,007-point support. A separate signed scalar recurrence verifies
all 1,586 band counts and all 108,428 global extrema. The root reruns
this validator and reviews the exactness and norm-bound arguments.

Peak packed support is 7,724,200 and 1,434,536 bytes under the unchanged
32 MiB per-frontier payload cap. These are not total process-memory
bounds. The certificate is 2,252,048 compressed bytes and supplies a
streaming iterator. Four focused tests cover signs, repeated and zero
vectors, holes, empty support, and explicit cap failure.

Two proposed congruence shortcuts fail. The gcd of all increment
determinants is exactly 60, so the existing affine lattice is already
the full generated subgroup. In normalized coordinates, Boolean
residues fill every class modulo 2,4,8,16,32,64,128. Remaining-bit
tails do have stronger lattices, but no extra representation is needed
at this length. These finite residue probes do not rule out other
nonlinear restrictions. Integer-center targets and legal-digit checks
for six edges remain the next arithmetic task.

### Offset arithmetic distinguishes the bound from the coefficient

The [new offset proof](joint-offset-arithmetic.md) factors the fixed
discriminant as `-8151*1108464^2`. Projective isotropy forces ordinary
prime divisors of V to split in the quadratic field of discriminant
-8151. Exceptional primes require separate work: 3,7,19,3299 never
divide V because their unique projective zeros give a zero or nonsquare
conic norm, whereas the actual norm is `16^h`. Exact projective periods
also give `v11(V_h)=[3 divides h]` and `v13(V_h)=[7 divides h]`.
The initially explored 906,950-state cycle modulo 3299 is replaced
by the root-and-norm proof and is not a final dependency.

Complete joint C,D tables modulo 5,25,125 now record the locations,
not merely the counts, of their twenty simultaneous zeros. They give
`n+m=3 mod5`; `n=0 mod5, n+m=23 mod25`; and
`n=10 mod25, n+m=48 mod125`, respectively. Proven sufficient matrix
periods make these complete quotient proofs for every index pair.
For an integer center, C divides D, so the tables bound `v5(C)` by
one outside a single offset class modulo five, and by two outside a
smaller class modulo 25. This covers 24 of every 25 offset classes.

A uniform bound on `v5(V_h)` would be false. The identity
`M^5=1904I+305M` proves by binomial induction that the nonscalar
coefficient of `M^(5^e)` has exact five-adic order e. Both initial
zero classes h=2,3 modulo five have nonzero directional derivative.
Each therefore lifts uniquely at every level, proving exactly two
classes modulo `5^e` and unbounded valuations over integer offsets.
The first eight saved lift levels are controls; the induction proves
all levels. V and C are different quantities, and the two valuation
conclusions must not be conflated.

The conditional coefficient bounds reduce 470 old signed targets to
170 at offsets 9 through 12. Exactly 24 complete excluding orbits
with 256 states close all eight entire lines, without increasing the
odd-prime cutoff of 500 or the one-million-transition cap. Primality
is proved by complete factorizations of N-1 and order witnesses;
39 nonleaf certificates include the 69-bit factor
458487448269492360151. Factoring software only proposed the factors.

The old C-only scan at early offset 12 leaves target 125 under every
odd prime below 500. Its exact anchor at k=-7 is `(C,D)=(125,27650)`.
Invertibility of the recurrence modulo every odd modulus proves that
all complete C-only orbits must retain this target, so a larger prime
budget cannot help. A paired orbit modulo 125 has period 125 and no
simultaneous C,D zero. This eliminates the target and also follows
from the conditional valuation bound. Any additional joint acceptance
now needs `n,m>=3` and `|n-m|>=13`, plus the inherited modulo-three
conditions. Arbitrary offsets remain unresolved.

A separate read-only review checks the discriminant exceptions,
conditional coefficient bounds, all-level lifting induction and its
quadratic error term, root reflection, exact prime certificates, and
the negative-index sieve obstruction. It finds no mathematical defect.

### All compatible binary carries still admit finite-gap obstructions

The [flexible-return proof](binary-flexible-returns.md) retains all
thirteen free prefix carries and the free last recovery carry. A
complete return is the exact operation word
`PREF (L0 P1)^k L0 R1 Z0 F0`, with k waits and width growth `16+k`.
At inward width r, both possible central carries are retained at each
raw operation. This enlarges the actual-middle relation safely; no
converse realizability of a relaxed path is assumed.

Take the union of whole-return relations for the allowed gaps, so
the gap and every compatible carry may change on every return.
Complete four-way inward lifting and strongly connected components
give an empty recurrent core at width 10 for `{0}` and width 21 for
`{0,1}`. The latter final graph has four candidates and two transient
edges, so an edgelessness argument would be wrong. Weighted condensation
counts every transient component and every intercomponent return.
It yields supported bounds 29 and 469 once the middle is at least
20 and 42 bits, respectively.

Width growth alone initially gives uniform bounds 31 and 472. A
targeted root exploration then enumerates every middle through width
ten, both by the exact middle map and by direct full-integer reversal.
There are no zero-gap successes. The only one-gap successes have
width nine and middles 28,52,88,112. This complete finite lemma is
incorporated into the final certificate: the independent validator
checks all 2,047 inputs and 4,094 attempted visible words, without a
palindrome filter.

A zero-gap return must start at width at least eleven, so one return
already reaches the 20-bit threshold. For `{0,1}`, two returns reach
42 bits: width at least eleven suffices directly; otherwise the first
return is the width-nine, one-gap case, giving `9+17+16=42`. Thus the
final all-middle bounds are **30** zero-gap returns and **471** returns
with arbitrary zero/one choices. The earlier 31/472 derivation is
preserved as an intermediate result. Every infinite sequence of
completed returns must use gaps at least two infinitely often; every
472-return block would contain such a gap.

Independent validation uses full exterior blocks of width 7+r rather
than the producer's inward formulas, and reconstructs all edges,
phase cardinalities, components, ranks, and weighted bounds. The root
reviews the projection and transient arguments and reruns the validator
after the short-middle sharpening. Five focused tests include rejection
of altered edges, bounds, success lists, and incomplete cap results.
The positive controls are the known actual seeds 25205638 and 25171462.

The first `{0,1}` probe stopped at width 20 with one recurrent vertex;
it was incomplete. Computing the next four candidates closes width 21
under the unchanged 1,000-candidate cap. Broader gap sets `{1,2}` and
`{0,1,2,3,4}` exceed that cap at their next width-twelve layer and
remain explicit discovery observations. This does not exclude all
bounded-gap sets, prove gaps must be unbounded, or exclude infinite
waiting without another completed return.

### Next questions

The complete six-edge support is ready for arithmetic target reduction
and legal-digit reconstruction. The new primitive formula removes a
normalization step, but it does not automatically settle recurrence
targets. Larger joint offsets can use prime splitting, conditional
valuations, and paired orbits instead of an indiscriminate larger sieve.
The binary search must now accommodate infinitely many gaps at least
two, with an actual invariant or a further sound obstruction. No
ordinary family or decimal existence claim follows from the finite
support sets or relaxed return graphs.

### Regression, independent reruns, and preservation

All four new independent validators pass. The root reruns the complete
six-edge support validator, the joint arithmetic validator, and the
final flexible-return validator after its short-middle sharpening;
the primitive-conic validator also reconstructs every frozen band
constant. Their final source bindings match current file bytes.

The full suite passes **451 tests** in 43.474 seconds. All **451 Python
files** have identical SHA-256 snapshots before and after the run.
The exact command, output, timing, and source map are saved as
`results/extension_checkpoint_tests.log` and
`results/extension_checkpoint_test_summary.json`.

The repository audit passes **1,128 current source-binding checks** and
preserves all **735 non-overview bindings** from the frontier manifest.
It also checks Python syntax, JSON and compressed JSON, local links,
English-script/control/whitespace screening, twelve reconstructed
formula hashes, and the complete compressed ordinary seed. It is
rerun after this final overview edit. The final assembly explicitly
requires successful statuses from all four mathematical validators
and agreement between the tested and audited Python source maps.

`results/extension_checkpoint_verification.json` retains the inherited
proof and artifact maps and adds the four new packages. A separate
pass rehashes every final binding and screens the final artifact text.
File integrity and regression tests remain distinct from the proofs
and complete finite arithmetic certificates. The exploration goal
remains active.

```bash
python3 -m unittest discover -s tests -v
python3 scripts/audit_extension_checkpoint.py
```


## Six-edge completeness, joint five-adic centers, and arbitrary-gap carries

### Closing the complementary six-edge regions

The previous checkpoint left the exact six-edge support ready for
integer-center analysis. This continuation closes both regions and
combines them in [the six-edge classification](dyadic-six-suffixes.md).
The specified boundary and permitted first edge are unchanged; suffix
length six is fixed, while the base and hierarchy index are unrestricted.

The positive-leading norm region already had proved base bounds 96963
and 14529. The [numeric branch proof](dyadic-six-numeric.md) enumerates
every base equal to two modulo sixteen up to the larger bound, together
with every legal index given by the exact chain valuation. There are
8083 pairs, 48498 layers and 194573 states. The greatest encountered
index is six as a consequence of this finite base range, not as a chosen
cutoff. Exactly four positive-leading occurrences accept, all binary.
The same bounded domain contains four nonpositive acceptances; these
were controls for the separate arithmetic branch, not a bound on it.

For the 10719007 supported nonpositive forms, primitive normalization
makes the streamed arithmetic practical. Write `j=d+(2a+8c)/15=4r`
and `u=(d+e)/15`. The six-edge primitive constant is

```text
Z=25600*Q,
Q=12r^2-27ru+18u^2-A,
A=524288 for odd centers, A=131072 for even centers.
```

Since C is odd, only signed divisors of `25*oddpart(Q)` are needed.
The [conic reduction](suffix-six-conics.md) reads the compact support
fibres directly. The producer factors each form by exact trial division;
the independent implementation instead sieves the quadratic in u along
its modular roots. Its discriminant is `72A-135r^2`. The verifier also
reconstructs the original raw conic at every supported point, divides
its exact content 225, and checks the reduced constant. Neither complete
form multiplicities nor a decoded all-form Python table are required.

Together the reductions process 395516106 signed divisor incidences.
There are 607930 exact signed-anchor hits. The finite anchor window is
[-12,18]; it is not an assumed bound on the unknown index. The inherited
three-adic isometry makes each exact anchor the unique possible index
for that target over all integers. Negative anchors therefore exclude
all nonnegative hits. Every non-anchor target is excluded by a complete
modular orbit, so no index outside the anchor window is silently omitted.

The initial modulus list through 151 leaves 23 incidences representing
17 distinct column/target triples. Their resolution uses split primes
167 and 173, whose complete periods are 83 and 86. They remove 15 and
eight incidences, respectively. The 10000-transition orbit cap remains
unchanged, and all final orbits close. The two compiled implementations
agree on complete per-column exclusion counts and candidate rows, not
only on the grand total. Source files, compiler identity, flags, exact
integer bounds and independently recomputed input digests are saved.

The arithmetic leaves 2400 candidate forms at 739 distinct `(n,b)`
pairs. Their greatest base is 192066; 74 pairs lie beyond the positive
branch's range. Full digit reconstruction covers 4434 layers and 18001
states and finds the same eight accepted occurrences as the earlier
bounded audit. None of the 74 additional pairs accepts. The union of
the two domains contains 8157 distinct pairs. At every reconstructed
layer, edges equal states, proving by induction that retaining one path
per state loses no accepting history. The independent numeric validator
uses the original scalar digit columns and direct fixed-width integer
reversal.

Three of the six-edge binary occurrences duplicate five-edge cores
under a different loop/suffix decomposition. Deduplicating by
`(base,width,value)` gives twelve binary fixed-width cores and the two
known nonbinary cores at bases 27026 and 52866 through six edges.
The four additional binary values are 4465, 5041, 8561 and 9521, at their
saved widths. Leading zeros are essential. The 52866 core was already
known in the width-17 classification and still fails the existing outer
shell criterion. No new ordinary Lychrel family follows from this list.

### Replacing finite five-adic tables with an all-depth theorem

The [joint-center proof](joint-five-adic-centers.md) starts with a failed
naive approach: the normalized C,D Jacobian is singular modulo five.
Their six coefficient differences D-4C are divisible by five, however,
so the integral replacement `E=(D-4C)/5` removes that degeneracy.
After normalizing by `4^(n+m)`, the reductions are

```text
c(n,m)=4+2n+2m modulo five,
e(n,m)=4+n+2m modulo five.
```

The Jacobian determinant is two. The two normalized transfer matrices
satisfy `(Z-I)^2=0 modulo five`. A binomial fifth-power induction gives
`Z^(5^r)=I+5^r*(Z-I) modulo 5^(r+1)` for every r>=1. The vanishing mixed
coefficient makes the translation Jacobian constant at every residue.
This proves the unique lifting of a normalized root `(n*,m*)` in Z5,
including the inverse statement that simultaneous zeros modulo `5^r`
are exactly its root class.

Translating back to C,D needs different precisions: c must vanish
modulo `5^e`, while e(n,m) need only vanish modulo `5^(e-1)`.
The first Jacobian row then forces the sum to one more digit. Thus

```text
5^e divides C,D iff n=n* mod 5^(e-1) and n+m=s* mod 5^e,
v5(gcd(C,D))=min(v5(n-n*)+1,v5(n+m-s*)),
s*=n*+m*.
```

This proves exactly five common-zero classes modulo each `5^e`.
The older period square had side `2*5^e`, explaining its twenty zero
pairs at every depth. The earlier three finite tables are controls
for a now proved uniform statement.

The normalized offset `eta=m*-n*` lies in class three modulo five.
The frozen homogeneous resultant identity extends to normalized
five-adic coordinates with scale one. At the common root its two
eliminants have a common Q5 root; the projection cubic is a unit,
`J0(2,3)=3 modulo five`. Cancellation in an exact field equality proves
that eta is the terminal quadratic root. This does not cancel a nonunit
from a necessary integer divisibility. Normalized matrix powers extend
continuously to Z5; unnormalized expressions `4^x` for arbitrary
five-adic x are never used.

On a fixed terminal offset h the exact maximum common valuation is
`1+v5(h-eta)`; on an early offset it is `1+v5(h+eta)`. These maxima are
finite and attained by an explicit running-index congruence. Combining
them with the old resultant bound prime by prime proves **C divides
5V_h** for every integer center. On the other V-root branch all five
factors of V_h can be removed from this necessary bound. The proof
improves all offsets simultaneously; it makes no new complete offset
exclusion or actual integer-center existence claim.

The independent validator uses normalized 3-by-3 and 2-by-2 matrices,
while the producer uses quadratic-ring coordinate powers. It checks
12 root levels, all 300 base/lift candidates, and 66 exact attained
offset maxima. These finite controls supplement the all-depth proof.
The root and a separate read-only reviewer checked the inverse Hensel
argument, precision shift, Q5 resultant step, root-distance valuations,
and both offset directions. No mathematical or scope defect was found.

### Reducing arbitrary-gap binary returns to two prefix templates

The [new binary carry language](binary-return-carry-language.md) allows
every finite waiting gap and every compatible carry. Retaining only
three bits at each end of the actual middle gives 64 boundary states.
The waiting relation is closed under every finite number of repetitions
by exact reflexive transitive closure. This is a complete finite-star
calculation, not a bounded-gap sample.

The full return relation is `A x B`, with 24 possible sources, nine
targets and 216 edges. Their intersection has seven states. A shared
endpoint of two consecutive actual returns must belong to this
intersection, whenever the retained blocks are disjoint. Hence a return
with both a valid predecessor and successor has both endpoints in that
seven-state set.

Checking every labeled path between these endpoints forces the prefix
high carries to `0^7 1^10 h 1 0`, and the reset/recovery carries to `1100`.
Thirteen of the fourteen previously free choices are fixed. Only prefix
index 17 remains free. Complete subset orbits prove that h=0 requires
at least one wait, while h=1 permits every nonnegative gap in the
relaxation. The gap statements are existential over boundary paths at
each gap; they do not assert every endpoint pair works at each gap.
Both templates still have all 49 endpoint pairs after union over gaps.

No middle operation decreases width, and a completed return adds at
least sixteen bits. If initial width is at least six, the restriction
applies to returns 2 through N-1. For arbitrary initial width, returns
2 onward are representable, so the restriction applies to returns
3 through N-1. Every infinite completed-return sequence would therefore
follow the two-template language from its third return onward.
Palindrome avoidance is not needed for this necessary condition.

The independent implementation derives transitions by enlarged full
exterior addition, computes Warshall closure instead of breadth-first
reachability, and tests each forced carry by recomposing the macro
relation instead of using viability masks. It also verifies three actual
nonpalindromic single-return controls with gaps zero, one and two,
covering 78 integer additions. In particular, gap two actually occurs;
the relaxed graph alone is not its evidence.

A fixed-gap-two probe completes thirteen inward layers but would need
1168 candidates at width fourteen. The existing cap remains 1000, so
the result is explicitly incomplete and supplies no uniform bound.
The verifier reconstructs every completed graph and checks its ordered
hash, including inherited-edge projections and recurrent vertices.
Seven focused tests include altered carry masks, deleted waiting edges,
changed graph digests, and false bound or infinite-orbit claims.

The proof note also records unsuccessful intermediate directions:
a necessary recovery-output automaton did not shrink the recurrent
sets, an exact all-ones reset/recovery formula did not supply a proved
infinite reinjection family, and finite gap-growth profiles did not
prove an all-width lower bound. These failures motivate enforcing
actual middle consistency under the remaining two templates.

### Remaining research questions

The next suffix task is length seven or a reusable structure covering
arbitrarily many edges. The stronger joint divisor bound can guide
larger-offset analysis without claiming that all offsets are settled.
The binary task is actual reinjection under the two-template language,
including infinitely many gaps at least two. The existing ordinary
base-4073906 family remains valid; this continuation adds classification
and structural theorems, not a new ordinary family or decimal proof.


### Independent reruns, regression, and checkpoint preservation

All five new independent validators pass: the positive-leading numeric
branch, the nonpositive conic branch, their combined six-edge
classification, the joint five-adic theorem, and the binary carry
language. The root reruns the complete conic verifier after its source
freeze, including all 5529 distinct closed modular orbits and 3723235
states, as well as the combined raw-column reconstruction. The final
joint and binary validators are also rerun independently of their
producers. Every final validation binding matches current bytes.

The full suite passes **458 tests** in 43.800 seconds. SHA-256 snapshots
of all **464 Python files** match before and after the test run. The
**two C++ sources**, separately exercised by the complete arithmetic
producer and independent verifier, also remain unchanged during the
Python suite. The log and exact source maps are stored in
`results/resolution_checkpoint_tests.log` and
`results/resolution_checkpoint_test_summary.json`.

The repository audit passes **1232 current source-binding checks** and
preserves all **766 non-overview bindings** from the extension checkpoint.
It also screens both C++ sources, reconstructs both helper-input payload
digests, checks Python and JSON syntax, Markdown links, compressed seeds,
formula hashes, and English-script/control/whitespace constraints.
The old proofs, artifacts, implementation files and test evidence remain
frozen. Only README and this chronological overview are revised among
the older bound documents.

The audit is rerun after this final overview edit. The new manifest
`results/resolution_checkpoint_verification.json` preserves inherited
proof and artifact maps and adds all five proof documents and ten result
artifacts. Its assembly explicitly gates on success from every new
validator, a passing full suite, and agreement between tested, audited
and current source maps, including both C++ files. A separate final
pass rehashes every manifest binding and screens the final artifact
text. These integrity checks supplement the mathematical arguments;
they do not turn finite observations into infinite proofs. The continuing
research goal remains active.

```bash
python3 -m unittest discover -s tests -v
python3 scripts/audit_resolution_checkpoint.py
```


## Seven-edge lattices, joint prime obstructions, and actual reinjection

### All-length first-edge arithmetic and the seven-edge positive branch

The [positive seven-edge note](dyadic-seven-numeric.md) proves a new
lattice restriction for the prescribed first exit at every suffix length
k>=2. For an arbitrary remaining center row, pulling back across the
first edge gives `a=-3A+2C`, `c=-2A-4C`, and `d=2A+4C+4D`.
Thus `d+c=0 mod4`. The row transfer also preserves `2a-7c=0 mod60`,
starting from the canonical length-one rows. Together these imply
`j=d+(2a+8c)/15=0 mod4`. Substitution into the frozen primitive conic
formula gives

```text
r=j/4, u=(d+e)/15,
Z=25600*(12r^2-27ru+18u^2-A_k),
A_k=8*16^(k-2) odd, 2*16^(k-2) even.
```

The quadratic factor is one modulo three, hence never zero. This is
an all-length statement for the specified first-edge family, not an
assumption that arbitrary boundary words share the same lattice.

At seven edges, the exact odd/even affine expressions have 50 and 46
free bits and 353700 and 165660 reachable d columns. Independently
reconstructed attainable extrema give positive-leading norm base bounds
111488 and 101770. Three strict integer inequalities per column prove
that the chosen endpoint excludes every larger base; no sampled index
cutoff enters the argument. The chain theorem gives exactly 9289 legal
parameter pairs through the larger bound, with 65023 layers and 260176
states. The largest encountered hierarchy index is six.

Six positive-branch occurrences accept, all binary. Including the
nonpositive occurrences inside the same bounded domain gives fourteen
acceptances and nine binary cores absent from the cumulative six-edge
list: 9361, 12961, 26273, 33521, 17137, 35441, 20881, 39857, and 18289,
at their saved fixed widths. Leading zeros are retained. These are
certified fixed-width witnesses, not ordinary Lychrel seeds or a
complete seven-edge catalogue.

The first state merges occur at the terminal layer: binary n=0 has
62 incoming edges and 59 states, while n=1 has 61 edges and 58 states.
All preterminal layers retain unique histories. The existing raw
reconstruction checks each terminal incoming edge before deduplicating
its target, so every seven-edge history is still tested. A longer search
with a nonterminal merge must preserve its multiple histories or a
complete path language. Repeating the old blanket no-merges claim would
be incorrect.

The independent validator derives formal affine columns, uses reversed
signed skip/take extrema with exact word counts, checks every endpoint
inequality, and reconstructs all original digit frontiers and integer
witnesses. Both producer and validator were rerun after clarifying the
pullback order in the proof. The chronological first edge is the last
pullback of the center row.

A separate diagnostic of the already known base 4073906 gives hierarchy
limit zero and frontier sizes 4,4,0,0,0,0,0 in this first-edge family.
It does not accept here; the known family uses a different core path.
This is reproducible with `numeric_frontier(7,0,4073906)` in
`scripts/certify_dyadic_four_suffixes.py`. Likewise the repeating binary
block around value 9361 is a previously studied full numeric-state loop;
it does not supply a new accepting base.

### Complete nonpositive support without raising the packed-memory cap

The [seven-edge support proof](suffix-seven-support.md) handles the
4231 odd and 2115 even nonpositive d columns. The direct descending-x
and reversed-order algorithms exceed the unchanged 32 MiB frontier cap.
Coarse ordering alone completes the even case but not the odd case.
Even after prefix-lattice compression, the odd run fails at stage 48;
splitting its d band into two, four, and eight contiguous pieces fails
at that stage as well. All fourteen interval attempts and their first
over-cap payloads are recorded. Partial support is never certified.

The successful method retains the gcd spacing of each prefix's y
coordinates. Reducing that gcd expands occupied bits to their new
positions while leaving all inserted positions zero. Conditioning odd
original bits 2,8,10 gives eight disjoint assignment classes whose
remaining x and y increments are all even. Their supports can overlap,
so the canonical output is their bitwise union, not their summed sizes.

This computes exactly 167820093 odd and 37639011 even forms, totaling
205459104. The largest producer frontiers are 9990646 and 8183508 packed
bytes; canonical unions occupy 24457007 and 5535262 bytes. The independent
verifier instead uses the original signed increments in reverse order,
packs the other coordinate, and compares every bit by 64-by-64 matrix
transposition. Its peaks are 21293236 and 18946742 bytes. The cap applies
to each packed frontier or union separately; Python objects, simultaneous
old/new frontiers, expanded rows, scalar counts, and serialization are
additional process memory.

Independent one-dimensional recurrences also check every d-column word
count against the producer's carry-free packed polynomial product.
The support represents 62271583783478 words drawn from the full
1196268651020288 Boolean/parity assignments. Individual two-dimensional
form multiplicities are deliberately not saved.

For subsequent arithmetic, positive definiteness and exact fibre endpoints
give conservative absolute quadratic bounds 12430619410 odd and
2555071795 even. The corresponding trial-factor limits are 111492 and
50547. These complete supports are about nineteen times the six-edge
size. No all-form divisor stream was started in this package, and no
seven-edge nonpositive integer-center classification is claimed.

### Joint prime obstructions close offsets thirteen through sixteen

The [joint torus proof](joint-torus-annihilators.md) turns the inherited
determinant reduction into a uniform modular test. In the quadratic
algebra generated by `M^2+7M+16I=0`, both normalized powers `R^n` and
`R^m`, with R=M/4, have norm one. The common C,E zero, E=(D-4C)/5,
forces the n-coordinate onto the line

```text
9169v-36167u-20224=0.
```

Intersecting this line with `16u^2-7uv+v^2=1` gives exactly two points
at each of the twenty-five certified primes. The discriminant is
`-8151*2347264^2`. At each point the C row is nonzero; its kernel and
the m-coordinate norm leave at most two m points, hence at most four
joint algebraic pairs. Every denominator and nondegeneracy condition
is checked explicitly. Exceptional primes are not silently treated as
having empty solution sets.

A directly verified identity `R^L=I mod p` is necessary for each actual
power to satisfy its own Lth-power identity. If all algebraic pairs fail
one of these identities, p can never divide both C and D, for any n,m.
At an integer center C divides D, so every power of that prime may be
removed from every offset divisor bound. This is a uniform theorem,
not a numerical scan of insertion indices or a discrete-log estimate.

Sixteen of the twenty-five primes are excluded, including a 55-bit
factor. Weaker square and kernel-norm filters exclude only five, nine,
or ten, as documented in the proof. Exact group orders are unnecessary:
the algorithm only reduces a known annihilator when its smaller power
is directly verified. Recursive full Lucas certificates prove the
primality of every large factor; external factorization is not a
reproduction dependency.

Combining the new removals with C dividing 5V_h and the sharp five-adic
cap reduces the eight offset lines h=13,14,15,16 in both directions
from 118 signed targets to 31. Complete closed recurrence orbits remove
every target, using 18 excluding orbits and 246 states. The existing
prime bound below 500 and million-transition orbit cap are unchanged.
Controls through running index 32 cross-check the formulas; closed
full-state orbits establish the all-index exclusions.

Any additional acceptance on this joint backbone now requires n,m>=3
and |n-m|>=17, with n=0 or2 modulo three and numeral base=n modulo three.
These conditions do not classify the remaining quadrant or prove a new
ordinary family.

### Actual reinjection: a proved residue and a complete finite-center criterion

The [binary reinjection note](binary-reinjection-structure.md) separates
two proved structural statements from the stronger padding conjectures.
Fixed-width reversal satisfies `R_m(M)=(-1)^(m-1)*M modulo three`.
Propagating this identity through the last four prefix operations
`L1 F0 L1 P1` forces `M=2^m modulo three` at the waiting state,
regardless of the earlier prefix. Every actual waiting pair preserves
that condition. Every eventual reset is zero modulo three and is even
by the frozen endpoint theorem, hence is divisible by six. Both recovery
additions preserve divisibility by three. Thus every completed visible
return outputs a middle divisible by three, at any finite waiting gap.

A relaxed remainder is still insufficient: r=756 at width 14 meets the
necessary divisibility and endpoint conditions, recovers through 3780
to 6048 at width 15, and admits a prefix with carry 17 zero. This is a
formal remainder control, not an asserted actual reset source. The proof
note was clarified to preserve that distinction. Direct replay also
finds no actual width 13 reset source for that remainder.

The exact temporal state records twenty low carry bits, twenty high
carry bits, and the inserted high bits needed when a phase grows.
Each radial row satisfies both original digit equations at every
phase; its final temporal bit pair is free, since the object is a finite
prefix rather than a periodic trajectory. Once the two radial sides
meet, the remaining initial center has zero or one bit. Evolve it
through all twenty phases with the stored incoming carries and inserted
bits, requiring its outgoing carry to equal the other interface each
time. Its width grows to at most fifteen. Columnwise assembly proves
this finite-center test is both necessary and sufficient for a specified
finite middle to realize either prescribed prefix template.

The independent implementation enumerates temporal rows by phasewise
set composition and closes centers by single-bit addition. Its actual
experiments use full binary integers, ordinary reversal, and extracted
exterior blocks. The durable finite ranges contain 131071 initial
middles through width 16, 524287 three-zero-padded prefixes through
width 24, and 65532 last-four-only inputs through width 15. The first
range gives 2912 completed returns but only 62 distinct output middles;
their next attempts have 23 completions, all with carry 17 one. The
last-four-only range has 4184 completions. Every completed output in
these ranges has at least three zero-padding pairs, and every successful
padded prefix in the second range uses carry 17 one. These remain finite
observations.

Removing the first operation of the last-four route gives a sharp
counterexample: starting at phase 17 with middle 199/width 8, `F0 L1 P1`
reaches 811/width 10, resets with gap zero, and recovers to 540/width 12.
Its padding depth is only two. This disproves the corresponding
last-three claim, not the proposed last-four statement.

The exact carry-zero radial probe completes 72866 outgoing rows with
82320 edges and 218598 finite-center tests; none accepts. Completing
its last row discovers 100240 states, with 27374 still pending at the
100000-state budget. The 240-state overshoot is explicitly due to
checking the budget only after a complete successor row. The entire
completed portion is independently replayed. Pending rows prevent an
all-width emptiness theorem. Local dead-state pruning also failed to
close a separate discovery run at the same budget.

Root additionally compared the exact recognizer with full integer
prefixes for both templates and every middle through width 6: 254 checks
agreed. An initial attempt through width 10 was interrupted before
completion and supplies no larger exhaustive claim. The five meaningful
unit tests retain both positive templates, independent row/center
controls, the three-step counterexample, and rejection of altered
acceptance or an unsupported all-width claim.

### What this checkpoint leaves open

The seven-edge positive branch and exact nonpositive support are settled,
but the 205-million-form nonpositive arithmetic problem is not. The joint
prime obstruction method is reusable beyond the eight newly closed
lines; offset 17 and larger remain unclassified. For binary reinjection,
the next structural target is an all-width proof or counterexample for
the last-four padding statement, or a complete quotient of the temporal
carry graph that preserves finite-center consistency. Even if the free
prefix carry is eliminated, arbitrary waiting gaps still need control.
No new ordinary Lychrel family, decimal existence proof, or literature
novelty claim is made in this continuation.


### Regression, independent replay, and frozen checkpoint integrity

All four new independent validators pass: seven-edge positive arithmetic,
complete nonpositive support, uniform joint annihilators and offset lines,
and actual binary reinjection structure. Root reran the final support,
joint matrix, and binary full-integer/temporal validators. Positive-branch
producer and validator were also rerun after the proof's pullback-order
clarification. The independent raw-column checker confirms the separate
base-4073906 first-edge diagnostic.

The full suite passes **468 tests** in **64.020 seconds**. All **477
Python sources** have identical SHA-256 maps before and after the run;
the two frozen C++ sources also remain unchanged. Exact source maps and
the test output are retained in `results/lattice_checkpoint_test_summary.json`
and `results/lattice_checkpoint_tests.log`.

The audit checks **1314 current source bindings** and preserves all **801
non-overview bindings** from the resolution checkpoint. Its first final
pass caught two historical links and two associated reproduction commands
whose `width15` filenames had been accidentally spaced during overview
editing. All four names were restored before the final passing audit.
No frozen proof, implementation, artifact, or earlier test evidence changed.
Only README and this chronological overview are revised among old bindings.
The audit also reconstructs the old conic helper-input payloads rather
than treating their abstract keys as file paths.

The new manifest, `results/lattice_checkpoint_verification.json`, binds
91 proof documents and 251 result artifacts, together with all current
Python and C++ sources, configuration, overviews, test evidence, and the
repository audit. Its assembly requires successful statuses from every
new validator and equality of tested, audited, and current source maps.
Nested abstract graph hashes remain inside their bound certificates;
they are not mislabeled as file bindings in the manifest summary.
A separate final pass rehashes every manifest binding and screens the
final artifact text. The continuing exploration goal remains active.

```bash
python3 -m unittest discover -s tests -v
python3 scripts/audit_lattice_checkpoint.py
```

## Structural continuation: split columns, Galois characters, and binary guards

This continuation preserves the lattice checkpoint and all 829 of its
non-overview bindings. Only README and this chronological overview change
among its bound files. The preceding incomplete statements describe that
earlier checkpoint; new results below supersede only the specified subcases.

### All-index exclusion of the rationally split seven-edge columns

The new [split-index proof](suffix-split-index-bounds.md) first expresses the
canonical C numerator as a shifted Lucas term plus `64r*4^n`. The identities
`U_(2t)=U_t*V_t` and `U_(2t+1)=U_(t+1)^2-4U_t^2` give binary quadratic
forms with positive companion norms. When the discriminant is a rational
square, the form factors over the integers. The necessary nonzero divisor
bound on C bounds each integer factor, hence the positive norm, hence n.
This is an all-length k>=2 argument, with the central r=0 cases proved
separately. For nonsquare discriminants, the factor argument does not apply.

All 6,346 saved seven-edge columns are checked for square discriminant.
Exactly 25 odd and 23 even columns split. Their 1,400,796 supported forms
are all excluded at every base and hierarchy index. The largest derived
index bound is 47. Solving the center congruence on the actual support grid
reduces 1,834 direct interval positions to 102 grid positions, of which 88
are supported. Base and hierarchy conditions leave 52 arithmetic rows and
28 distinct (index,base) pairs, all rejected by complete digit reconstruction.
The independent validator uses the original hierarchy matrices, unsimplified
rational factor bounds, and base congruences; it preserves all six terminal
merged incoming edges in the two binary cases. The remaining 204,058,308
forms are not classified. No broad divisor stream or imposed index cutoff
was used.

### An exact density theorem for a uniform prime filter

The [joint character proof](joint-galois-characters.md) extracts two fixed
algebraic quantities alpha and beta in `K=Q(sqrt(-8151))` from the existing
conic/line intersection. A common zero requires a split prime in K and one
conjugate branch where alpha and beta are both squares. Their rational norm
classes are 2110 and 136306. A norm argument followed by the positivity
obstruction in an imaginary quadratic field proves independence of all four
classes alpha,alpha',beta,beta'. Adjoining their square roots gives a
degree-32 Galois extension with group `(C2)^4 semidirect C2`.

Of its sixteen split sign states, seven pass and nine fail the matching-branch
condition; all sixteen nonsplit states fail. Chebotarev therefore proves
exact natural prime density 25/32 for this sufficient filter. The alpha-only
filter has density 5/8. This is not a sampled density and is not the density
of all forbidden primes. The existing stronger generator test excludes
sixteen of the saved twenty-five large primes, while this filter excludes
nine. The small control cap remains p<500; no new offset is closed.

A failed approach was seeking a complete table using only rational residue
characters. Every such character cell contains both outcomes. More strongly,
the identity and paired alpha-sign flip have the same abelianization but
opposite test outcomes. In the compositum with any cyclotomic field, both
extend compatibly with its identity. Chebotarev gives infinitely many primes
p=1 mod N of each outcome for every fixed N. Thus no fixed modulus completely
classifies this exact filter. The validator reconstructs the field in the
original u-polynomial basis and checks all 32 group elements, 1024 products,
32768 associativity triples, 14 conjugacy classes, and the norm identities.
A separate conceptual review confirms the density and noncongruence arguments.

### Three zero pairs force the formerly free prefix carry

The [zero-guard proof](binary-zero-guard-prefix.md) covers every finite W,
including the empty word: a middle `000 W 000` that succeeds through original
phase 16 necessarily has high carry one at phase 17. The first seven phases
force the word shape `1 H 01`; its complement is a symmetrically padded odd
word. Complement conjugacy turns F1 into F0 and L1 into Z0, with domains
preserved. An elementary endpoint invariant reduces a hypothetical carry-zero
case to `F0 F0 append0 F0 Z0 F0 Z0 L1` on an input with at least one endpoint
one. The final L1 is a domain test, not an asserted conjugacy of output values.

The reduced exact temporal graph retains all sixteen free-overflow choices.
Its 44 first-row states close at 285 states and 359 edges. All 855 empty or
one-bit center checks reject, as do all sixteen eligible width-one cases.
The graph has self-loops; exact center rejection, rather than acyclicity,
proves the finite-word obstruction. Input 2 at width 6 accepts when the
endpoint hypothesis is removed, checking that the recognizer can accept.
The actual prefix input 44 at width 11 proves that two zero pairs are
insufficient. The independent validator reconstructs all graph rows and 2047
full-integer guarded prefixes. It and a separate conceptual reviewer agree.
This resolves the guarded-prefix question without increasing the old incomplete
twenty-phase graph budget or assuming the two previously necessary templates.

### All-width padding for the first four waiting counts

The [short-wait proof](binary-short-wait-padding.md) considers
`L1 F0 L1 P1 (L0 P1)^g L0 R1 Z0 F0` from any finite input. For each
g=0,1,2,3, every successful output is `000 W 000`. The initial three radial
rows flag any output boundary violation. Every flagged path must terminate
in an exact empty or one-bit center; complete closure rejects all centers.
Inputs of widths zero through five are separately enumerated with whole
binary integers and exterior blocks. The nonvacuous short case 17/width5
at gap1 gives zero/width10.

The unpruned gap0 and gap1 graphs close at 1658 and 14274 states. Raw gap2
and gap3 discovery exceeded 100000 and proved nothing. Exact immediate-leaf
pruning now retains only states with an outgoing edge or accepting center.
Each discarded target is fully reconstructed and proved dead. The four
retained graphs have 349, 2150, 12308, and 56211 states; complete raw outgoing
counts are 2630, 23810, 214626, and 1393100. The resource cap now counts
retained nondead states, not all discovered targets. This change is explicit:
it permits more raw targets to be checked, uses an 8192-entry bounded row
cache, and does not purport to bound process memory. An early prototype
cached every dead leaf; the final implementation does not keep a global
dead-state set. Independent replay recomputes every omitted target and
all its centers. Whole-integer controls and deliberate certificate corruption
tests check the implementation and validator.

The two binary theorems combine: after any completed return with at most
three waits, the next prefix, if successful, has carry17=1. They do not
prove the same conclusion after arbitrary waits, nor infinite actual returns.

### The next exact-language problem and failed shorter closures

Let I be the image of the last four prefix phases, W the waiting map,
E(M)=`1 M 0`, and K0 the known normalized infinite-wait cycle. A proposed
invariant is `E^*(I union W(I) union W^2(I) union W^3(I) union K0)` together
with `E^3(all waiting middles)`. If W^4(I) were proved included in this union,
the established E commutation would make it forward invariant, and the four
short-wait padding theorems would extend to every finite wait.

The first three shorter closures fail, with output counterexamples 163/width8,
106586/width17, and 1801454/width21. The fourth passes all 429 distinct outputs
from initial input widths 2 through 18. These are bounded observations only.
Trying only maximum E normalization was an invalid membership shortcut;
the corrected experiment tries each removable padding count zero through two.
The probe and its exact scope are saved in
`scripts/explore_binary_waiting_language.py` and
`results/binary_waiting_language_probe.json`.

An exact inclusion proof would require output-labelled temporal automata
with explicit growing-center terminal words, followed by a complete subset
product. That construction remains unimplemented. The four-phase candidate
is a concrete next structural problem, not a claim that bounded agreement
implies an infinite orbit. No new ordinary Lychrel family, decimal existence
proof, or literature novelty is asserted in this continuation.

Additional unsuccessful reductions were checked before the exact padding
certificate. The residue condition `M=2^m mod3` alone is insufficient:
waiting middle 37/width6 completes after one wait with 120/width9 and only
two zero pairs. Even adding leading bits 11 is insufficient: 55/width6
completes without waiting with 108/width8 and only one zero pair. These are
arithmetic compatibility controls and include a recovery palindrome; they
are not counterexamples to nonpalindromic Lychrel statements. The exact
last-four image condition therefore cannot simply be dropped.

Before dead-leaf pruning, the gap2 search had 100004 discovered states,
93888 expanded states, and 6116 pending; gap3 had 100002 discovered,
59574 expanded, and 40428 pending. Splitting gap2 by the four initial
F-overflow choices closed three partitions, but the (first overflow one,
final overflow zero) partition still reached 100016 discovered states
with 4475 pending. Thus that partitioning did not recover a complete proof
under the old raw-state cap. These preliminary resource observations are
recorded as failed approaches; the new complete certificates provide the
actual all-width evidence.

### Regression and the guard checkpoint

All four new independent validators pass, and root reran each final validator.
The binary short-padding producer and validator were rerun after the K0
wording correction, so their hashes bind the reviewed proof text. The full
suite passes **483 tests** in **64.210 seconds**. All **495 Python sources**
and both C++ sources have identical before/after SHA-256 maps. The test runner,
raw output, and summary are saved as `scripts/run_guard_tests.py`,
`results/guard_checkpoint_tests.log`, and
`results/guard_checkpoint_test_summary.json`.

The new audit checks 1,374 current hash bindings and preserves all 829
non-overview lattice bindings. A preliminary audit overlapped the running
test log and caught its unfinished progress line as trailing whitespace;
the final audit is run only after the log is complete. No frozen evidence
is rewritten. The final manifest binds 95 proof documents and 264 artifacts,
plus current implementation, configuration, overviews, tests, and audit.
Assembly is gated on validator success and equality of tested, audited,
and current source hashes. A separate final pass rehashes every binding and
screens the final artifacts. This remains a progress checkpoint for the
active exploration goal.

```sh
python3 scripts/run_guard_tests.py
python3 scripts/audit_guard_checkpoint.py
python3 scripts/assemble_guard_checkpoint.py
```

## Exact output languages, stronger bounds, and a failed closure conjecture

The previous goal turn made verified progress: it produced four new proof
packages and the guard checkpoint. At the start of this continuation, every
one of that manifest's 866 bindings was independently rehashed. The current
work preserves its 864 non-overview bindings; README and this chronological
overview are the only previously bound files revised.

### A complete output language exposes the missing waiting behavior

The immediate target was the conditional four-phase invariant from the
short-wait note. Rather than extending input brute force, the new
[output-language construction](binary-output-language.md) encodes a binary
word by inward bit pairs followed by an explicit empty/zero/one center symbol.
For one operation, the product of the input automaton with its low carry,
high carry, and buffered inserted digit gives an exact output NFA. An input
center can produce a two-bit output center, which requires a pair followed
by an explicit empty terminator; dropping this suffix would change the
language. Column reassembly proves necessity and sufficiency at every width.

Determinization and exact language-preserving reduction after the four phases
`L1 F0 L1 P1` give DFAs of 5, 47, 107, 429 states. Product sizes are 6, 30, 142, 435;
reachable nonempty subset counts are 5, 47, 1179, 3293. Independent NFA/DFA
equivalence checks traverse all continuations over the seven-symbol alphabet,
including malformed terminal sequences, and verify minimality independently.
The 429-state DFA recognizes the exact image I for all finite input widths.
It includes input 1/width 1 mapping to 5/width 3, not just the earlier sampled
input widths starting at two.

The direct repeated-image strategy then hits a real representation limit.
The first waiting L0 produces 85836 reachable subsets and 6895 reduced states;
the next P1 has 17669 NFA states and reaches the unchanged 100000-subset cap.
Its incomplete status is independently reproduced. A separate NFA-only
composition with dead-language trimming and bisimulation reaches 15714 states
after two waits and 23358 after the next L0, then exceeds the 100000 product
cap at the following P1. Excluding E^3 outputs after completed waits is sound
by the frozen padding commutation, but the filtered implementation also hits
that cap. Both diagnostic runs are reproducible in
`scripts/explore_binary_nfa_composition.py`; their exact stage counts and
incomplete flags are saved in `results/binary_nfa_composition_probe.json`.
No larger cap or unsupported inclusion conclusion is introduced.

The successful alternative fixes the proposed output word and checks its
possible preimages directly. For W^j(I), the word's output width n determines
the unique possible original width n-2-j. Each temporal row retains every
input pair and carry but requires its final output pair to match the word.
At the center, the entire growing output center must match. The result is
an exact finite membership decision, without a guessed preimage-width limit.

This found a counterexample beyond the earlier input-width 18 controls:

```text
input 2068541/width 21 -> I-middle 5029793/width 23
four waits -> 120842372/width 27.
```

The output has exactly two E pairs. Removing zero, one, or two gives
120842372/27, 26866754/25, 5044769/23. Every one of the twelve queries for
membership in I,W(I),W^2(I),W^3(I) rejects. Two queries retain open radial
paths all the way to the input center: 224 final states for the once-stripped
W^2(I) query and 26 for the twice-stripped I query. All 448+52 exact centers
reject. Thus empty open frontiers alone would not establish this counterexample.
The other ten frontiers empty earlier. Two positive queries check the actual
source and the one-bit source. The certificate records all 14 query closures,
5425 input-labelled edges, and every final center outcome.

The normalized four-wait output is not K0, and E^3 membership is impossible.
Hence the previously proposed inclusion W^4(I) subset L is false. The witness
does not disprove finite-reset padding: after five waits it enters the exact
normalized two-cycle 12448819/24,5043233/23. Whole binary integer arithmetic
verifies W(A)=E(B),W(B)=A; the frozen W/E identity with equivalent domains
then proves indefinite waiting. The failure is an omitted infinite-wait basin.
No claim is made that the last-four source is reachable through the earlier
sixteen prefix phases, or that this cycle architecture is new.

The bounded output-image probe now covers original input widths 1..24 by
enumerating 26560 distinct I words at widths 3..26, not every original input.
It checks 3719 distinct four-wait outputs, counted separately by width. It
finds one other failure, from I-middle 20117921/width 25 to 483390596/width 29;
that example also enters a proved infinite wait. These finite counts are
separate from the all-width image automaton and exact single-word counterexample
certificate. They give no classification of wider images or all waiting basins.
The original frozen conjecture and its 429-output control remain unchanged as
a historical record. The next invariant must include additional cycle families
and their preimages, or focus directly on finite-reset sources.

### Sharper finite return bounds from guards and component-specific costs

The [guarded-return proof](binary-guarded-return-bounds.md) uses only already
proved three-zero output padding and retains all compatible high carries.
Every boundary after the first short-gap completed return is guarded. Restrict
the first three inward boundary pairs to 00, then lift recurrent parent edges
using the frozen flexible-return relation. The final zero-gap graph closes
at inward width 9; the {0,1} graph closes at width 21. Both stay under the
existing 1000-candidate limit and the previous width ceilings.

A second improvement keeps a separate deep path budget for each parent SCC.
Every edge at the next inward layer projects to an internal edge of one
parent cyclic component, so a child path cannot mix parent labels. The cost
of a parent cyclic component is the largest child path budget over only its
own children. Condensation dynamic programming adds these costs and one for
each intercomponent edge. The terminal graph is acyclic, supplying the base
case. This includes finite transients instead of equating an empty recurrent
core with zero path length.

On the unchanged unrestricted graphs, this recurrence gives supported bounds
21 and 68 instead of 29 and 469. The guarded graphs give 8 and 55. The frozen
initial-width lemma supplies the one-return and two-return allowances needed
to reach sufficient disjoint-boundary widths. Final all-middle bounds are
therefore **9 zero-gap returns** and **57 returns with gaps in {0,1}**.
These are upper bounds, not claimed attained maxima. Every 58-return block
must contain a gap at least 2; unbounded gaps are not proved necessary.

Independent verification reconstructs every restricted edge set using full
exterior arithmetic, verifies SCCs by forward/reverse reachability, and
recomputes parent labels and costs using an incoming-edge recurrence. Six
tests include altered transitions, guard lifts, parent labels and understated
costs, plus a deliberately capped incomplete case. Broader guard probes for
{0,1,2} and {0,1,2,3} still hit the unchanged candidate cap; no broader
exclusion is asserted.

### Both torus square conditions give density 213/256

The [square-lift theorem](joint-torus-square-lifts.md) uses the second matrix
coordinate, which was previously required only to have norm one. Because
R=S^2 with det(S)=1, both actual coordinates R^n,R^m must be squares in the
norm-one group. At a good prime, the candidate matrices have nonzero
trace(Y)+2. For these candidates, that trace quantity being a square is
equivalent to the square-root property: `(Y+I)/sqrt(trace(Y)+2)` is an explicit
norm-one square root. Both possible signs of the m candidate must be retained.

Writing eta^2=beta and T=-7c0-2c1, the two m trace quantities are
mu+=2+T/eta and mu-=2-T/eta, with product 15*c0^2/beta. Their character product
is therefore (15/p). If this is negative, one sign necessarily passes; if it
is positive, both share the same status. Treating these conditions as new
independent quadratic characters would miscount.

The exact extension first adjoins square roots of alpha,alpha',beta,beta',15.
Norms and the imaginary-quadratic positive-rational obstruction prove those
five classes independent. Relative norms then prove mu and mu' independent
even over that entire field: neither one nor their product can become square
after adjoining the earlier radicals. The final degree is 256 over Q. Its
two C4 actions share the reflection given by the sign of sqrt(15); treating
them as independent dihedral groups would incorrectly double the degree.

There are 43 passing and 213 rejecting group elements. Chebotarev gives exact
natural rejection density **213/256**, improving 25/32 by 13/256, for this
specific sufficient filter. It does not classify all forbidden primes.
The derived exceptional prime 8573 comes from the exact c0 norm; recursive
certificates prove it via 2143. Only the frozen 84 small and 25 large prime
controls are reused. The new filter rejects 10 of the latter, while the
stronger generator test rejects 16. No new offset, modular orbit, base range,
or integer rectangle is searched.

The independent polynomial-basis validator checks the norm obstructions,
all 65536 group products, 46 conjugacy classes, 132 split branches, 152 signed
m matrices, and 147 explicit matrix square roots. Root and a separate
split-column researcher reviewed the relative norms, shared reflection,
exceptional-prime units, and Frobenius predicate; neither found a defect.

### A proved dead end for unshifted rational Lucas factors

The [odd-multiplier obstruction](suffix-odd-multiplier-obstruction.md) began
with a promising nonsplit cubic factorization. It supplies a real integer-factor
growth bound on an index residue class. However, all ten seven-edge nonsplit
columns where it applies have r divisible by 3 and tripled Lucas index, hence
C divisible by 3. The necessary target Q is 1 modulo 3, so these progressions
were already impossible. Their 353578 supported forms are not new all-index
exclusions.

The negative result extends to an entire family. A valuation argument forces
every rational root of the unshifted odd-multiplication polynomial to have a
dyadic denominator 2^h, with ell*h<=2k-2 or 2k-3. A Chebyshev bound restricts
the numerator. Denominators 2 and 4 always give a split quadratic; for k<=8,
any larger denominator forces ell=3 and the redundant modulo-three case.
Thus all odd multipliers ell>=3 are covered by a proof-derived finite
enumeration, not an arbitrary multiplier cap. At seven edges there are 44
root records: 34 split and 10 redundant cubic. For the first unshifted
odd-center doubling substitution t=2s, the quartic factors rationally only
when the original column splits.

At length 9, ell=5,h=3 first permits four nonsplit algebraic possibilities.
Their support and digit feasibility are unclassified. Shifted substitutions,
higher-degree factors, and other recurrence methods remain open. The unresolved
seven-edge form count stays **204058308**. Four tests and independent binomial
polynomial expansion, original recurrence arithmetic, rational-factor checks,
and frozen support counts verify this package. The negative result prevents
spending a large scan on a route already made redundant by existing arithmetic.

### Regression and the language checkpoint

All four independent mathematical validators pass, and root reran each final
validator. The complete suite passes **500 tests** in **67.444 seconds**
(69.843 seconds of runner wall time). The before/after SHA-256 maps agree for
all **514 Python sources** and both C++ sources. The latter were previously
exercised by the conic producer and independent validator; this regression
does not claim to rerun those native computations. The runner, raw output,
and summary are `scripts/run_language_tests.py`,
`results/language_checkpoint_tests.log`, and
`results/language_checkpoint_test_summary.json`.

The language audit is run after the test log is complete. It checks 1,435
current hash bindings and preserves all 864 non-overview guard bindings.
Both bounded probes, including the failed NFA representation experiment,
are included with their source hashes. Final assembly binds 99 proof
documents and 278 artifacts, plus implementation, configuration, overviews,
regression, and audit. Validator success and equality of tested, audited,
and current source maps gate assembly. A separate final pass rehashes every
manifest binding and screens the final artifact text. The ongoing Lychrel
research goal remains active; this is a progress checkpoint.

```sh
python3 scripts/run_language_tests.py
python3 scripts/audit_language_checkpoint.py
python3 scripts/assemble_language_checkpoint.py
```

## Backward languages settle arbitrary finite-wait padding

The preceding goal turn was verified progress: its language checkpoint
recorded the exact image language, the failed four-phase closure, sharper
return bounds, a stronger prime filter, and a negative factor theorem.
At the start of this continuation, all 903 manifest bindings were rehashed
independently. This work preserves the 901 non-overview bindings. Only
README and this chronological overview are revised among those bound files.

### Start from the failure event rather than the whole forward image

The main remaining binary question was whether every finite waiting count
after the last-four image I ends with three zero guards when reset/recovery
succeeds. The failed forward closure was contaminated by genuine infinite
waits, while direct forward determinization hit the unchanged state cap.
The [new backward construction](binary-backward-padding.md) begins instead
with the exact language U of outputs lacking three disjoint zero pairs.
It includes every word of width less than six, even an all-zero word.

For each partial middle operation, a transducer reads input pairs while
following a DFA on the corresponding output pairs. The exact center emits
zero, one, or two bits; the two-bit case consumes a pair and the explicit
empty-center terminator. Both carry interfaces and the inserted high digit
are retained. Column reassembly proves exact necessity and sufficiency,
including partial-operation domains and every finite width.

Write W=L0 P1 and S=L0 R1 Z0 F0 in execution order. Reverse composition
first computes B0=Pre_S(U), then B_(j+1)=Pre_W(B_j). The reduced bad-source
languages have 28, 111, and 251 states at j=0,1,2. **B3 is empty.** The
largest product NFA has 723 states, the largest subset collection 513,
and the largest reduced DFA 382. Both resource caps stay at 100000.

Consequently every defined W^3 S on an arbitrary finite middle gives
three zero guards. Every longer successful path has such a final segment,
so no arbitrary-gap fixed-point assumption is needed. The cases g=0,1,2
are handled by exact intersections of B0,B1,B2 with the frozen 429-state
image I. Their complete products have 15,17,18 states and no acceptance.
This proves three zero guards after every finite wait from I, and hence
after every completed visible width-seven return with all free carries
retained. The next successful prefix has carry 17 one by the frozen
zero-guard theorem. In the previously established infinite-return tail
template, the remaining h ambiguity is therefore removed.

The universal threshold is sharp. Middle 173 at width eight completes two
waits and recovery with 540 at width twelve, only two zero guards. Middle
73 at width seven completes three waits and recovery to zero at width
twelve, proving nonvacuity. An attempted shortcut through one E pair is
false: middle 30 at width five is E-padded but recovers to 24 at width seven,
with only two zero guards. The successful proof retains the final waiting
constraints as well as the reset domain. It does not assume palindrome
avoidance or exclude infinitely many completed returns.

Independent validation reconstructs every preimage NFA using the high
output digit rather than the producer's inward-carry enumeration, proves
complete NFA/DFA equivalence, checks all three products, and replays the
control paths as full ordinary binary integers. Seven tests include both
low carries, all supported operations, empty centers, a changed language,
a false acceptance in the final empty DFA, and an omitted product edge.

### Universal absorption gives quantitative guard growth

An independent forward argument found a simpler universal fact: three
successful waits force a leading-one/trailing-zero pair E. A bounded scan
suggested the fact, but the [absorption proof](binary-waiting-absorption.md)
uses a complete six-phase carry graph. Requiring a final low one gives
eight first-row roots, sixteen reachable states, eight distinct successor
edges (ten with input labels), and 48 rejected finite centers. Widths zero
and one are handled separately. Two waits do not suffice, as the exact
path 33/6 -> 83/7 -> 199/8 shows.

Frozen domain-preserving commutation W(E(M))=E(W(M)) lets the argument
iterate. If p(M) is the number of E pairs, then every defined g-wait path
satisfies p(W^g(M))>=p(M)+floor(g/3). In particular indefinite waiting
forces unbounded E padding, but the residual middle width is not bounded
by this estimate and eventual periodicity does not follow.

Combining this absorption bound with the independent final-three-waits
theorem gives a stronger reset result. For g=3q+r>=3, remove the E pairs
gained in the first 3(q-1) waits, commute them through r more waits, and
apply the final three-wait recovery theorem. Every defined W^g S(M) has
at least p(M)+q+2 zero guards. Thus every completed visible return has
at least **max(3,floor(g/3)+2)** guards. These are guaranteed lower bounds,
not asserted sharp depths or evidence that arbitrary repeated returns exist.

Another plausible image invariant fails exactly: W^3(all) is not contained
in E(W(all)). Source 65/7 gives 163/8,383/9,1018/10, and the last word is
E(253/8). All possible one-wait predecessors of 253/8 have width seven;
complete checking of those 128 words finds none. The absorption induction
uses arbitrary residual inputs instead of assuming this false image closure.

The independent checker imports no producer arithmetic. It enumerates
all 64 inward high-carry vectors per input pair, reconstructs every
transition and center, and uses ordinary full-integer additions for all
8191 inputs of widths zero through twelve. It checks 16947 successful wait
prefixes and 608 finite reset controls with at least three waits. Four
tests include missing transitions, omitted roots, and altered centers.
The exact graph and induction establish the universal statements; the
finite controls audit their implementation.

### A complete reusable target for all normalized waiting two-cycles

The [waiting-attractor language](binary-waiting-attractor.md) translates
the frozen four-column core-return equations into the same folded encoding.
Adding the leading one to the core aligns its previously staggered input
pairs. Both center parities require explicit treatment: an odd core gives
an empty middle center, while an even core supplies one unpaired digit.
This yields an exact language for normalized M satisfying W^2(M)=E(M).

The 128-state, 170-edge core graph gives a 130-state NFA, 90 reachable
subsets, and a minimal 48-state partial DFA (49 including the sink).
Every accepted middle waits forever by E commutation. All E-padded
representatives form a regular target T, and W(T) is contained in T.
This does not classify longer normalized cycles, aperiodic infinite waits,
or the union of all backward basins.

Two seven-pair loops from the same accepting-center state allow independent
choices. With H0=0011001 and H1=1100001, every literal word

```text
1 H_a1 ... H_ar 0 (1010000)^r 1
```

satisfies W^2(M)=E(M). Different choices give at least 2^r distinct normalized
two-cycles with a member of width 14r+3. Distinct odd-width members cannot
be opposite phases of the same two-cycle because one wait changes width
parity. This is an all-parameter proof via exact DFA loops, not sampled
cycle counting. It explains structurally why a finite exceptional-cycle
list is inadequate, while providing a finite automaton that captures every
two-cycle at once. Both phases of the previous closure counterexample and
all nine previously classified cycles are included.

The independent validator rebuilds the original column equations without
package imports, checks full NFA/DFA equivalence and all 1176 state-pair
distinctions including sink, and replays 8191 small inputs, 264 branching
controls, and 852 full-integer four-step controls. Four tests pass. The
construction is a new repository representation and extracted family of
an inherited core language; no literature novelty or new ordinary Lychrel
existence claim is made.

### A discriminant-field obstruction to shifted scalar factorizations

The arithmetic line followed the explicitly open shifted substitution
route from the last checkpoint. The [new obstruction](suffix-shifted-factor-obstruction.md)
works at every suffix length, every positive multiplier ell, and every
fixed integer shift delta. Normalize Lucas coordinates by
lambda=(1+sqrt(-15))/4, with lambda^m=(v+sqrt(-15)*z)/2 and
v^2+15z^2=4. The target w has 4-15w^2=4*Delta/L^2, so it retains the
original column discriminant square class.

Write lambda^delta=(A+sqrt(-15)*B)/2. The shifted target is
2w=A*b+B*a for the ell-multiplied coordinates. A never vanishes; B
vanishes only at delta=0. Otherwise lambda would be a root of unity,
contradicting its rational nonintegral trace 1/2.

For odd multipliers in the U scalar coordinate, elimination gives
F=P(z)^2-w*A*P(z)+w^2-B^2, whose auxiliary discriminant is
B^2*(4-15w^2). For even U multipliers and all companion-coordinate
multipliers, the corresponding eliminant has auxiliary discriminant
A^2*(4-15w^2). Completing the square embeds Q(sqrt(Delta)) in every
root field whenever the multiplying shift coordinate is nonzero.
The tower law therefore makes **every irreducible rational factor even
degree** for nonsplit columns. This rules out linear factors without
any shift, multiplier, base, or index scan.

The odd-U zero-shift exception is necessary: the frozen length-nine
quintic has rational root 1/8 in a nonsplit column. Higher even-degree
factors remain possible, as do other-coordinate homogeneous factorizations.
No new seven-edge form is excluded; 204058308 forms remain unresolved.
An initial approach tried to divide by a companion polynomial and prove
it nonzero. The undivided square identity removes that unnecessary
assumption and covers vanishing companion values automatically.

Independent verification checks six formal multivariate identities,
binomial reconstruction of nine multiplier families, nine positive and
negative shift controls, 486 exact normalized-index additions, six
undivided eliminants, 36 auxiliary discriminants, split positive controls,
and the essential nonsplit exception. Four malformed controls are rejected.
Root reviewed the conic normalization, nonvanishing argument, both
eliminants, field-degree implication, and scope; no defect was found.

### Regression and the padding checkpoint

All four mathematical validators pass, and root reran every final
validator. The full suite passes **515 tests** in **67.408 seconds**
(69.886 seconds of runner wall time). All **531 Python sources** and
both C++ sources have identical before/after SHA-256 maps. The native
sources retain their earlier conic validation; this run exercises the
Python regression suite. Its runner and evidence are
`scripts/run_padding_tests.py`, `results/padding_checkpoint_tests.log`,
and `results/padding_checkpoint_test_summary.json`.

The final audit runs only after the test log is complete. It checks
1,508 current source bindings and preserves all 901 non-overview
language-checkpoint bindings. It also records a byte snapshot of every
inventoried input file, excluding only its own report and the eventual
checkpoint output. Assembly rehashes that snapshot as well as comparing
tested and audited source maps, so a previously passing but stale audit
cannot bless a changed proof or artifact.

The new manifest binds 103 proof documents and 290 artifacts, plus
implementation, configuration, overviews, tests, and audit. A separate
final pass replays the old/current source checks, independently rehashes
all manifest bindings, and screens the final artifact text. This remains
a progress checkpoint for the active research goal, without a new
ordinary Lychrel existence claim or a classification of infinite returns.

```sh
python3 scripts/run_padding_tests.py
python3 scripts/audit_padding_checkpoint.py
python3 scripts/assemble_padding_checkpoint.py
python3 scripts/audit_padding_checkpoint.py --check-only
```

## Inverse languages, uniform waiting rate, and nonbinary exit structure

This continuation preserves every one of the 934 non-overview bindings
of the frozen padding checkpoint. It adds four proof packages. The goal
remains exploration in other bases with reusable rigorous structures;
chat language is Chinese and repository text remains English.

### Nonbinary first-exit languages and an all-base boundary obstruction

The [plateau inverse-language note](plateau-backward-languages.md) starts
from the actual compressed last-digit-one map P_b=Z_1 F_0. It uses the
3b-symbol alphabet of opposite pair sums plus explicit finite centers.
This quotient is exact because a reverse/add column depends only on an
opposite sum and its carry. Inversion retains both boundary carries and,
for a growing row, the pending high output digit. The final center joins
the two carries. Every fixed finite first-exit language is therefore
regular without a width bound.

A universal six-state intermediate language recognizes F_0^{-1}(U),
where U is the next Z_1 exit event. Its four nontrivial residual carry
sets are derived explicitly, including the extra central digit
(b-1)/2 in odd bases. Inverting nongrowing Z_1 then needs at most
5*2*2+1=21 NFA states in every base. We do not generalize the observed
minimal DFA sizes 10 and 17 beyond the saved bases without a proof.

The explicit ambiguity family has pair sums
`floor(b/2)-1,(b-1)^r` and center either 0 or ceil(b/2). Both inputs
complete P_b and agree on r+1 actual outer digit pairs. Their following
exit decisions are opposite, with parity reversing the two outcomes.
The derivation tracks the single central carry through every critical
inner column. This disproves a fixed-boundary decision rule for these
unrestricted inputs in every b>=3. It leaves stronger history-restricted
invariants and the particular base-1634 seed open.

Independent checking covers 36 complete NFA/DFA stage equivalences,
16,458 literal arithmetic inputs, 22 first-exit witnesses, and 40 pairs
from the counterfamily. Another agent reviewed the symbolic residual
sets, all centers, the base-independent state count, and the family at
b=3 and depth zero. Five focused tests pass, including malformed
acceptance, odd-center, and family-outcome controls.

The saved diagnostic reaches the unchanged 20,000-state cap at delay
5 in bases 3,4,10,26, delay 6 in base 6, and delay 4 in base 14. All
preceding completed exit languages are nonempty. No claim about later
emptiness or perpetual continuation follows. The committed certificates
retain three completed delays in seven small bases and one in base
1634. The `021` trajectory itself was not extended.

### A finite invariant proves the uniform binary half-rate

The [half-rate proof](binary-waiting-half-rate.md) resolves the stronger
padding-rate question left open at the previous checkpoint. Let
J=W^2(all finite middles), let N be the normalized endpoint-one language,
and set K=N\J. The exact J and K automata have 425 and 427 states.
Two complete empty products, of only three and five states, prove

    N intersection W^-1(N) is disjoint from J,
    N intersection W^-1(E(W^-1(K))) is disjoint from J.

Thus every source of a normalized pattern `(1,0)^r,0` belongs to K,
and an actual absorption sequence cannot contain `0,0,(1,0)^r,0`.
A shortest counterexample to the half-rate bound would have odd length
2k+1, total absorption k-1, and exactly that forbidden pattern. Bounds
on its shorter prefixes and suffixes force each successive `(1,0)`
pair. This proves, simultaneously for all widths and waiting counts,

    p(W^g(M)) >= p(M)+floor((g-1)/2), g>=1.

The normalized width is at most its initial width m0 plus two, or plus
one at odd times. There are at most 2^(m0+1) possible endpoint-one words
in this range. Deterministic normalization and domain commutation imply
that every infinite wait is eventually normalized-periodic, while a
finite run has at most that many successful loops. The new exact fate
procedure terminates without an empirical step cap. Its exponential
worst-case cost remains a practical limitation. Eventual periods are
even; period two is not asserted to be exhaustive.

The tempting `(1,0,0)` exclusion is false: `143/8 ->65/7 ->163/8 ->383/9`.
Direct nine-wait inversion and direct closure of the forbidden-pattern
language both reach their old 100,000-state caps. The proof instead
uses a finite invariant superset, not larger numerical searches.
All these routes and the failed earlier forward-image inclusion remain
recorded. Independent validation reconstructs every forward/backward
language, its complement and prefix, and both empty products. It also
checks 8,191 inputs, 16,947 raw prefixes, and complete waiting fates.
Root reviewed the shortest-counterexample and finite-state arguments.

### Exact recovery images sharpen return bounds

The [recovery image package](binary-recovery-image.md) computes
J=S(all finite middles) for S=L0 R1 Z0 F0. Its exact finite-center DFA
has 448 states. Necessary image-prefix membership reduces the previous
three-guard return graphs without increasing their radii or budgets.
The supported path bounds become six at radius nine and 49 at radius
21. The frozen initial-width lemma adds one or two unrestricted returns,
giving all-width bounds seven and 51 for waiting sets `{0}` and `{0,1}`.

Fixed-width reversal modulo three proves every recovery output is a
multiple of three. The three zero guards make completed-return outputs
multiples of 24. An independent complete language/residue product has
871 states and checks 384 accepting centers. The width-ten middle 72
shows that divisibility by 24 and three guards do not replace exact
image membership: its entire radius-five prefix has no completion in J.

The broader sets `{0,1,2}` and `{0,1,2,3}` still exceed the unchanged
1,000-admitted-candidate cap at 1,125 and 1,004 candidates. Additional
carry-17 enforcement does not further reduce the successful bounds;
full-prefix-domain inversion hits its old automaton cap. None of these
incomplete probes is promoted to an infinite-return exclusion.
Independent verification checks all reached graph edges, center-aware
image equivalence and minimality, parent-specific path costs, and the
initial-width allowance. Eight focused tests pass. Root reviewed the
modular parity argument, pruning implication, and finite-path constants.

### Direct dyadic center forms cannot split in nonsplit columns

The [direct-form theorem](suffix-dyadic-form-irreducibility.md) repairs
an important potential shortcut: scalar eliminants contain a reflected
residual, so their factors need not divide the actual center numerator.
The new homogeneous form is proved to equal exactly a dyadic multiple
of C_n on every legal canonical phase.

A slope Mobius substitution gives T^h=c in the biquadratic field
F=Q(sqrt(-15),sqrt(D)), where D>0 is nonsquare and h=ell/2. The relative
norm of c is minus lambda^(-2delta), a nonsquare in Q(sqrt(-15)). Both
c and -c are consequently nonsquares in F. Repeated relative norms
force every quadratic extension when ell is a power of two. The real
slope root contains sqrt(D), so degree descent gives rational degree
exactly ell. The actual homogeneous form is irreducible for all suffix
lengths, all fixed integer shifts, and every ell=2^a with a>=1.

A genuine nonsplit multiplier-six quadratic-times-quartic factorization
shows why the dyadic restriction matters. That control lies in an
already-forbidden mod-three progression. No additional seven-edge form
is excluded; 204,058,308 remain unresolved. Independent binomial and
Lucas calculations check 56 forms and norm/trace identities, 446 Lucas
values, 132 legal original-C evaluations, and five companion norms.
Root reviewed exact proportionality, the c and -c norm obstruction,
the repeated extension argument, and real-field degree descent.

### Integration and remaining directions

The strongest new binary result bounds normalized waiting width, which
makes individual waiting fates decidable and isolates longer normalized
cycles as a concrete remaining question. Completed returns with arbitrary
gaps still need a compatible reinjection argument. In nonbinary bases,
exact first-exit languages offer the same style of forbidden-pattern
search, while the universal boundary family rules out the simplest
fixed-window shortcut. Useful non-dyadic arithmetic factorizations also
remain open. No new ordinary Lychrel family or decimal proof is claimed.

The new integration files use the `inverse` prefix. Full regression binds
all Python and C++ source bytes before and after the run; the audit follows
the completed test log, preserves the frozen checkpoint, and snapshots
all input bytes. Assembly rejects a stale passing audit. Final independent
rehashing verifies every resulting manifest binding.

    python3 scripts/run_inverse_tests.py
    python3 scripts/audit_inverse_checkpoint.py
    python3 scripts/assemble_inverse_checkpoint.py
    python3 scripts/audit_inverse_checkpoint.py --check-only

The final full suite passes **531 tests** in **69.070 seconds**. All
**548 Python sources** and both C++ sources have unchanged before/after
hash maps. The native sources retain their earlier separate validation.
An initial integration run passed its mathematical tests but was rejected
by the byte-stability gate when the new audit registry was corrected;
the final run occurred after those changes and passed the gate. The
registry correction supplied one certificate path and recognized the
existing `sources_sha256` convention; it changed no mathematical result.

## Uniform plateau bounds, waiting cycles, and all-even factorization

### All-width plateau termination in bases three and five

The [boundary termination proof](plateau-boundary-termination.md) gives
uniform bounds for the physical compressed map P_b=Z_1 F_0. Every input,
with its fixed width and leading zeros retained, has at most 17 successful
continuations in base three and at most 14 in base five. An attempted
continuation after that must exit the last-digit-one plateau. This is not
termination of the raw core map or ordinary reverse-and-add.

The first attempted route computed full forward images on the exact
radial-sum quotient. Even though the first minimized images in bases
three, four, and five have only 37,178,67 states, their second images
hit the unchanged 20,000 subset-state cap. Bases six, ten, and fourteen
hit it at the first image. The reproducible diagnostic is saved in
`results/plateau_forward_image_probe.json`. No uncomputed stage is treated
as empty or nonempty.

A smaller necessary F_0 image-prefix automaton provides enough predecessor
information to finish two bases. Its pending high digit retains growth
alignment; its two interior carries are deliberately independent. The
boundary relation includes every actual transition and may include extra
ones. Source width at least 2r, hence image width at least 2r+1, is essential.
The proof records these inequalities instead of silently completing an
unobserved finite center.

Cyclic SCC refinement becomes empty at radius five in base three and
radius three in base five. Parent-specific condensation costs give at
most 16 and 13 further steps for sufficiently wide image words. One
initial continuation gives 17 and 14 for arbitrary sufficiently wide inputs.
The remaining widths cover 3,670 radial classes. Independent literal-column
replay checks all 33,430 original integers, including leading-zero words
and the empty input. The maximum short runs are seven and six, so the
uniform bounds follow. They are not asserted sharp.

Other selected bases remain incomplete at the same 1,000-candidate cap:
bases 4,6,7,8,10,14,26 stop at radii 15,4,6,7,3,3,2 with admitted frontier
sizes 1128,1398,1071,1232,2410,7196,2366. No infinite trajectory or finite
bound is inferred for these batches. Eight focused tests include deletion
of an edge, corruption of a prefix candidate, an understated bound, an
insufficient width threshold, a wrong short-input histogram, and a forged
completion of a capped base. A separate conceptual review confirmed the
carry relaxation, width alignment, SCC recursion, and zero-width case.

### No primitive binary waiting period six

The [waiting-period proof](binary-waiting-periods.md) uses the uniform
half-rate theorem to constrain every normalized cycle of minimum width m
to widths m,m+1,m+2. Each step absorbs either zero or one padding pair.
First-return width excursions have absorption words 01 or 00(10)^r11.
The checksum counts exactly (2^(n-2)-(-1)^n)/3 endpoint-one candidates
at width n. Every odd phase has width m+1, so a primitive period is at most
2(2^(m-1)+(-1)^m)/3.

A complete six-core-step carry graph has 56,445 states and 62,743 edges.
Its product with the two-step return language has 56,841 states and 64,439
edges. Full carry subsets and both finite-center cases prove the all-width
inclusion F^6(X)=E^3(X) implies F^2(X)=E(X); the converse follows by padding
commutation. Every one of the 31 short inputs outside the graph's width
range is checked directly. Independent backward edge reconstruction,
32 arithmetic witnesses, 511 controls, and 480 graph-membership checks
complete validation. Primitive normalized period six is excluded.

Together with the frozen period-four exclusion and even-period parity,
any unclassified longer primitive period is at least eight. The earlier
finite-width census implies minimum width at least 13. A fixed-width map
T_q=E^-1 W^2 has a nontrivial cycle exactly when normalized waiting has a
period greater than two. It is neither globally monotone nor idempotent;
explicit counterexamples and the exact domains are recorded. The universal
period-two theorem remains open. No numerical trajectory cap was enlarged.

### Complete factorization criterion for every even direct form

The [even-factor proof](suffix-even-factor-classification.md) extends the
dyadic obstruction to an exact criterion. For positive nonsquare column
discriminant, even multiplier ell=2h, and any fixed integer shift delta,
the actual center form is reducible over Q exactly when some odd prime p
divides both h and delta and the odd multiplication polynomial satisfies
P_p(q)=w for a rational q.

The relative norm makes c and -c nonsquares in the root field. An elementary
prime-binomial factor argument and repeated norms reduce all remaining
factorizations to an odd p-th power. A split-prime 2-adic valuation forces
p to divide delta. Two commuting Galois involutions then force the odd
root into a rational scalar conic coordinate. This proves both necessity
and sufficiency, for all shifts and multipliers rather than a sampled range.

The denominator bound requires q=a/2^j with j>=3 in a nonsplit column,
and pj<=2k-2 in the odd case or 2k-3 in the even case. Through k=8 this
forces p=3. All resulting progressions are already forbidden modulo three.
Thus rational factorization of an even direct form supplies no further
classification at these lengths. The unresolved seven-edge count stays
204,058,308.

At arbitrary lengths the factorization yields integer factors and a
proved index bound. At k=9 the quintic root q=1/8 gives
7205*2^(J/5-3)<=16051*B when the canonical center magnitude is at most B.
This does not classify its support or prove digit feasibility. Validation
checks 21 direct polynomial factorizations, 21 field powers, 106 original
C_n values, 1,792 additional integer-bound controls, 64 binary lift levels,
and three corruptions. Root separately reviewed degree descent, the norm
tower, rational-root descent, denominator constraints, and the index bound.

### Long waiting gaps force the next prefix to succeed

The [reinjection proof](binary-long-gap-reinjection.md) first identifies a
necessary image invariant that is stronger than endpoint normalization.
Every P1 output has endpoint-one normalization, and the exact P1 image
is closed under both adding and removing E padding. Its seven-state DFA
has a start-state E self-loop. Every such output permits the next L0;
thus a waiting phase reached through the visible prefix cannot take the
first-carry-failure branch.

The compact exact inclusion P1 W^3 S(U) subset Z^4(U) supplies four zero
guards after three final waits and recovery. Eleven backward inversions
end in the empty language, with reduced sizes
6,8,14,32,51,127,165,375,617,1029,EMPTY. The largest subset construction has
1,155 states, well below the unchanged 100,000-state cap. Finite centers
and operation domains are retained. An unrestricted three-wait source
with only three output guards demonstrates why the P1 condition matters.

The half-rate theorem, together with closure of the P1 image under
normalization, now proves

    z(W^g S(M)) >= p(M)+max(4,floor(g/2)+2), g>=3.

For g=0,1,2 the frozen completed-return result still supplies three
guards. Ten zero guards suffice for all twenty visible prefix operations:
the complete radius-ten relaxed boundary propagation allows both central
carry choices at every phase and finds no domain violation. Nine guards
can fail at phase 18, even in the exact 448-state recovery image. Combining
these two facts proves that every completed return with g>=16 necessarily
completes the next prefix. The next waiting phase either resets and
recovers or waits forever, with arithmetic continued past any palindrome.
This does not prove an infinite sequence of completed nonpalindromic returns.

Removing all output zero guards leaves width at most the full input
middle width plus 13, independent of the finite waiting count. It is not
a bound relative to the previous zero-stripped core width; it therefore
does not by itself provide a finite-state model for repeated returns.
Root checked the normalization closure, the split at g=3, the all-center
boundary relaxation, automatic recovery after a reset, and this distinction
between the two notions of input width.

Failed routes are also recorded: endpoint-one reset sources have the same
zero-padding-closed recovery image as the unrestricted 448-state language;
a modulo-three restricted forward image hits its original subset cap;
a five-wait padding inversion is much larger; and a stronger six-guard
attempt reaches the old cap. None is used as an unproved premise of the
compact P1 argument. A proposed input-zero-padding equivariance also
fails numerically and is not assumed.

### Integration protocol for this checkpoint

The new integration files use the `plateau` prefix. The previous inverse
checkpoint and all 968 non-overview bindings remain frozen. Source bytes
are fixed before regression. After the test log closes, the audit checks
source bindings, English-script/control/whitespace consistency, local
links, JSON syntax, historical artifacts, and a complete file snapshot.
Assembly rehashes every audited input and rejects an added or removed
input file as well as changed bytes. The overarching exploration goal
remains active.

    python3 scripts/run_plateau_tests.py
    python3 scripts/audit_plateau_checkpoint.py
    python3 scripts/assemble_plateau_checkpoint.py
    python3 scripts/audit_plateau_checkpoint.py --check-only

The final full suite passes **552 tests** in **68.504 seconds**. All
**566 Python sources** and both C++ sources have unchanged before/after
hash maps. The complete runner wall time is 71.378 seconds. The native
sources retain their earlier separate arithmetic validation. The new
long-gap validator checks all eleven inverse equivalences, 574 labeled
whole-exterior boundary transitions, and 146 literal arithmetic controls;
all eleven focused corruption and contract tests pass. Final assembly
also requires all four independent mathematical validators to report
success while preserving the 968 frozen non-overview bindings.

## All-width core termination in bases three and five

The [core-descent proof](odd-core-descent.md) resolves the immediate next
question from the preceding checkpoint: what happens after a last-digit-one
plateau exits? In both bases every orbit of the specified partial core map
terminates, at every finite initial width and without a period bound. From
initial width n, there are at most 11(n+1) successful maps in base three and
13(n+1) in base five. These upper bounds are not asserted sharp. A domain
failure of this core map does not terminate ordinary reverse-and-add.

### An exact complement-coordinate inverse compiler

Writing c=b^n-1-w turns the raw core map into prepend-zero, Z_1, L_0.
The first sum is c+bR_n(c)+1; the second must overflow, and its leading
carry is removed. The compiler uses actual outside-in digit pairs with
explicit empty and one-digit centers. Prepending zero requires a pending
high digit; its two center cases are checked separately. Known input
last digits are fused into the initial Z_1 pair, preserving exactness while
avoiding irrelevant start branches. Complement Q padding is exactly the
image of original E padding under digitwise complementation.

The independent checker solves source sums backward from output digits,
reconstructs the complete carry NFA, and proves equivalence with every
saved minimized DFA. It verifies subset counts as well as language
acceptance. Whole integer core arithmetic supplies 13,376 additional
membership controls. Every unrestricted quantifier comes from the exact
finite-center transducers, not those bounded controls.

### Plateau bounds improve to nine and eight

The exact forward-image attempt from the previous checkpoint had already
computed small first plateau-image DFAs: 37 and 67 states in bases three
and five. The new proof needs only a containing language. Two independently
reconstructed inverse stages show that no actual plateau output lies in
the complement of the saved language.

Intersect its radial prefix condition with the earlier actual-digit F_0
prefix condition. Retain transient boundary vertices through the
penultimate radius. At radius four in base three, the complete graph has
577 vertices, 965 edges, and one singleton cyclic component. Its three
admitted radius-five cyclic lifts have no edges, so the singleton self
edge is unrealizable. Removing it leaves longest path eight. In base
five, the corresponding graph has 80 vertices, 152 edges, and longest path
seven; its five radius-three cyclic lifts have no edges.

One initial continuation gives all-width bounds nine and eight, after the
33,430 short original inputs are replayed. The 1,000-candidate cap is
unchanged. Retaining transient paths together with the stronger output
condition gives the improvement; simply increasing recurrent refinement
radii was unnecessary.

### Short suffix languages force enough absorption

At the first absorbing step after a ternary plateau, at least three pairs
are removed when k=0; at least five when k>=1; and at least six when k>=3.
Here k counts successful plateau continuations before the exit to digit
two. Since k<=9, every defined exit-through-absorption block strictly
reduces width and has at most eleven maps.

In base five, a two-to-three-to-absorption block removes at least three
pairs, and an exit suffix preceded by two plateau continuations removes
at least five. Long plateaus k=7,8 need a sharper distinction: an output
with exactly five pairs and normalized last digit one has empty preimage
under the source itinerary 1,1,2,3. Therefore a direct return to digit one
must remove at least six pairs. If the first absorbing output instead
ends in two or three, one additional short block supplies strict descent.
A digit-four output fails on its next attempt.

The complementary endpoint lemma is also useful beyond these two bases:
for every odd b>=3, a defined map from a normalized image ending in
q=(b+1)/2 removes at least two E pairs. The carry proof handles width one,
width two, and the empty-center obstruction explicitly. Complete inverse
languages independently verify the base-three and base-five instances.

Every completed quinary block decreases width and has at most thirteen
maps. Normalized images are nonempty, so only finitely many such blocks
can occur. The final incomplete block has at most ten or twelve successful
maps. Accounting for the first unrestricted map gives the linear bounds.
The validator also checks every plateau-length branch in this descent
calculation, including the extra quinary steps and the exact-five exception.

### Counterexamples and incomplete routes

The immediate-failure shortcut is false: ternary 61279 at width 11 returns
to digit one at 7/3 after two maps; quinary 79171/8 returns to 491/5 after
three. The padding-invariant scalar J also moves in both directions on
valid endpoint/checksum candidates. Explicit values and traces are in the
proof and validation record.

Using the older, looser plateau bounds and asking for an independently
strong absorption estimate at every length reached the unchanged caps:
a ternary head-alignment frontier had 20,005 states, and a quinary subset
construction stopped at 20,000 subsets from 18,541 NFA states. Composing
alignment into the NFA or imposing a weak intermediate radial history
condition did not fix those larger attempts. The saved diagnostic replays
the two direct cap failures. Their incomplete languages are not treated
as empty. The completed argument instead uses shorter suffixes and a
branch-specific exact-padding language; its largest reduced inverse has
430 states.

### Verification and preservation

The new certificate has 75 complete language checks, 13,376 integer core
membership controls, 33,430 short plateau inputs, and 29,372 complete small
core lifetimes. All finite lifetimes terminate, with longest observed
run eight in both stated control ranges. These observations are separate
from the all-width proof. Eight focused tests reject altered centers,
source restrictions, boundary edges, width thresholds, guard counts,
lifetime constants, and an ordinary-termination claim.

The new integration prefix is `descent`. All 1003 non-overview bindings of
the preceding plateau checkpoint are preserved. The source-byte regression
precedes the fresh audit, and assembly rejects any changed input byte or
changed input inventory. The overarching Lychrel exploration goal remains
active. The next mathematical question is whether the complement compiler
and width-descent method extend to other bases, especially small even bases
with a different absorption carry rule.

    python3 scripts/certify_odd_core_descent.py
    python3 scripts/validate_odd_core_descent.py
    python3 scripts/probe_odd_core_descent.py
    python3 scripts/run_descent_tests.py
    python3 scripts/audit_descent_checkpoint.py
    python3 scripts/assemble_descent_checkpoint.py

The final full regression passes **560 tests** in **68.502 seconds**.
All **574 Python sources** and both C++ sources have unchanged before/after
hash maps; complete runner wall time is 71.403 seconds. The native sources
retain their prior separate arithmetic validation. The final byte audit
and independent manifest rehash follow this completed test log.

## Even-base absorption and stationary plateau buffers

The next investigation separates two mechanisms that the odd-base descent
had combined: whether a plateau has a uniform duration bound, and whether
a plateau exit can participate in a normalized cycle. The new results are
in [stationary-plateau-buffers.md](stationary-plateau-buffers.md) and
[even-core-absorption.md](even-core-absorption.md). All important carry
equations, center cases, counterexamples, and proof limitations are there.

### Unbounded finite durations, with explicit robust radial prefixes

Adding the exact necessary first-image radial language did not resolve the
quaternary boundary refinement: radius 14 retained 185 cyclic vertices,
and radius 15 again exceeded the existing 1000-candidate budget. A search
through exact radial sum classes instead exposed repeated `2,1,4` prefixes
in the longest small quaternary examples. Tracking the transformed prefix
suggested an invariant buffer, which was then proved independently of any
width limit or unknown center.

The simultaneous Z1/F0 carry transducer retains four carry bits and one
pending high output digit. A complete graph on the periodic input `214`
has twelve states and twelve edges. Every edge with a wrong output sum
ends at a vertex unable to read the next input sum. Thus K input pairs
force K-1 output pairs. The initial pair sum two forces the first addition
to fit, even with an arbitrary center. Induction gives at least K actual
continuations. In particular the width-(6k+1) word `(001)^k 2 (312)^k`
completes at least 3k maps for every positive k.

The general transducer search completes every stationary-ray graph in
bases 3 through 36: 1323 states and 1283 edges in total. Exactly eight
bases have recurrent states: 4,10,12,16,18,22,28,34. Their selected loops
all pass the same one-pair-loss robustness check; their full phase graphs
have 268 states and 268 edges. Every positive base therefore admits
arbitrarily long finite plateaus, including with any fixed required
predecessor depth. This is not an infinite trajectory of a single finite
integer, and the decimal instance is not a decimal Lychrel proof.

The remaining bases in that finite range have no stationary radial ray
in this specific relation. That all-depth local exclusion leaves open
time-periodic or changing rays and other long-plateau mechanisms. The
observed positivity of every tested base congruent to four modulo six
is not promoted to an all-base theorem.

Independent controls check all 10,773 quaternary boundary splits and
centers at K=1..6, plus 78,438 canonical boundary/center controls across
the eight bases. Actual seed paths are replayed for their entire proved
duration. Early lifetimes for the displayed quaternary family are
12,19,26,33,39,46,53,59: the tempting `7k+5` fit fails at k=5. The proof
uses only the uniform lower bound 3k, not an extrapolated lifetime.

### Exact image information excludes all quaternary normalized cycles

In even bases, absorption at last digit q=b/2 requires high carry zero,
whereas the odd-base lemma required carry one. Actual core images can
absorb only one pair, so the odd two-pair minimum fails. The new six-edge
carry table proves a different all-even-base obstruction: for source last
digit b/2, exactly two absorbed pairs cannot leave normalized last digit
one. The proof checks
both a remaining pair and a one-digit finite center, including b=2.
The source restriction is necessary: in base four, the arbitrary raw input
44 at width four ends in zero and maps to 1 at width one after removing
two pairs. Normalized core images have positive last digit and are not
subject to this exception.

For base four, invert an arbitrary absorbing output along chronological
source digits 1,2. The reduced preimage languages have 21 and 121 states.
Its next L0 inverse is empty. Every complement core image belongs to
J=L0(U), and J is closed under stripping complement padding Q. Therefore
no normalized image can follow 1,2 and then absorb. Endpoint restrictions
alone would be insufficient: the saved 29/3 counterexample does precisely
that but is not in the image language.

A surviving image at digit one must consequently stay at one forever:
exit to two cannot absorb, and a defined nonabsorbing step reaches digit
three and then fails. A surviving image at digit two must absorb and
strictly decrease width until it reaches one. Hence no normalized cycle
of any width or period exists in base four. An infinite aperiodic plateau
remains open; this conclusion does not require a uniform plateau bound.
The new buffer theorem shows why such a bound would in fact be false.

Base six has actual images following 1,2,3 and then absorbing one pair;
the quaternary obstruction does not transfer. A longer unrestricted
base-six inverse attempt reached the old head cap and is recorded as
incomplete, not empty. Its finite counterexample already precludes the
proposed exclusion.

### Verification and next questions

The two new packages preserve all 1019 non-overview bindings of the frozen
`descent` checkpoint. Independent language equivalences retain every
finite center, and complete graph checks retain every legal edge. Focused
mutation tests reject incomplete graphs, altered carry equations, false
zero-loss buffers, and claims of infinite survival or ordinary termination.
Integration uses the new `even_core` prefix; the overarching exploration
goal remains active.

The next structural questions are whether the stationary buffers admit
an all-base arithmetic classification, whether a time-periodic buffer can
serve base six, and whether quaternary center dynamics forces eventual
exit for each finite word despite the unbounded duration across widths.
A nonperiodic infinite plateau would need a separate all-time argument.

```sh
python3 scripts/certify_stationary_plateau_buffers.py
python3 scripts/validate_stationary_plateau_buffers.py
python3 scripts/certify_even_core_absorption.py
python3 scripts/validate_even_core_absorption.py
python3 scripts/run_even_core_tests.py
python3 scripts/audit_even_core_checkpoint.py
python3 scripts/assemble_even_core_checkpoint.py
```

The final full regression passes **578 tests** in **68.373 seconds**
(71.300 seconds runner wall time). All **585 Python sources** and both
C++ sources retain identical before/after byte hashes. The final byte
audit and independent manifest rehash use this completed test log.

## Radial buffers: an infinite base family, temporal phases, and finite fronts

This continuation preserves all 1040 non-overview bindings of the frozen
`even_core` checkpoint. The three new proof packages extend that work
without altering its sources, certificates, or mathematical claims.
Important intermediate derivations and independent reconstruction
procedures are in [the base-family proof](stationary-base-family.md),
[the temporal-buffer proof](temporal-plateau-buffers.md), and
[the quaternary-front proof](quaternary-buffer-fronts.md).

### From a finite base census to a symbolic infinite progression

The observed progression b=4 modulo six now has a proof. Set b=6n+4.
Within the exact five-coordinate carry relation, impose e=1-c and use
the scalar x=k+bc+d-f. Stationarity reduces to an affine update that
preserves x modulo three. Five explicit interval classes, including two
different states at x=b, form a permutation on 4n+4 carry states. Direct
digit inequalities prove that every edge is legal for every n>=0.
This symbolic argument supplies the unbounded-base conclusion; the
finite census is a reproducibility control.

The finite-center step is essential. Every input symbol avoids b-1.
Only one state has a critical second-addition sum b-1, and its successor
kills the uncertain carry. Consequently K matching outer pairs retain
at least K-1 matching pairs after a map. The first symbol forces the map
to exist regardless of the center. Induction gives at least K maps,
allowing arbitrary digit splits, either center parity, and an empty center.

Relabeling states turns the permutation into y -> 2n-1-2y modulo 4n+5
with one vertex deleted. The injective coordinate z=3y-(2n-1), taken
modulo 3(4n+5), conjugates the affine map to multiplication by -2.
The deleted vertex lies on the root cycle, so the constructed period is
`ord_D(-2)-1`, where D=(2b+7)/3 for b=16 modulo eighteen and D=2b+7
otherwise. This is the exact period of this construction, not a claim
of shortest period among every possible carry ray.

Bases twelve and eighteen show that this infinite progression is not
necessary. An all-base classification and an all-odd-base exclusion
remain open. A stationary ray alone would not prove robust finite
buffers; the separate carry argument is what supplies that conclusion.

### Base six needs a temporal change of radial pattern

Although the stationary graph in base six is acyclic, three explicit
radial patterns of length 24 map cyclically to one another. Their
complete unrestricted-output phase graphs each have 96 states and
96 edges. After an incorrect output, the graph permits at most one,
one, and two further input pairs in the respective phases. Therefore
the possible error is confined to the last two, two, and three known
pairs of an actual finite word. All three first symbols force map
existence independently of the center.

Starting with 7r matching pairs consequently guarantees at least 3r
maps. The complete two-phase composition graph has 13 states and nine
edges and is acyclic. Together with the frozen period-one exclusion,
this makes three the first possible temporal period in this ray
architecture. The argument does not classify unrelated constructions.

Canonical one-zero-center controls with 24,48,72,96,120 pairs have
finite lifetimes 116,209,296,401,500. They demonstrate that the proved
buffer loss is conservative, but no lifetime formula or infinite
survival statement is inferred. Higher-period diagnostics that hit a
state cap remain incomplete and are not used as proof.

### The explicit base-four family always leaves its plateau

Let S=(2,1,4). Retaining both the full carry state and the last emitted
sum gives periodic boundary profiles after one, two, and three known
pairs. They agree with the profiles three pairs later. This proves the
exact radial identity P(SR)=S P(R) whenever R begins with a disjoint
pair of sum two. Finite-center equations and either width parity are
retained, so this is an identity of the complete radial maps.

After an exact stationary prefix of p pairs, retain a four-pair defect
and the phase p modulo three. The complete reachable necessary graph
has 199 states and 362 edges. Each edge leaves p unchanged or lowers it
by one; the 196 zero-decrease edges form an acyclic graph of maximum
path length two. Every three successful maps therefore consume at
least one stationary pair while p>0. At p=0, a separate graph starting
at the actual roots has 60 states and 52 edges, with maximum path
length one. At most one further map can succeed there.

A single literal computation for k=7 completes 52 maps and reaches
width 95 with defect prefix 3311. All preceding outer sums are two,
so exact padding transports the computation to every k>=7. At that
time p=3k-21 and width=6k+53. The difference width-2p is 95 and can
only increase, ensuring that all four defect pairs remain disjoint.
The remaining lifetime is at most 3p+1, proving the upper bound
`52+3(3k-21)+1=9k-10`. Combined with the frozen lower bound, this gives
`3k <= lifetime(V_k) <= 9k-10` for k>=7. The exact k=1..6 lifetimes
are 12,19,26,33,39,46, so every member of the displayed family exits.

The short-prefix cases p=1,2,3 use the same complete boundary profiles
as the representatives with six additional pairs; they are not omitted
by a large-prefix argument. No finite-center realization is assumed
for the relaxed defect graph: retaining every actual path is sufficient
for an upper bound. The tempting exact linear fit already failed in
the preceding checkpoint. Longer defect contexts that reached a cap
provide no exclusion evidence.

### Supplementary center identities and a failed extension

Two intermediate observations explain why a broader quaternary argument
needs more than the stationary prefix. They are not premises of the
three new certificates.

In the frozen base-four stationary graph, the recurrent states reachable
from an actual root are
`A=(1,0,0,1,1)`, `E=(0,0,1,0,1)`, and `B=(0,1,1,0,3)`.
Their recurrent edges are `A --2--> E --1--> B`, the self-loop
`B --3--> B`, and `B --4--> A`. Other reachable branches terminate.
Thus infinite stationary radial paths read successive blocks `21 3^a 4`,
a>=0, or eventually remain on a critical run of threes. This describes
formal radial paths, not actual infinite finite-seed trajectories.

The one-pair-loss theorem for repeated 214 cannot be extended unchanged
to arbitrary prefixes of this larger language. For any r>=1, take width
`m=2r+5` and value `x=4^(r+2)-10`. Its radial pairs are `2,1,3^r`, with
central zero and all high digits zero. The first addition has no carries
after its initial increment. Its first two opposite sums are therefore
5 and 2. The second addition produces low digits 1 and 3, terminal high
carry one, and the next high digit one. Hence the output starts with
radial sums `2,4`, independently of r. The second known sum is already
wrong, however long the known critical run is. No fixed pair-loss bound
can hold for arbitrary centers and all prefixes of this larger grammar.
The smallest example is value 54 at width seven; its three output sums
are `2,4,5`. An exploratory unrestricted-output grammar graph had 14
states and 18 edges, with incorrect paths able to loop on three; the
explicit finite family above establishes the actual obstruction.

There is also a useful exact literal wrapper. If X has retained width m,
write `C(X)=113 X 101` in most-significant-first base-four digits. Then

```text
P(C(X)) = C(P(X)) whenever P(X) is defined.
```

This identity does not require a particular terminal carry in the
second inner addition. For a direct derivation let x be the value of X,
h=x+R_m(x)+1, and y=h+R_m(h). The wrapper has value
`23*4^(m+3)+64*x+17`, and its first incremented sum is
`40*4^(m+3)+64*h+7`. If h<4^m, this has digit word `220 H 013`, where
H is h at width m. Adding its reverse gives
`92*4^(m+3)+64*y+17`, exactly the value of C(P(X)) with inner width m+1.
All widths and both possible terminal carries of the inner second
addition are retained.

The converse about domains is false. The wrapper's outer pair sum is
two, so its map exists even when the inner map exits. For example X=2
at width one has h=5 and fails its inner plateau step, while the wrapper
`1132101` has a defined step. Consequently repeated wrapper stripping
cannot be used to infer termination without analyzing this boundary
event. Direct checks of all 672 defined inner words of widths one
through five confirm the identity; the algebra supplies its all-width
proof. The initial suggestion to require terminal carry one was
unnecessarily restrictive, and replacing the implication by domain
equivalence would be incorrect.

### Scope, verification, and remaining structural questions

These results distinguish unbounded finite duration from survival of
one finite seed. None is a new ordinary Lychrel construction. Plateau
exit is a failure of this partial compressed map, not a palindrome
test and not necessarily a failure of the full core dynamics.

The next questions are which other bases admit arithmetic stationary
families, how the finite center evolves inside the base-six temporal
buffer, and whether the quaternary defect argument extends to variable
critical runs and multiple defects. All-width quaternary termination
remains open even though every normalized core cycle was previously
excluded and this particular family now has a linear exit bound.

```sh
python3 scripts/certify_stationary_base_family.py
python3 scripts/validate_stationary_base_family.py
python3 scripts/certify_temporal_plateau_buffers.py
python3 scripts/validate_temporal_plateau_buffers.py
python3 scripts/certify_quaternary_buffer_fronts.py
python3 scripts/validate_quaternary_buffer_fronts.py
python3 scripts/run_radial_tests.py
python3 scripts/audit_radial_checkpoint.py
python3 scripts/assemble_radial_checkpoint.py
```

Independent cross-review confirms the all-base interval coverage and
order formula, the finite-center continuation ranks in base six, and
the small-prefix and terminal-boundary accounting in base four. These
reviews are separate from the executable certificate reconstructions.

The completed full regression passes **608 tests** in **71.693 seconds**
(74.607 seconds runner wall time). All **600 Python sources** and both
C++ sources have identical before/after hashes. The byte audit records
input hashes during its checks; checkpoint assembly freshly rehashes
the entire audited inventory and rejects any intervening change.
The final independent manifest traversal rechecks every resulting file
binding. The overarching research goal remains active.


## All-base stationary classification and exact finite-center dynamics

This continuation preserves all 1068 non-overview bindings of
`results/radial_checkpoint_verification.json`, whose SHA-256 is
`1363f8e2cb4f50c86231f18a652fef903e4bab55baff5f2fb8620a7505d7903c`.
Only this overview and README are revised among its bound files. New
proofs and implementations use new filenames. Earlier bounded evidence
is not silently promoted or retroactively rewritten.

### A complete arithmetic classification of stationary rays

The [stationary arithmetic proof](stationary-arithmetic-classification.md)
starts from the exact five-coordinate carry relation. Stationarity
forces c+e=1 and v+k+1=b. Enumerating the inward carry bits gives a
complete list of live-state intervals. The coordinate
`w=k+(b+3)c+d-f-b-1` sends ordinary transitions to multiplication by
-2 modulo `N=2b+7`. Odd bases encounter a trap before either optional
critical self-loop. In even bases two exceptional edges shortcut modular
vertices; the remaining forbidden signed residues are reached exactly
when 3 is a signed power of two modulo N.

Therefore no odd base has a stationary radial ray, and an even base has
one if and only if `3 not in {+/-2^j modulo(2b+7): j>=0}`. Every even base satisfying this criterion gives a periodic one-pair-loss buffer for arbitrary finite
centers. The proof addresses all base parameters with interval and
orbit arguments; comparison with complete finite carry graphs is a
separate implementation control. The divisors 31 and 43 give the new
infinite sufficient progressions b=12 modulo 62 and b=18 modulo 86.

### Odd-base temporal buffers and a longer-return filter

The [eventual temporal construction](eventual-temporal-buffers.md) uses
two alternating finite heads and periodic tails. Complete unrestricted
phase graphs prove arbitrary-center buffer losses(1,2),(1,1),(2,1),
(1,1),(2,2),(2,2) in bases 19,24,25,26,29,35, respectively. The finite
head is retained in graph state; its tail loops back to the head's end,
not to the actual exterior root. Wrong-output continuation ranks prove
the loss bound for every finite realization.

The complete temporal-period-two census covers bases 3 through 36:
17149 states and 17997 edges in total. The six new constructions have
936 states and 960 edges in their twelve robust phase graphs. Independent
integer arithmetic checks 7296 one-step split/center cases, 345 guaranteed
maps, and 24 full finite lifetimes. No cap is treated as emptiness.

A same-center base-nineteen return inserting q copies of tail(20,13,27)
requires 6q maps. Modulo 18, one map is V->4V+2 and 6q maps change V by
9V+12q. The digit-sum increase is 60q, forcing V even and q divisible by 3.
Thus the return period must be divisible by 18; sufficiency remains open.
The exact two-tail, six-map query enumerates 78793 radial centers through
width six. Eight transitions exist, all changing the center; independent
literal integer replay reconstructs the entire result. This fixed-count
query does not justify iteration at growing tail counts.

These results show why all-odd stationary exclusion and the earlier
base-three/base-five core termination proofs have different scopes.
Bases19,25,29,35 already admit unbounded finite plateau durations with
temporal variation. Increasing the guaranteed duration changes the
starting finite word.

### The quaternary center retains the core persistence problem

The [core embedding proof](quaternary-core-embedding.md) derives exact
fixed-flank equations for every finite center, then specializes to
`Q0(X)=113 X 01` in base four. On the domain of the raw core map F,
`P(Q0(X))=Q0(F(X))`. A complete 15-state,32-edge flank graph has one
self-loop; every other edge has a decreasing finite rank. If F has
finite lifetime T, then `T+1 <= L_P(Q0(X)) <= T+5`; central-domain
failure gives exactly T+2, including initially failing inputs.

Conversely, `F(4v+1,m+1)=(4P(v,m)+1,m+2)` along a defined plateau.
Together with the frozen normalization conjugacy, this proves that
infinite finite-seed plateau existence, raw-core existence, and normalized
core existence are equivalent in base four. It does not settle any of
these existence questions. The longer C-wrapper exit and its complete
52-state graph explain how an exterior stationary pattern can expose
the original core difficulty rather than force termination.

### Exact base-six padding, overflow, and a sufficient growth criterion

The [senary center proof](senary-center-dynamics.md) writes
`r+R_m(r)+1=e*6^m+h`. A full 24-pair phase block maps to the next phase
block with only its last sum changed from6 to6+e; its new center is
`h+R_m(h)+e*6^m` at width m+1. Exact block constants prove the formula
for every width, including the empty center, and every legal digit split.
When e=0 this is an exact padding identity; e=1 absorbs an inner failure
and creates a precisely located defect.

Every actual 48-map return `S_j R -> S_j^2 R'` lifts to all larger block
counts through this identity. A directed finite-center cycle of such
edges would therefore prove infinite survival of a single finite seed.
The bounded query checks 74667 phase/center inputs through width eight,
all surviving 48 maps, and finds zero edges. This does not exclude wider
centers or longer return periods. For odd center widths, modulo35 gives
`R'=21R`; all centers in a cycle must be divisible by 7.

Two complete four-pair prefix graphs separately prove at most three
further maps from(3,6,5,4) and(3,6,5,2), for all finite centers. The
attempted global moving-defect construction is incomplete: inward
movement loses required known context, and expanded closures hit caps.
Those failures and their intermediate deductions are preserved rather
than used as termination claims.

### Reproduction and scope

```sh
python3 scripts/certify_eventual_temporal_buffers.py
python3 scripts/validate_eventual_temporal_buffers.py
python3 scripts/certify_stationary_arithmetic_classification.py
python3 scripts/validate_stationary_arithmetic_classification.py
python3 scripts/certify_quaternary_core_embedding.py
python3 scripts/validate_quaternary_core_embedding.py
python3 scripts/certify_senary_center_dynamics.py
python3 scripts/validate_senary_center_dynamics.py
python3 scripts/run_center_tests.py
python3 scripts/audit_center_checkpoint.py
python3 scripts/assemble_center_checkpoint.py
python3 scripts/verify_center_manifest.py
```

The next structural targets are actual finite-center growth cycles in
base six, an all-tail-count transition law for the eventual base-nineteen
rays, and the raw-core obstruction exposed by the quaternary embedding.
No new ordinary Lychrel number or fixed finite seed with infinite plateau
survival is asserted. The research goal remains active.


The completed center checkpoint regression passes **661 tests**
in **79.105 seconds** (82.571 seconds runner wall time).
All **620 Python sources** and all **3 C++ sources** retain
identical before/after hashes. The [test summary](../results/center_checkpoint_test_summary.json)
and [complete log](../results/center_checkpoint_tests.log) record the actual run.
Each new mathematical package has a separate independent validation
artifact; finite controls and unbounded proofs have explicit scopes.

The byte audit records hashes during checking. Assembly freshly rehashes
the entire audited inventory, checks that it matches the tested sources,
and refuses stale bytes or a changed inventory. A separate final verifier
then traverses and rehashes every binding in the assembled manifest.
The four proof documents include the unsuccessful routes and boundary
cases needed to assess the conclusions. Independent proof reviews found
no remaining issue in the stationary traps/shortcuts, finite-head loss
argument, quaternary failure branches, or exact base-six padding identity.


## Exact base-nineteen center transport and auxiliary padding

This continuation preserves all 1105 non-overview bindings of
`results/center_checkpoint_verification.json`, pinned by SHA-256
`f9fca08a7ad85deaef5ebccddf9ba48a8c53464d8379bb8c533a7c70a23cee57`.
The initial fresh verification checked all 1107 bindings, including the
two overviews. Only README and this experiment log are revised among
those bound files. The new integration uses the `center_padding` prefix;
the older files with a plain `padding` prefix remain frozen.

### From a fixed tail count to an all-count identity

The [complete derivation](nineteen-center-padding.md) normalizes the
low and high radial-sum polynomials of the two fixed heads `A_j` and
the tail `B=(20,13,27)`. Finite head tables and repeating carry states
prove the identities for every positive tail count k. This is a block
induction, not an extrapolation from the tested values of k.

Writing `r+R_m(r)+1=e*19^m+h`, the exact outer P update is

    A_j B^k [r] -> A_(1-j) B^(k-1) (20,13,26+e)
                      [h+R_m(h)+(16+e)*19^m].

The center grows from width m to m+1; its width may initially be zero.
The outer map exists on both inner branches. When e=1, every tail block
is preserved. Complementing that center conjugates its partial map G
to Q, which places the increment in the second addition:

    s=c+R_m(c),
    Q(c,m)=(s+R_m(s)+1,m+1), provided s<19^m.

The domains of G and Q correspond exactly under complement. The
stationary Q block is `S=(16,23,9)=36-B`. Writing
`c+R_m(c)=e*19^m+h`, its full two-branch padding identity is

    Q(S[c])=(16,23,9+e)[h+R_m(h)+1+e*19^m].

Thus `Q(S[c])=S[Q(c)]` whenever the inner Q map exists. An undefined
inner Q map can still have a defined wrapped map, so this statement
does not identify their source domains. The exact boundary defect is
retained in the proof and controls.

### Repeatable growth, arithmetic filters, and the finite graph

Every actual return `Q^(6q)(C)=S^q C'` lifts to every additional S
padding block. A directed cycle of such returns would prove indefinite
survival of one finite Q seed and, via the heads and complement, an
infinite base-nineteen compressed plateau. No growth cycle is supplied.

The earlier eight transitions have Q source radial triples in
`{16,7} x {32,23} x {9,0}` and common target residual `(10,24,17)`.
Every intervening Q map is defined. Therefore these are now justified
at every tail count, closing the old two-tail limitation. Their common
target is not a source in that set; they do not form a cycle.

Modulo 18 a six-map edge satisfies `c'=10c+3`: every target is odd,
and the residue modulo nine increases by three. A growth cycle must
have length divisible by three. A same-center q-block return needs
3 to divide q. At odd center widths, modulo 360 gives
`c'=280c+201`, hence `c'=1 mod40`. The odd-width residue depends only
on radial data; the mod40 radial filter is not applied to even widths.

Two separate C++ implementations enumerate all radial centers through
width eight. One performs explicit digit-array additions, and the other
uses retained-width integer reversal. Their complete output agrees:

| Center width | Radial inputs | Survive six Q maps | Growth edges |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 0 |
| 1 | 19 | 8 | 0 |
| 2 | 37 | 16 | 0 |
| 3 | 703 | 266 | 0 |
| 4 | 1369 | 515 | 0 |
| 5 | 26011 | 9657 | 0 |
| 6 | 50653 | 18827 | 8 |
| 7 | 962407 | 356938 | 64 |
| 8 | 1874161 | 695165 | 124 |

There are 2,915,361 inputs and 196 edges in total. Every finite graph
is acyclic and its longest edge chain has length at most one. At this
checkpoint, an intermediate six-map factorization of an eighteen-map
return had not been proved. The finite graph result alone therefore
excluded cycles only in the specified relation at the stated widths.
The later auxiliary growth theorem below proves that factorization in
this particular system and excludes cycles at every finite width.

### Bounded solver work and unresolved directions

The durable constraint generator encodes the complete additions and
requires each first sum to fit its retained width. Canonical source
splits represent every radial class because equal pair sums give the
same first sum. All column totals fit the chosen bit-vector widths.
Any SAT model must pass separate literal-integer replay before use.

The base-six phase-zero 48-map same-center query returned UNKNOWN at
widths 8,12,16,20,24,32,48,64,96 with a five-second solver limit.
The base-nineteen 18-map three-block same-center query reported UNSAT
at widths 0,1,2,4,6,8,10,12,16,20 and UNKNOWN at 24,32 with an
eight-second limit. Runtime outside the solver itself can exceed its
configured limit. Query fingerprints, actual timings, source bindings,
and solver version are saved in the
[diagnostic artifact](../results/center_growth_constraints_diagnostics.json).
There are no independently verified UNSAT certificates; these answers
are not mathematical exclusion bounds. UNKNOWN excludes nothing.

The targets at that checkpoint were eighteen-map and longer Q returns, wider centers,
image restrictions strong enough to control all iterates, and verified
head embeddings in other odd bases. A stationary carry ray alone does
not settle the changing finite center. No new ordinary Lychrel number,
infinite finite-seed orbit, or universal termination theorem is asserted.
The research goal remains active.

### Reproduction

```sh
python3 scripts/probe_center_growth_constraints.py
python3 scripts/certify_nineteen_center_padding.py
python3 scripts/validate_nineteen_center_padding.py
python3 scripts/run_center_padding_tests.py
python3 scripts/audit_center_padding_checkpoint.py
python3 scripts/assemble_center_padding_checkpoint.py
python3 scripts/verify_center_padding_manifest.py
```

The optional diagnostic command requires the system Z3 shared library.
Its timings and timeout-dependent answers are not deterministic proof
data. The exact package and exhaustive growth checker use Python and
a C++17 compiler. Regenerating artifacts changes their byte bindings;
use the final verifier alone when checking an existing frozen checkpoint.


The completed center-padding regression passes **694 tests** in
**80.156 seconds** (83.499 seconds runner wall time).
All **632 Python sources** and all **5 C++ sources** retain identical
before/after hashes. The [test summary](../results/center_padding_checkpoint_test_summary.json)
and [complete log](../results/center_padding_checkpoint_tests.log) record this run.
The independent certificate validator reconstructs the carry induction,
literal controls, eight lifted transitions, and both exhaustive growth
implementations; separate rejection tests guard the limits of those claims.

The final byte audit checks current source and artifact bindings, English
script and control characters, local links, and all 1105 preserved
predecessor bindings. Assembly freshly rehashes the audited inventory and
requires agreement with the tested sources. The final independent verifier
rehashes every binding in the assembled checkpoint. No source changed
during the regression run, and no frozen predecessor proof or artifact
was edited.

## Auxiliary maps: all-base rays, exact images, and two universal obstructions

This research step preserves the center-padding checkpoint
`results/center_padding_checkpoint_verification.json`, pinned by SHA-256
`d16b0745cce38d2dfbd1b7d871aa47380bc08061bb2de1f874d6f41889623e62`.
All 1127 non-overview bindings remain unchanged. The five new proof
documents record intermediate carry equations, endpoint arguments,
overflow branches, failed embeddings, and exact scope restrictions.
They concern retained-width Q unless P is explicitly named:

    s=c+R_m(c),    Q(c,m)=(s+R_m(s)+1,m+1),    s<b^m.

The increment is in the second addition. Moving it to the first gives
different boundary roots and a different stationary classification.

### Complete stationary classification in odd and even bases

The [odd-base proof](auxiliary-stationary-rays.md) starts from the Q
root A(k=1), with modular coordinate w0=b+6 modulo N=2b+7. Ordinary
edges follow w->-2w. The proof verifies that every represented ordinary
successor is legal, including digit-range endpoints; modular necessity
alone would not suffice. The traps precede both missing residues and
optional self-loops. A trap is encountered exactly when 5 is a signed
power of two modulo N. This equivalence also handles composite moduli
and nonunits. Thus a stationary Q ray exists exactly when

    5 not in {+2^j,-2^j mod (2b+7): j>=0}.

All bases 9 modulo 10, 5 modulo 34, and 43 modulo 62 satisfy the
criterion. Each positive odd base has a root-return word S ending in
(b-1)/2. For c+R(c)=eM+h, M=b^m, its exact two-branch padding law is

    Q(S[c])=(S with last sum increased by e)[h+R(h)+1+eM].

The identity permits any finite center and every legal exterior digit
split. The buffer theorem guarantees arbitrary finite duration while
losing at most one known pair per map. Neither result alone proves an
infinite orbit from a fixed finite seed. Complete controls over the
100 odd bases through 201 have 12,998 states, 12,914 edges, and
58 positive bases. The positive unrestricted phase graphs contain
8,132 states and edges. These finite controls are separate from the
unrestricted proof.

The [even-base proof](auxiliary-even-stationarity.md) transforms the
same root coordinate by multiplication by four. Starting at 10 modulo
2b+7, repeatedly double until the first signed target or a repeated
residue: +/-1 gives a critical-tail escape, +/-3 an obstruction, and
repetition without either a root-return cycle. First encounter order
matters. Base two is checked separately at the carry boundary. Every
base 4 modulo 10 has a root cycle. Such cycles give conditional padding
`Q(S[c])=S[Q(c)]` whenever the inner Q map exists. Critical-tail escapes
are not promoted to arbitrary-center buffers.

Complete controls over the 75 even bases through 150 have 8,336
states, 8,313 edges, and 58 positives: 32 root cycles and 26 escapes.
The independent validator reconstructs all edges using inward carry
bits and an eliminated input sum, checks five unrestricted affine
coordinate identities, and replays 8,164 literal padding controls.

### Base-nineteen stationary growth is impossible at every finite width

The [growth proof](auxiliary-growth-returns.md) resolves the preceding
checkpoint's open longer-return question for S=(16,23,9). Its theorem is

    Q^t(C) begins S^k and t>=2  =>  initial_width(C)>=6k.

The important intermediate steps are retained in the proof:

1. A Q output beginning S has a source prefix in
   T={7,16} x {23,32} x {0,9}. If a Q image begins with any member of
   T, that member must be S. The full necessary relation contains
   16 paths; 112 exact central closures eliminate the short-source case.
2. Eight exact block identities handle both overflow branches. On an
   S output the remaining center is z=Q(c), or z+M-1. If the next
   shifted-center map is defined, it merges exactly with Q(z); a zero
   low digit would force a first-addition overflow.
3. Backward persistence and this merger strip six source digits while
   preserving every inner output from time two onward. Repeated
   stripping proves the bound for arbitrary k and t.

A path of growth returns therefore consumes a total block count of at
most floor(initial_width/6). No directed growth cycle can exist,
including cycles mixing different return lengths. Every q-block return
at time 6q factors into q six-map one-block returns. This latter fact
is specific to these identities, not a general principle about dynamics.
Longer one-way edges do exist: S^2[empty] and S^3[2] give two- and
three-block examples, respectively. They are not cycles.

The new C++ census covers widths zero through eight at q=1..12 and
widths nine and ten at q=1..3: **107,868,377 radial inputs** and
**6,332 edges**, all recorded edges having q=1 at these widths. The
q=1 edge counts by source width zero through ten are
`0,0,0,0,0,0,8,64,124,2088,4048`. The independent checker replays
every edge, eight block identities, 57,920 literal controls, 3,095
defined shifted mergers and 545 forced failures, plus both longer
examples and their five factors. It does not perform a second full
enumeration of nonedges. The unbounded theorem follows from the
stripping proof, not from the census or bounded solver answers.

### Exact image language and an infinite auxiliary orbit

The [image proof](auxiliary-image-restrictions.md) defines a radial
Q image existentially over legal literal digit splits. Exact inward
carry inversion includes even, odd, and empty central closures. After
reading S its state set is
`{(0,0,1,0,1),(0,1,1,0,0),(1,0,1,0,2),(1,1,1,0,1)}`;
another S leaves this set unchanged. Thus for any k>=1, S^k C is a
radial Q image exactly when S C is. The residual deterministic automaton
has 793 states and 29,341 transitions. Eligible center counts at widths
zero through twelve are
`0,1,10,10,200,199,4079,4114,84179,84817,1737065,1748665,35844986`.
Image eligibility is appropriate for cycle vertices, but omits some
valid sources of one-way edges. The new universal S-cycle obstruction
supersedes widening this particular cycle search.

Independent raw-sum inversion rebuilds the full automaton, its counts
through width 33, and literal image comparisons using 138,835 source
values and 29,129 radial targets in bases 2,3,4,5,19. The producer's
2,429 radial source representatives are a different counting unit.

In base four, x_m=(4^m-1)/3 satisfies 2x_m<4^m and
Q(x_m,m)=(4x_m+1,m+1)=(x_(m+1),m+1). Consequently the finite seed
(1,1) survives forever under Q. Every value is an all-one palindrome.
This auxiliary persistence result supplies no ordinary Lychrel number.

### The all-twos embedding fails for every finite temporal period

Complementing the base-four witness gives all-twos centers for the
partial center map G. The [embedding obstruction](quaternary-auxiliary-embedding-obstruction.md)
rules out every fixed finite outer head of every finite temporal period
that would transport this orbit into P, even only above a starting width.

Five complete carry-state classes close under radial propagation.
Each class's input/output symbol graph has only constant-symbol closed
walks. Induction on radial position forces every temporally periodic
necessary P ray to be stationary. The deep all-twos state
(1,1,0,0,2) is absent; the cyclic table also cannot sustain an all-four
radial tail. The argument is uniform in head length and temporal period.
The independent validator reconstructs five classes and 56 edges.
Separate period-one-through-eight controls agree with the formulas
3*2^p+2 states and 3*2^p+3 edges; these controls are not the proof for
arbitrary period.

The next research should examine other Q growth words, temporal
patterns in other positive bases, and exact head embeddings retaining
both center branches. In base four, moving or aperiodic outer behavior
and other auxiliary center orbits remain open. The excluded stationary
S cycles and fixed periodic all-twos embeddings should not be searched
again as candidate infinite constructions. No new ordinary Lychrel
number, universal Q termination theorem, or novelty claim is made.

### Reproduction and preservation

```sh
python3 scripts/certify_auxiliary_stationary_rays.py
python3 scripts/validate_auxiliary_stationary_rays.py
python3 scripts/certify_auxiliary_even_stationarity.py
python3 scripts/validate_auxiliary_even_stationarity.py
python3 scripts/certify_auxiliary_growth_returns.py
python3 scripts/validate_auxiliary_growth_returns.py
python3 scripts/probe_auxiliary_image_restrictions.py
python3 scripts/certify_quaternary_auxiliary_obstruction.py
python3 scripts/validate_auxiliary_image_restrictions.py
python3 scripts/run_auxiliary_tests.py
python3 scripts/audit_auxiliary_checkpoint.py
python3 scripts/assemble_auxiliary_checkpoint.py
python3 scripts/verify_auxiliary_manifest.py
```

The growth producer reruns the full census by default. Its documented
`--search-rows` option can reuse the saved certificate's rows when only
bindings need regeneration; the independent validator still replays
all declared edges. Final verification of a frozen checkpoint requires
only the final verifier. Regenerating any artifact may change its bytes.

The completed auxiliary regression passes **749 tests** in **80.993
seconds** (84.425 seconds runner wall time). All **654 Python sources**,
**6 C++ sources**, and **563 result inputs** retain identical before/after
hashes. The [test summary](../results/auxiliary_checkpoint_test_summary.json)
and [complete log](../results/auxiliary_checkpoint_tests.log) record the
actual run. Binding result inputs closes a freshness gap: regenerated
certificates or validation reports cannot silently reuse an older full
regression. Only the four current integration outputs are excluded from
that result-input inventory.

The repository audit checks English script and control characters,
local links, source and artifact bindings, and all 1127 preserved
predecessor bindings. Assembly freshly rehashes the audited inventory,
requires the tested source and result-input maps to match that inventory,
and binds all five new proof documents. The final independent verifier
then rehashes every checkpoint binding. These integrity checks complement
the independent mathematical validators; they do not replace review of
the unrestricted arguments. The Lychrel research goal remains active.

## Transport and growth checkpoint

This checkpoint continues the other-base program with four new proof
packages. The frozen predecessor is
`results/auxiliary_checkpoint_verification.json`, SHA-256
`659f70e8a32e23fd2cd4cdf484853e726942db2f8413aa9f71354f9c306be8c1`.
All **1,169 non-overview bindings** are preserved. Only `README.md` and
this experiment log are revised among its bound files. Repository
prose, derivations, comments, and experiment records remain English.

### Fixed literal heads in infinitely many bases

The [fixed-head proof](auxiliary-head-embeddings.md) gives, for j>=2,

    M=4^j, b=2M-6, L=2j,
    P(H[c])=H[Q(c)] on the entire Q source domain.

The radial head appends `(b-2*4^r-1,b+4^(r+1)-1)` for r=0,...,j-2,
then `(b-M/2,b/2)`. Its all-index carry path alternates
`C_q=(1,0,0,1,2q-1)` and `B_q=(0,1,1,0,b-4q)`, replacing q by 4q,
then reaches both possible Q terminal-carry roots. The proof checks
each column equation and digit inequality for arbitrary j.

Normalized block identities produce literal exterior blocks D,J,
independent of the finite center and its retained width. Every legal
initial exterior split lands in those same blocks after one map;
subsequent heads are literally fixed. This is stronger than a radial
pattern match. It is conditional on the inner Q domain and does not
assert equality of inner and outer source domains.

For j=3 modulo 25, the divisor 251 of `2b+7=4^(j+1)-5` rules out three
as a signed power of two. The explicit congruences
`4^25=1`, `4^4=5`, `2^50=1`, and `3^50=219` modulo 251 prove compatible
stationary P and Q rays throughout an infinite subfamily. These
necessary exterior structures give no infinite Q center in those bases.
Stationary direct heads cannot instead reach a Q root-return cycle;
the modular orbit would contain a forbidden exceptional coordinate.

In base three, H(c)=`1 c 0` has an extra property: P(H[c]) is defined
even when Q(c) fails. Its first sum is at most `9*3^m-4`, below the
source capacity. Nine successful Q maps would therefore produce ten
P maps, contradicting the frozen all-width nine-map P bound. Thus
every finite ternary Q orbit completes at most eight maps. Sharpness
is not claimed.

Independent controls rebuild 199 complete carry graphs with 32,753
reachable states, check 600 literal transport cases and 20 unrestricted
affine column identities, and replay 29,524 ternary sources through
width nine. Their observed maxima are `2,5,4,4,4,5,4,5,5,6`, distinct
from the proved all-width bound. Large-index family controls include
j=28 and j=53. Independent mathematical review corrected the modular
obstruction wording to specify two-step predecessors; the theorem
and computed values were unchanged.

### Odd-base stripping and the critical exceptions

The [odd-base extension](odd-auxiliary-growth.md) replaces large
preimage block tables with four finite carry premises: containment in
an explicit product set T, a four-state terminal set, backward
persistence from Q images, and exact exclusion of the width `2L-1`
central closure. Terminal centers are Q(c) or `Q(c)+b^m-1`; a defined
shifted continuation merges after the next map. These facts give
repeated stripping and the all-width theorem

    Q^t(C) begins S^k, t>=2 => initial_width(C)>=2Lk.

The premises are certified in 49 odd bases through 201. Hence all
finite-width S growth cycles are excluded there, even when return
lengths vary. Every longer return factors into one-block returns in
this architecture. The proof does not assert universal Q termination.

The separate all-index critical criterion is
`3 in 5H`, where `H={+/-2^j mod(2b+7)}`. All bases congruent to nine
modulo ten are noncritical. Extending stripping to every noncritical
base has not been proved. The nine unresolved critical bases in the
examined interval are `5,51,65,75,113,141,147,173,185`.

A literal base-five counterexample is

    (558671775,16) -> (4533701701,17) -> (352267608053,18).

Its first-image prefix is `(1,0,3,6,5,6,5,2)` and its second-image
prefix is S=`(3,2,3,6,5,6,5,2)`. This disproves backward persistence,
but its initial width 16 equals 2L, so it does not disprove the depth
bound itself. The independent checker reconstructs 32,256 layered
states and 70,260 edges. A separate complete producer census of
930,021 base-five radial sources through width 12 finds maximum 20
successful maps and no 16-map S growth return. Independent complete
replay stops at width six; the larger absence census is not presented
as independently repeated or as an unbounded theorem.

### Infinite nonpalindromic Q defects in base four

The [defect proof](quaternary-auxiliary-defects.md) takes
`S=(2)`, `A=(1,4,0)`, and `x_m=(4^m-1)/3`. It proves
`radial(Q^2(A[x_m]))=S A[x_m]` for all m>=0, including both map domains.
The exact padding law `Q(S[c])=1 Q(c) 1` then makes each finite seed
survive forever. This induction keeps one fixed initial seed; it does
not merely construct longer finite trajectories.

For the literal seeds and cores

    C_m = 010 1^m 031,
    U_m = 030 y_m 110,       y_m=(7*4^m-4)/3 at width m+1,
    V_m = 0110 1^m 0302,

all subsequent words are

    Q^(2k+1)(C_m)=1^k U_m 1^k,
    Q^(2k+2)(C_m)=1^k V_m 1^k,       k>=0.

The explicit asymmetric flanks prove that every term, including the
seed, is nonpalindromic. The width-six m=0 seed has value 269; the
width-five word `00310`, value 52, is a predecessor. No minimality
claim is made, and retained leading zeros are part of the definition.

An exact 41-state DFA, obtained from 112 combined carry states with
287 deterministic transitions, recognizes all finite radial words
satisfying the two-map growth equation. It handles even, odd, and empty
central closures. Independent checks cover all 215,689 radial sources
through width 12, all 21,845 literal sources through width seven, and
2,145 explicit nonpalindromic family states. Counts through width 40
include 51,268 accepted radial seeds at width 40.

This is a classification of one exact growth language, not of every
infinite Q orbit. Q differs from ordinary reverse-and-add. After
complementing, the growing exterior has radial sum four, so the frozen
finite-period fixed-head P embedding obstruction still applies.

### Even-base branches, a failed depth bound, and raw-core equivalence

The [even-base proof](even-auxiliary-growth.md) shows that every
stationary Q root-return word ends in b/2. The last-edge equation is
`2u+c=b`; even b and a carry bit force c=0 and u=b/2. With
`e,h=divmod(c+R_m(c),b^m)`, the complete center law is

    Q(S[c]) = (S except its last sum is b/2+e)
                  [h+R_m(h)+1+e*b^m].

The outer map always exists. Its original padding survives exactly
when the inner Q exists; the source domains are not equal. This
identity covers all even-base stationary root returns. Controls use
32 selected roots through base 150 and 16,200 literal cases.

For selected roots, an eventually completely stationary finite radial
word is impossible outside base four. At a width divisible by 2L,
the center is empty; two maps introduce value five at width two.
For b>=6 its pair sum is five, requiring the selected first symbol
b-3=5 and therefore b=8, an obstructed base. This argument allows no
residual defect. It does not exclude finite defects or general growth
cycles. A separate coefficient comparison proves that eventual
periodic pure-repdigit families also require base four.

The base-nineteen depth theorem fails as a general even-base statement.
In base 34,

    (12380299,7) -> (48229722497,8) -> (3323602658916,9)

starts with radial sums `(15,20,42)` and middle digit eight, yet has
S=`(31,38,24,17)` at time one and S[1] at time two. Thus the initial
width is seven, less than the eight digits required by the proposed
bound. Unlike the base-five example, this refutes the depth bound itself.

Critical-tail heads in bases 6,122,140 have lengths 2,17,23 and satisfy
`Q(A[c])=A[F_crit(c)]` on the critical center domain. Writing
`h=c+R_m(c)-b^m`, that center is

    F_crit(c,m)=((b-1)b^m+h+R_m(h)+1,m+1),
    domain h>=0 and h+R_m(h)+1<b^m.

Padding with the opposite sum b-1 preserves both the value formula
and the source domain in every base. Complementing instead gives
`P(x)-b^m` on the branch where the first P sum fits and its second
overflows. Neither description alone proves an infinite center.

The decisive reduction is in
[fixed-head Section 8](auxiliary-head-embeddings.md): set
`I_b(v,m)=((b-1)b^m+v,m+1)`. The first normalized critical sum is
exactly `z=v+bR_m(v)+(b-1)-b^m`, the raw-core quantity. Both domain
conditions agree and `F_crit(I_b(v))=I_b(F_raw(v))`. Every critical
output already lies in the image of I_b, so infinite finite-seed
persistence for F_crit is equivalent to raw-core persistence. All
20,140 raw inputs in bases 2 through 16 at widths zero through three
check both domain branches. The all-base proof is algebraic. Treating
F_crit as a new, independently easier infinity problem would be wrong.

Bounded growth searches cover 71,240,161 Q radial inputs in bases
4,12,14,24,34 and 21,666,835 F_crit inputs in bases 6,122. The searches
record every edge for one, two, and three padding blocks within their
specified width ranges. No cycles occur outside the known base-four
controls. Maximum path length is one in the base-14 and base-34 Q
graphs; maximum weighted path lengths in the two F_crit graphs are
four and three. Every recorded edge is independently replayed. This
is not a second complete census of nonedges or an all-width exclusion.

A separate cap-1,024 Q census in bases 122 and 140 covers initial
widths zero through four. The base-122 code-23 width-two witness
fails after 1,236 successful maps; the base-140 code-2,250 width-three
witness fails after 1,265. The other capped candidates remain
unresolved. These continued failures explicitly distinguish long
finite survival from a proof of infinity.

### Reproduction and the next research boundary

```sh
python3 scripts/certify_auxiliary_head_embeddings.py
python3 scripts/validate_auxiliary_head_embeddings.py
python3 scripts/probe_odd_auxiliary_growth.py
python3 scripts/validate_odd_auxiliary_growth.py
python3 scripts/certify_quaternary_auxiliary_defects.py
python3 scripts/validate_quaternary_auxiliary_defects.py
python3 scripts/certify_even_auxiliary_growth.py
python3 scripts/validate_even_auxiliary_growth.py
python3 scripts/crosscheck_even_auxiliary_engines.py
python3 scripts/run_transport_tests.py
python3 scripts/audit_transport_checkpoint.py
python3 scripts/assemble_transport_checkpoint.py
python3 scripts/verify_transport_manifest.py
```

The even-base producer runs the complete searches by default. To
refresh bindings without repeating those searches, extract its
certificate's `census_inputs` object as a JSON file and pass that file
to `--input-results`. The independent checker still replays the exact
recorded edges. Final verification of a frozen checkpoint requires
only the final verifier; regenerating an artifact can change its bytes.

The separate [engine cross-check](../results/even_auxiliary_engine_crosscheck.json)
compiles all three C++ programs and completely compares small-scope
outputs against independent integer arithmetic: 39 rows, 43,239
inputs, and 91 growth edges. Q scopes are bases 4,12,14,24,34 at
widths 0--4; critical F scopes are bases 6,122 at widths 0--3;
lifetimes use bases 122,140 at widths 0--2 and cap 32. Every field
matches, including failure counts, survivors, ordered edges, and
examples. These bounds are smaller than the recorded large census.

Promising unresolved directions are the nine critical odd bases,
finite defects in an even base admitting a direct Q-to-P head, and
other base-four growth languages or eventual-entry theorems. Critical
tail constructions must account for their full raw-core equivalence.
Any ordinary Lychrel proof still needs one fixed finite seed, valid
domains at every step, and the required ordinary palindrome avoidance.
No new ordinary Lychrel number or novelty claim is made. The continuing
research goal remains active.

### Completed regression and preservation

The completed transport regression passes **800 tests** in **84.847
seconds** (88.480 seconds runner wall time). All **676 Python sources**,
**10 C++ sources**, and **576 result inputs** have identical before/after
hashes. The [test summary](../results/transport_checkpoint_test_summary.json)
and [complete log](../results/transport_checkpoint_tests.log) record the
actual run. The four current integration outputs alone are excluded
from the result-input snapshot; every package certificate and independent
validation report is included. The C++ engines are additionally checked
by the separately recorded small complete censuses above.

The repository audit checks source bindings, English script and control
characters, local links, and all 1,169 frozen predecessor bindings.
Assembly rehashes the entire audited inventory and requires both the
source map and the result-input map to equal those used by the full
regression. The manifest binds **131 proof documents** and **387
artifacts**, including all four new proof packages and the independent
engine cross-check. A fresh final verifier rehashes every manifest
binding. These integrity checks supplement the mathematical proofs and
independent arithmetic checks; they do not formalize the unbounded
arguments or turn bounded absence into a theorem.

## Rigidity checkpoint: uniform odd growth, critical entry, and quaternary normalization

This investigation extends the frozen transport checkpoint
`results/transport_checkpoint_verification.json`, SHA-256
`26e9af7d4f08a2276aa75f7a023d6abef7d872e0b1493084646c12920d7d12d6`.
All 1,212 non-overview bindings are preserved. The only revised bound
documents are this experiment log and README.md; the four proof
packages and integration tools are new files. The following statements
concern retained-width Q, not ordinary reverse-and-add. No new ordinary
Lychrel existence or mathematical novelty claim is made.

### Uniform stripping in every noncritical positive odd base

The [full proof](odd-noncritical-growth.md) removes the earlier finite
base cutoff. For b=2m+1, let H be the signed powers of two modulo
2b+7. Under `5 not in H` and `3 not in 5H`, the stationary root word
S exists and, for every t>=2,

    Q^t(C) begins S^k  =>  initial_width(C)>=2*len(S)*k.

This excludes every finite-width stationary S growth cycle, including
mixed block counts. Longer returns factor into one-block returns.
It covers every b=9 modulo 10 without a finite bound on base, width,
time, or stationary period. It does not exclude every other growth
word or prove universal Q termination.

The intermediate normalization is `rho=p+e-f` for an arbitrary inverse
carry state. Its exact local equation is

    rho'+rho = output+(b+1)(E-f).

For the reference stationary state (c,d,1-c,1-d,k), put r=k+d-c;
then `r'+r=s`. Every inverse path reading the two-symbol product
alphabet has either unchanged mode rho=r, or changed mode

    rho=r+Delta,  Delta=m+2-2c-(b+1)d.

In reference classes A,B,C,D, these offsets are m+2,-m,m,-m-2.
Changed A additionally requires k=m-1 and changed D requires k=m+1.
The proof allows all first carry-bit pairs in changed mode. Both
endpoint restrictions and this overapproximation are necessary:
explicit base-nine counterexamples disprove the weaker offset-only
invariant and the attempt to use only carry pairs seen in a scout.
The final reference root A(k=1) cannot be changed. Exact odd-center
closure at the final C(k=m) state is impossible. These facts establish
all four premises of the frozen temporal stripping argument.

The parameter check is exact over unbounded integers. The producer
writes m=2h+parity, splits h into coefficient residue classes, and
eliminates k by exact ceiling and floor bounds. The independent
validator instead splits k and eliminates h, reconstructing the raw
column equations without importing the producer's arithmetic. It
checks 5,120 local cases, 338 feasible cases, 15,232 invariant
violations, 2,048 input-symbol violations, and 80 central closures.
These are finite symbolic proof obligations, not a finite sampling
argument. Separate numerical controls rebuild 211,885 layer states
and 463,367 edges in 284 bases through 1,001.

### Base five: delayed stripping replaces immediate persistence

The [critical base-five proof](five-critical-growth.md) uses
S=(3,2,3,6,5,6,5,2). A complete inverse closure stabilizes at 9,565
eight-pair prefixes and 12,922 edges. Its only directed cycle is the
S self-loop; deleting that loop gives a strict rank with maximum 14.
Thus a sufficiently wide orbit reaching S first enters it within
14 maps, and cannot leave and later recover it.

The shorter boundary must be treated separately. There are 3,129
exact width-15 radial sources whose next prefix enters the basin,
giving 76 distinct basin outputs. Every boundary trajectory terminates,
with at most 23 successful maps and S-depth at most one. Once entry
occurs from width n>=16, stripping the 16-digit S block after j<=14
maps leaves initial center width n+j-16<=n-2. Strong induction gives

    S-depth(Q^t(C)) <= 1+max(0,floor((n-14)/2))

for every finite source width n and every defined t, including t=0.
This suffices to exclude all finite-width S growth cycles, even with
mixed return lengths. The complete finite basin, exact central
boundary, and strict width descent justify the unbounded conclusion.

The new literal counterexample is

    (117209275,15) -> (914886701,16)
      -> (70551203053,17) -> (1085861373077,18).

The final word begins S and has residual center (5,2). Unlike the
earlier width-16 counterexample to backward persistence, this actually
refutes the old inequality n>=16k. The replacement bound is deliberately
loose. It resolves this stationary architecture in base five, while
general base-five Q termination and the other eight critical odd bases
in the earlier range remain open.

### Every infinite quaternary Q orbit has eventual finite-period growth

The [normalization proof](quaternary-auxiliary-normalization.md) gives
an all-width decision algorithm for infinite Q survival. Let N strip
every exterior radial pair of sum two. Conditional padding gives
`Q((2)[c])=1 Q(c) 1`. If Q(c) fails, the padded output first has
outside pair sum three, then any defined successor has sum four and
fails. Hence adding k pairs extends a finite lifetime by at most 2k.
Infinite survival is therefore equivalent before and after stripping.

An exact inverse-carry invariant proves no actual Q image begins
`(2)^k(0,1)` for any k. The reachable states after initial output twos
stabilize at the sixteen states `(c,d,e,f,1-e+f)`. An output zero
then forces pending digit three, making a following output one
impossible, including the odd-center closure.

A complete necessary graph on three radial pairs has 686 carry
paths, 416 distinct edges, and 27 vertices admitting infinite paths.
Removed vertices have strict rank at most six. Every live two-edge
path starting without (0,1) ends with outside pair two. Exact closure
of all 240 short normalized centers handles widths below six:
235 explicitly terminate and five enter certified two-map growth.
Thus, on an infinite normalized orbit obtained from an actual image,

    width(N(Q^2(c))) <= width(c).

The qualification is essential: N(y) need not itself be a Q image.
Conditional padding proves that the normalized iterates are nevertheless
normalizations of actual later images, so the forbidden-prefix argument
continues to apply. Start at N(Q(C)); stop on an undefined inner map or
an increase in normalized width, certifying finite survival. A repeated
radial state certifies infinite survival using actual defined maps and
padding. The number of states before a decision is bounded by

    sum_(m=0)^N 7^floor(m/2)*4^(m mod 2),  N<=initial_width+1.

Every surviving normalized cycle removes exactly one pair per two
maps: its width cannot increase and must return to the same value.
If its period is p, some actual orbit term C satisfies

    radial(Q^(2p)(C))=(2)^p radial(C),
    Q^(2p)(Q(C))=1^p Q(C) 1^p.

The theorem allows any finite p>=1. It does not prove p=1 or universal
entry into the previous 41-state two-map language. A separate census
of 215,689 radial sources through width 12 checks every normalized
decision against direct literal failure or certified growth entry;
all observed cycles have p=1. The width-17 radial code 18759657 first
enters that language after ten maps, disproving the apparent five-map
transient from a smaller scout. An expanding inverse-automaton attempt
was stopped after entry bound four; no stabilization was inferred.
The remaining structural question is whether normalized cycles with
p>1 exist.

### Critical heads: exact failure branches and the base-122 exception

The [critical-head proof](critical-head-defects.md) treats the selected
heads A in bases 6,122,140, of lengths 2,17,23. Their last pair is
r=b/2-1 and their terminal state is (0,1,1,0,b-1). For center width
m, set M=b^m, `e,h=divmod(c+R_m(c),M)`, and z=h+R_m(h)+1. The
outer Q always exists. Its three branches have final head sums
r+b-1, r, and r+1 respectively for e=0, e=1 with z<M, and e=1 with
z>=M. Only the middle branch preserves A. The proof records the
complete literal flanks and centers, not just the radial effect.
Outer and inner source domains therefore must not be identified.

The exact Q-image residual language after A stabilizes immediately
in bases 122 and 140, and after four tail pairs in base six. Arbitrarily
many subsequent pairs b-1 preserve its four-state carry set. Their
literal digits are forced to high b-1 and low zero. The residual
center has width at least two and leading digit b-1; at width two its
low digit is any odd digit. Digits congruent to three modulo four are
extra entry possibilities relative to a one-digit critical-map image,
not a new continuation law.

A complete product of the Q transducer and the source-image recognizer
proves backward head persistence in bases 6 and 140. Within an actual
orbit, departure from A cannot be followed by recovery. The same
statement fails in base 122: the full proof records a literal orbit
of widths 35,36,37 whose middle prefix differs from A and final prefix
equals A, with residual center (1801088,3). This proves late entry,
not a departure-and-reentry cycle or infinite survival. Keeping A
still forces the critical map, which is equivalent to the raw core.
Independent checks reconstruct 3,507 product-layer states and all
three tail languages, replay 1,752 literal branch cases, and verify
both maps of the counterexample.

### Reproduction and remaining questions

```sh
python3 scripts/certify_odd_noncritical_growth.py
python3 scripts/validate_odd_noncritical_growth.py
python3 scripts/certify_five_critical_growth.py
python3 scripts/validate_five_critical_growth.py
python3 scripts/certify_quaternary_auxiliary_normalization.py
python3 scripts/validate_quaternary_auxiliary_normalization.py
python3 scripts/certify_critical_head_defects.py
python3 scripts/validate_critical_head_defects.py
python3 scripts/run_rigidity_tests.py
python3 scripts/audit_rigidity_checkpoint.py
python3 scripts/assemble_rigidity_checkpoint.py
python3 scripts/verify_rigidity_manifest.py
```

Regeneration is for reproducing this investigation in a working copy.
For a frozen checkpoint, run its final verifier without rewriting its
bound artifacts. The independent validators and written arguments
support the proof claims; byte integrity alone is not a mathematical
proof, and the proofs are not proof-assistant formalizations.

Next targets are the remaining critical odd bases, the existence or
exclusion of normalized quaternary periods above one, and recurrent
nonstationary phases in a base compatible with a Q-to-P head. Any
eventual ordinary Lychrel construction still needs one fixed finite
seed, valid source domains at every step, and ordinary palindrome
avoidance. The continuing research goal remains active.

### Completed rigidity regression and preservation

The completed [full regression](../results/rigidity_checkpoint_test_summary.json)
passes **838 tests** in **138.090 seconds** (141.811 seconds runner
wall time). The [complete log](../results/rigidity_checkpoint_tests.log)
records the run. All **696 Python sources**, **10 C++ sources**, and
**588 result inputs** have identical before/after hashes. The only
result exclusions are the four current integration outputs; all new
certificates and independent validation reports are included.

The audit checks all 1,212 frozen transport bindings and the new
source bindings, syntax, English script and control characters,
whitespace, and local links. Assembly requires the tested source and
result-input maps to match the audited bytes and rehashes the entire
audited inventory. The resulting manifest binds **135 proof documents**
and **399 artifacts**. A separate fresh verifier rehashes every final
manifest binding. The four mathematical packages have independently
checked certificates; the unbounded logical reductions are recorded
in their English proof documents.

## Closure checkpoint: critical odd basins, Q periods, and P temporal limits

This investigation begins from the frozen rigidity checkpoint
`results/rigidity_checkpoint_verification.json`, SHA-256
`7b7c56b30e906365ada7fe64fa5b09a3396b37a4327a355915a6d30965230273`.
Its 1,248 non-overview bindings are preserved. Only README.md and this
log are revised among bound files; all three proof packages and the
integration scripts are new. The preceding goal turn made verified
research progress. The continuing objective is still Lychrel exploration,
with other bases and provable structures prioritized.

### Complete critical odd basins without enumerating their words

The [critical odd proof](critical-odd-growth.md) closes the eight
remaining critical cases in the previous range. For every initial
width n and every defined Q iterate of positive stationary S-depth k,

    n >= K+(2L-R)(k-1),

where L is the root-word pair count. The constants are:

| Base | L | R | K | 2L-R |
| ---: | ---: | ---: | ---: | ---: |
| 51 | 36 | 6 | 71 | 66 |
| 65 | 68 | 2 | 136 | 134 |
| 75 | 52 | 2 | 104 | 102 |
| 113 | 58 | 2 | 116 | 114 |
| 141 | 136 | 2 | 272 | 270 |
| 147 | 42 | 2 | 84 | 82 |
| 173 | 88 | 2 | 176 | 174 |
| 185 | 84 | 2 | 168 | 166 |

For the complete necessary one-step prefix relation, define
`A_0={S}` and `A_(j+1)=Pre(A_j) minus {S}`. Each language contains
exactly those prefixes with a length-j path to S that has not already
visited S. The complete calculations prove A_R nonempty, A_(R+1)
empty, and S absent from Pre(A_j) for every j>=1 up to R. The union
H has Pre(H)=H. Thus actual sufficiently wide trajectories enter S
within R maps if they ever do, and cannot leave and later recover it.

Enumerating H as individual words would be impractical. A deterministic
acyclic automaton shares equal suffix languages, retaining all words
and carry choices exactly. The base-141 basin has
76,563,532,557,211,154,279,259,286,672,147,847,577,600 words in only
145 nodes. All eight basins, avoidance layers, and exact boundary
languages require 4,800 saved nodes. The validator reconstructs them
with forward column arithmetic, independently of the producer's
inverse input-sum calculation.

The central boundary is essential. At width 2L, H describes the full
radial word. Seven bases have no exact width-(2L-1) preimage. Base 51
has 19,243,600,969,728 width-71 boundary sources, but their exact
width-70 preimage language is empty. Therefore widths below K never
reach S. After first entry, persistent S padding transports the exact
inner Q dynamics. Stripping it after at most R maps reduces the
initial center width by at least 2L-R. Strong induction gives the
depth bound above. The exceptional base-51 initial width 71 leaves
a center of width at most six on first entry, below its threshold 71,
and is handled separately. No termination assumption on that center
is needed.

These results exclude all finite-center stationary S growth cycles,
including mixed block counts. Combined with the frozen noncritical
cases and base five, they cover all 58 odd bases through 201 with a
stationary Q root word. They do not classify arbitrary infinite Q
dynamics or all critical bases without a base bound.

The new base-51 counterexample starts at width 71 and reaches S after
six maps, at width 77. Its exact radial description, every integer
state, and independent literal replay are stored. It refutes the old
72-digits-per-block bound. A proposed 100-map small-center termination
shortcut also fails: source (8,1) in base 51 lasts 216 successful Q
maps. Empty inverse boundary languages replace that unsupported
shortcut in the proof.

A separate producer-only scout of critical odd bases from 7 through
1001 found 37 cases whose language computations completed. Base 767
has L=66, R=3, K=131, so base 51 is not the only exception to delay
two. The reproduction command and its explicit unvalidated status
are in the proof document. This scout is a lead for the next turn,
not an expansion of the independently verified eight-base theorem.

### Exact exclusion of normalized quaternary periods two and three

Let L_p contain precisely the finite radial C with every required map
defined and `radial(Q^(2p)(C))=(2)^p radial(C)`. The
[period-language proof](quaternary-period-exclusions.md) establishes
L_2=L_3=L_1 for all finite widths. A normalized cycle of least period
two or three would already be a one-block fixed growth return, so
those least periods are excluded.

Compose 2p exact Q carry transducers and retain a queue of p comparison
symbols, initially all twos. Each source pair requires the final
output to match the queue's first symbol, then shifts that pair into
the queue. At the middle, the remaining suffix grows by one digit per
Q copy; each newly created pair is propagated through every remaining
copy. This exact closure handles both parities and the empty source.
Ignoring these intermediate central pairs would give an incorrect
language.

Intersect this relation with rejection by the existing 41-state
two-map growth recognizer. Exhausted graphs have 2,866 states and
3,586 edges for p=2, and 54,836 states and 65,850 edges for p=3.
All 22 and 42 accepting state/center labels respectively already
belong to L_1. The checker reconstructs every edge and center mask
with a different recursive middle procedure. Conversely, exact
padding gives L_1 contained in every L_p. A separate direct arithmetic
control checks all 30,812 radial sources through width ten for each
period; each language accepts 29 of them.

No exclusion of periods four or greater follows, including composite
period six. A period-four scout stopped with 1,000,060 discovered
states and 134,364 still unprocessed. Necessary normalized prefix
relations also have nontrivial components already at radius three,
including {041,043} and {140,141,142}; these need not close at a
finite center. Neither failed route proves an actual longer cycle.

A modular route supplies only a weak condition. For literal cycle
phases satisfying Q^2(Y)=1 Z 1 at common width n, reversal modulo 15
gives Z=10Y for even n and Z=10Y+6 for odd n. Both residue maps are
idempotent, so cycles have constant residues 0,5,10 or 1,6,11
respectively. This does not force the centers themselves to agree.

### Coordinatewise P limits and a stronger embedding obstruction

The [temporal-limit proof](quaternary-temporal-limits.md) removes the
periodic-head assumption from the earlier base-four obstruction.
For every infinite retained-width P orbit, each fixed radial symbol
eventually becomes constant. This is a necessary property of a
hypothetical infinite finite-seed P orbit, not an existence proof.

The same five local classes R,T,B,E,F have complete seven-symbol
relations with no nontrivial strongly connected components. Any
infinite temporal walk in one class therefore eventually stays on
one symbol. The complete self-loop transitions are

    R--1-->B, R--2-->E, R--3-->T,
    E--1-->F, F--3-->F, F--4-->R.

Start at the actual P roots in R. Once a fixed-depth symbol stabilizes,
all sufficiently late inward carry states belong to the single next
class in this table. Induction applies at the next depth, whose pairs
exist eventually because retained width grows. T and B cannot occur
as eventual classes because they admit no infinite symbol walk.
The remaining limit graph is therefore

    R--2-->E--1-->F, F--3-->F, F--4-->R.

Its rays comprise blocks `21 3^a 4`, possibly followed by `21 3^infinity`.
They contain no consecutive fours. The theorem gives no common
stabilization time for the whole growing word and does not show that
each admissible ray has a finite-seed realization.

Now suppose an infinite P orbit, at unbounded selected times, began
with heads of length h_j<=L followed by unbounded all-four blocks.
On a subsequence the block lengths exceed L+2. Fixed radial positions
L and L+1 would then both equal four after they have stabilized,
contradicting the limiting graph. No temporal periodicity, fixed head
length, or bound on time gaps is needed.

The frozen Q normalization theorem gives some finite p and literal
phase Y with Q^(2p)(Y)=1^p Y 1^p. Exact conditional padding gives
the same growing exterior at every residual phase. Thus every infinite
Q orbit has a growing radial-two prefix along all sufficiently late
times. Digit complement changes this to radial fours. No unbounded
sequence of those Q iterates can occur as complementary centers
behind uniformly bounded radial heads at unbounded times of an
infinite P orbit. This covers all infinite Q seeds, not only the
all-ones center, and permits aperiodic heads and infinitely-often
embedding. Unbounded moving heads and different encodings remain open.

The independent checker reconstructs all 56 local edges, all five
symbol graphs, their ranks, and the complete loop-class transitions.
Additional complete prefix controls cover 19,607 vertices and 23,811
edges across radii one through five. These controls are separate
from the written nonperiodic induction and the two-position
contradiction. An independent mathematical review found no gap in
the time/depth quantifiers or the use of every Q phase.

### Reproduction and next research boundary

```sh
python3 scripts/certify_critical_odd_growth.py
python3 scripts/validate_critical_odd_growth.py
python3 scripts/certify_quaternary_period_exclusions.py
python3 scripts/validate_quaternary_period_exclusions.py
python3 scripts/certify_quaternary_temporal_limits.py
python3 scripts/validate_quaternary_temporal_limits.py
python3 scripts/run_closure_tests.py
python3 scripts/audit_closure_checkpoint.py
python3 scripts/assemble_closure_checkpoint.py
python3 scripts/verify_closure_manifest.py
```

Use a working copy for regeneration. Once the checkpoint is frozen,
its final verifier can rehash it without rewriting any bound artifact.
The written arguments are supported by independently rebuilt finite
premises, not proof-assistant formalizations. No new ordinary Lychrel
existence or nonexistence theorem, or novelty claim, is made.

Next directions are a base-unbounded critical odd invariant, additional
verified cases such as 767, longer normalized quaternary periods, and
nonstationary centers in a base with a compatible Q-to-P head. An
ordinary Lychrel construction still requires one fixed finite seed,
valid domains throughout, and ordinary palindrome avoidance. The
continuing exploration goal remains active.

### Completed closure regression and preservation

The completed [full regression](../results/closure_checkpoint_test_summary.json)
passes **861 tests** in **140.157 seconds** (144.234 seconds runner
wall time). Its [complete log](../results/closure_checkpoint_tests.log)
records every test. All **712 Python sources**, **10 C++ sources**, and
**598 result inputs** have identical before/after hashes. Only the four
current integration outputs are excluded from the result-input snapshot.

The current checkpoint preserves all 1,248 frozen rigidity bindings.
The repository audit checks source bindings, syntax, English script
and control characters, whitespace, and local links. Assembly freshly
rehashes the audited inventory, requires its source and result-input
maps to equal those used by the regression, and binds **138 proof
documents** and **409 artifacts**. A separate fresh final verifier
checks every manifest binding. These integrity checks supplement the
independent finite-premise validators and written mathematical proofs.

## Uniform predecessor structure and quantitative growth checkpoint

This continuation preserves the closure checkpoint and all 1,277 of its
non-overview bindings. New proofs, implementations and certificates are
separate files. The research goal remains active; all results concern
explicit auxiliary dynamics, with no new ordinary Lychrel claim.

### A base-unbounded one-step language theorem

The [odd stationary predecessor proof](odd-stationary-preimages.md)
replaces the critical product-language approximation by an exact binary
description. In every odd base b=2m+1 admitting a stationary Q root word
S, the predecessor symbol at position i is

    x_i=s_i+m*(f_i+d_i-1),  f_i in {0,1}.

At a critical A phase, a middle bit one forces both neighbors to one;
at a critical D phase, a middle bit zero forces both neighbors to zero.
The critical triples are disjoint and interior. Each allows five of its
eight patterns, so with q critical phases and L radial pairs,

    |Pre(S)|=5^q*2^(L-3q),  q in {0,1,2}.

The main intermediate invariant is normalized pending digit
rho=p+e-f. Every inverse column emitting S satisfies rho=r=k+d-c
and has the stationary first carries. The identity
rho'+rho=y+(b+1)(E-f), together with digit bounds, forces E=f.
The remaining parity and digit conditions give the symbol formula and
precisely the critical neighbor rules. This uniformly includes the
critical cases where the earlier independent-symbol product was too big.

All terminal boundaries have the merging form (0,0,e,f,1-e+f), so the
two-branch center transport also holds in all these bases. A direct
width-(2L-1) S entry would require an even integer to equal one and is
impossible. Later S entry from that width is not excluded by this parity
argument; the base-five and base-51 delayed examples remain valid.

The separate integer elimination checker verifies 512 necessity cases,
128 sufficiency cases and 3,200 forbidden parameter systems without a
base cutoff. Complete finite language controls cover all 58 positive
odd bases through 201 and base 767, using 2,253 saved nodes. The proof
does not infer a temporal rank from the number of critical sites: bases
five and 51 both have two sites but ranks 14 and six, while base 767
has one site and rank three. Repeated preimages remain the next issue.

### Base 767: exact centers improve a necessary-prefix threshold

The [base-767 proof](base767-growth.md) independently certifies the
exception previously seen only in the scout. Its root length is L=66
and its maximum necessary first-entry delay is R=3. The avoiding layers
A_0 through A_4 contain respectively

    1, 46116860184273879039, 41505174165846491136,
    147573952589676412928, 0.

The complete backward basin H has 235195986939796783104 words.
Its width-131 finite preimage has 73786976294838206464 sources, but
the next preimage at width 130 is empty. These layers and boundaries
use only 483 saved nodes.

Trying the least boundary word as a witness failed: after entering
the necessary basin, its actual next prefix leaves the basin. The
proof document records its exact radial source. This motivated a
stronger check. Any width-131 source that eventually reaches S must
first do so at time 1,2,3 or 4. Exact preimages of the full target
language S with arbitrary remaining center are empty at all four
horizons. Their saved targets and intermediate languages use 753 nodes.

Thus the all-width theorem improves the scout's threshold 131 to

    S-depth k>=1 implies initial_width>=132+129(k-1).

Strip S at first entry; the actual center width drops by at least
132-3=129. Strong induction proves the bound at every defined time,
excluding mixed-block growth cycles too. General Q termination in
base 767 is still open. Independent validation reconstructs every
language with forward columns and exact middle equations, and obtains
S directly from the returning fixed-label carry graph.

### Completing the quaternary period-four graph

The [period-four proof](quaternary-period-four.md) establishes L_4=L_1
at every finite retained width. The complete eight-Q product has
1,094,574 reachable states, 1,271,500 labelled edges and 78 accepting
state/center combinations. None accepts outside the frozen L_1 DFA.
The saved certificate contains the full graph, not just these counts.

Packed carry rows and compiled integer arithmetic make the exhaustive
construction practical. The independent Python checker reconstructs
every outgoing edge, every even/odd center closure, all 256 roots and
all-state reachability. It closes centers by deleting one layer at a
time, while the producer advances complete growing middle suffixes.
Direct eight-map arithmetic agrees on all 30,812 radial sources
through width ten, of which 29 are accepted.

The old million-state cutoff remains documented in its frozen note.
It supplied no theorem; the new exhausted graph supplies the missing
all-width inclusion. Combined with the previous results, normalized
least periods two, three and four are excluded. Least periods at least
five remain open; exclusion of divisors does not exclude their multiples.

A separately [documented period-five scout](quaternary-period-five-scout.md)
exhausted 21,453,810 states and 25,090,800 edges, with 144 accepting
center labels and none reported outside L_1. It finished below its
30-million-state cap, but saved no complete graph and has no independent
period-five certificate. Its executed C++ source and commands are kept
for continuation. This is a computational lead, not a period-five theorem.

### A potential bounds changes and moving-head observations

The [quantitative temporal proof](quaternary-temporal-potential.md)
strengthens coordinatewise convergence to a bound on the number of
changes, including finite trajectories. The five local symbol graphs
are acyclic after deleting self-loops. Weight each self-loop by the
previous-radius bound for its inward carry class. The maximum weighted
strict path gives a recursive integer potential. On a changed first
symbol its offset drops by more than the largest possible suffix
potential; on an unchanged first symbol the induction moves inward.

For actual P roots the bound is

    A_0=0, A_1=3, A_2=7, A_3=9,
    A_r=A_(r-1)+A_(r-3)+2, r>=4.

No self-loop radial word can contain 44. Therefore selected successful
source times with 44 after at most L head pairs satisfy

    N(L)<=A_(L+2)+max(0,2L+4-initial_width).

The second term covers early sources too short to have the whole fixed
prefix. Counting a final source whose next map is undefined needs one
extra allowance. These details are explicit in the proof and tests.

For lambda>1 satisfying lambda^3=lambda^2+1,
A_r<=9*lambda^(r-2)-2. Hence the largest head M_N among the first N
observations satisfies liminf M_N/log(N)>=1/log(lambda), approximately
2.616. This concerns observation count, even at irregular selected
times. It is not a bound on each nonmonotone head or on elapsed time.
The frozen finite family (001)^k 2 (312)^k illustrates arbitrarily
late outer changes despite a radius-one change bound of three.

Independent checks reconstruct the 56 local edges and symbolic weighted
path envelopes. Complete prefix controls through radius five cover
23,811 edges; 65 rank-table rows and eight literal delayed-change
examples check the implementation separately from the all-radius proof.
Unbounded heads that satisfy the inequality and other encodings remain
open routes.

### Reproduction

```sh
python3 scripts/certify_odd_stationary_preimages.py
python3 scripts/validate_odd_stationary_preimages.py
python3 scripts/certify_base767_growth.py
python3 scripts/validate_base767_growth.py
python3 scripts/certify_quaternary_period_four.py
python3 scripts/validate_quaternary_period_four.py
python3 scripts/certify_quaternary_temporal_potential.py
python3 scripts/validate_quaternary_temporal_potential.py
python3 scripts/run_structure_tests.py
python3 scripts/audit_structure_checkpoint.py
python3 scripts/assemble_structure_checkpoint.py
python3 scripts/verify_structure_manifest.py
```

Regenerate in a working copy after this checkpoint is frozen. Written
unbounded proofs, independent finite-premise validation, regression and
file-integrity checks are complementary evidence; none is described as
a proof-assistant formalization or a novelty claim.

Independent mathematical review also checked the uniform odd proof's
endpoint wrapping, all four merging boundaries, the absence of cyclic
triple overlap, and injectivity of the bit encoding. A separate review
reconstructed the base-767 target counts 1,767,1533,1175811 and all four
empty entry languages, and checked the completeness of the time horizon
and the strong width induction. No material gap was found. These reviews
supplement the independent arithmetic checkers rather than replace them.

### Completed structure regression and preservation

The [full regression](../results/structure_checkpoint_test_summary.json)
passes **889 tests** in **154.038 seconds**
(158.324 seconds runner wall time). The
[complete test log](../results/structure_checkpoint_tests.log) records every
case. All **731 Python sources**, **12 C++ sources** and
**610 result inputs** retain identical before/after hashes.
Only the four current integration outputs are excluded from the result
input snapshot.

The structure checkpoint preserves all **1,277 frozen non-overview
bindings** of the closure checkpoint. Its repository audit checks syntax,
English script and control characters, whitespace, local links and
current source bindings. Assembly requires the audited source and result
input maps to equal those tested and freshly rehashes the full inventory.
The new manifest binds **143 proof and research documents** and
**421 artifacts**. A separate final verifier rehashes each manifest
binding without relying on audit caches.

## Repeated-preimage strips, exact image restrictions, and head recurrence

This continuation preserves the structure checkpoint and all 1,315
non-overview bindings. It advances the requested search for provable
other-base structures, while retaining the distinction between auxiliary
Q/P dynamics and ordinary reverse-and-add.

### Uniform control of the second odd-base predecessor

The [three-height proof](odd-repeated-preimage-strips.md) controls one
further inverse composition beyond the binary description of Pre(S).
For an arbitrary prescribed output word, normalized pending value
rho=p+e-f has its residue determined by alternating prefix sums modulo
b+1. Its range [-1,b] allows at most sixteen carry states at each phase,
even at the doubled-lift residue b.

Away from target residues 0,b-1,b, both crossed carry equalities hold:
the new low first carry equals the old high first carry, and similarly
for the second addition. Odd-base parity determines the other first
carry. The residue test alone is insufficient: exact lift and digit
conditions remain necessary. The proof records the base-five output
[8] as a counterexample to dropping the lift equation.

For a one-step predecessor y_i=s_i+m*(f_i+d_i-1), define

    h_0=0,  h_(i+1)=f_i+d_i-1-h_i.

Any inverse path reading this language has h_i in {-1,0,1}. Escaping to
-2 or +2 makes the low output digit illegal except at A(k=0) or
D(k=2m). At those endpoints the preceding critical triple forces the
opposite bit, excluding the escape. This uses the exact neighbor rules;
omitting them would leave a real gap in the argument.

The resulting exact NFA has at most 192 states per spatial phase, or
384 with a flag excluding S as the intermediate word. This is a linear
NFA-size bound in root length, with no bound on the base. It is not a
bound on determinization or on the number of temporal inverse steps.
Every possible carry switch lies at a target modular coordinate w with

    4w in {+/-3,+/-5,+/-6,+/-7,+/-9,+/-11} modulo 2b+7.

Thus at most twelve target phases per root block can switch; second
carry switches require the smaller set {+/-5,+/-7}. These are necessary
landmarks, not existence or temporal-rank criteria. Accepted first-carry
switches in bases 75 and 147 coexist with their proven entry rank two,
disproving an attempted prediction of larger delays from a switch alone.

### Genuine delayed entry at every width above 132

The [sharp base-767 family](base767-sharp-delay.md) removes a remaining
uncertainty about that base's rank-three prefix basin. Its fixed 66-pair
outer word U surrounds the base-767 digit 142 repeated m times. For
every m>=1, the first three Q maps exist, neither of the first two
images carries S, and the third does. The initial width is 132+m.

The complete three-layer exterior transducer leaves eight carry stacks
with both earlier-entry exclusion flags set. Feeding the repeated
center pair sum 284 gives subset sizes 8,64,64,64,64,64; the last two
sets are exactly equal. Exact even and odd middle closure accepts all
positive center lengths, so fixed-point induction proves the family
without extrapolating from a finite list of lengths.

Separately, a 772-node exact finite-language certificate proves that no
width-132 source first enters S at time three. The counts for times
zero through three are

    1,46116860184273879039,23058430092136939520,0.

The frozen exclusion below width 132 then proves that width 133 is
minimal. This gives arbitrarily wide exact finite transients; it does
not overcome the stationary-growth obstruction or prove infinite Q
survival. The proof preserves discovery counts at width 133, the
interrupted wider scout, and the failed single-symbol rank route
6->5->4->2->6 in the relaxed base-nine root relation.

### Exact quaternary normalized images and a rank obstruction

The [normalized-image proof](quaternary-normalized-images.md) characterizes
all radial words N(Q(C)) by an exact 234-state complete DFA. Carry sets
after k prescribed exterior output twos have sizes 2,4,8,16 and stabilize
at k=3. The saturated set is

    {(c,d,e,f,1-e+f): c,d,e,f in {0,1}}.

Each state in this set is reachable after exactly three twos. Exact
middle closure therefore gives both necessity and sufficiency: any
accepted normalized word W has a source of width width(W)+5 producing
three exterior twos followed by W. Positive-width parity cases and the
empty word are handled separately. The even word 0402 has no image
predecessor with zero, one or two padding pairs, establishing sharpness.

The exact image restriction is stronger than the earlier forbidden01
test, but does not rescue a simple three-symbol potential. Actual
same-width normalized Q-squared maps on normalized-image sources include

    1414 -> 1402,       14021 -> 14114.

Their projected first-three-symbol changes are opposite, so no potential
depending only on those symbols strictly decreases on every such change.
These are different full centers, not a temporal two-cycle. Deeper
context, width, annotations, or restrictions specific to recurrent
centers remain possible. General normalized-period collapse is open.

### The base-122 critical head cannot be revisited after departure

The [base-122 basin proof](base122-head-basin.md) makes a direct restriction
on a base compatible with the fixed Q-to-P head construction. For the
selected 17-pair critical head A, complete avoiding predecessor layers
have counts

    1,49151,73728,327680,868352,0.

Their union H has 1,318,912 words, uses 159 DAG nodes, and satisfies
Pre(H)=H. A belongs to the preimage of the singleton layer only. These
exact identities prove first entry by time four at widths at least 34
and prohibit departure followed by recovery at any later time.

The necessary width-33 boundary has 356,352 radial sources. Its complete
Q image contains only eleven radial words. Independent finite preimage
coverage verifies that no boundary source or image is omitted; literal
traces show every image leaves H in at most three further maps without
A. Thus no initial source of width below 34 ever acquires A. An exact
width-38 source first reaches A on its fourth map, making the delay
bound sharp. The same intermediate prefix can enter or leave the basin
depending on its center; the proof records the contrasting examples.

Consequently A-occurrence times form a single interval. Infinite
recurrence forces eventual permanent A and hence the frozen critical
center dynamics. Their exact conjugacy to the raw core proves that an
infinite Q orbit with infinitely many A occurrences exists exactly when
an infinite raw-core orbit exists in base 122. Repeatedly leaving and
returning to this head cannot supply an easier construction. Eventual
avoidance of A is still an open alternative.

The capped forward graph and the finite five-map boundary census are
recorded as discovery controls only. The backward closure and complete
eleven-image reduction supply the all-time proof.

### Reproduction and next step

```sh
python3 scripts/certify_odd_repeated_preimage_strips.py
python3 scripts/validate_odd_repeated_preimage_strips.py
python3 scripts/certify_base767_sharp_delay.py
python3 scripts/validate_base767_sharp_delay.py
python3 scripts/certify_quaternary_normalized_images.py
python3 scripts/validate_quaternary_normalized_images.py
python3 scripts/certify_base122_head_basin.py
python3 scripts/validate_base122_head_basin.py
python3 scripts/run_recurrence_tests.py
python3 scripts/audit_recurrence_checkpoint.py
python3 scripts/assemble_recurrence_checkpoint.py
python3 scripts/verify_recurrence_manifest.py
```

The next primary question is arbitrary-depth inverse composition across
the finite landmark set. The quaternary exact image language and the
base-122 no-return theorem constrain complementary construction routes.
No ordinary Lychrel existence theorem or novelty claim is made. This
research goal remains active. Regeneration after checkpoint freeze must
use a working copy so previous source and evidence bytes remain intact.

Independent mathematical review re-derived the odd-base carry equations,
both exceptional endpoint contradictions, the exact NFA acceptance
condition, and the twelve target-phase landmarks. The critical triples
are internal to the reference word, so every delayed triple check has
completed before final acceptance. The review also checked that the
192-state bound concerns nondeterministic spatial layers only. A separate
review of the base-767 family checked both central parities, the exact
subset fixed point, and the minimal-width language certificate. No gap
was identified in either review. The finite control cases remain
implementation checks separate from the unbounded induction arguments.

The complete regression passes **918 tests** in 157.349 unittest seconds
(161.69018767215312 seconds measured by the runner). All 751 Python
sources, 12 auxiliary C++ sources, and 622 result inputs retained their
bytes throughout the run. The new recurrence checkpoint binds 147 proof
and research documents and 433 artifacts, and preserves all 1,315
non-overview bindings of the frozen structure checkpoint. The final
assembly requires a fresh repository audit and unchanged input inventory;
its separate verifier rehashes every manifest binding. Only the two
overview documents were revised among the previous checkpoint's bindings.

## Recurrent interfaces, exact lifts, and the all-period quaternary theorem

The preceding recurrence checkpoint is frozen at
`results/recurrence_checkpoint_verification.json`, SHA-256
`03a54a053f2753ef27956b10c388971f9250686c4578aab99c2a013be6db6c36`.
This stage adds four research packages, preserving all 1,351 non-overview
bindings. Only README.md and this experiment log are revised among those
bindings. The continuing exploration goal remains active.

### Exact second-layer lifts and four critical interfaces

The [live-strip refinement](odd-live-preimage-strips.md) promotes the
normalized-pending congruence to an integer equality on complete paths
in every qualifying odd base above five. Define

    q_i=(rho_i-r_i-m*h_i)/(b+1).

The raw columns give q_(i+1)=E_i-f_i-q_i and q_0=0. At the first second
carry switch, q becomes +1 or -1. The only resulting states have
(r,h,p)=(m-1,-1,b-1) or (m+1,1,0). At the former reference phase the
next required output is less than b-1; at the latter it is greater than
b-1. Subtracting the pending digit makes the next low digit illegal.
Thus the first switch cannot have a successor. This uses sixteen exact
unbounded affine inequalities, separately reconstructed by the checker.

The final root has r=1, so only base five can place such a switch at
final acceptance. Its unrestricted language has 368 words, versus 240
when second switches are removed; with intermediate S excluded, the
counts are 268 and 140. Both differences are genuine 128-word exceptions,
not a finite-center existence claim.

For b>5, q stays zero and rho=r+m*h exactly. First switches then require
rho in {0,2m}, hence reference r in {0,m,2m}. The possible target phases
are precisely critical reference phases and their immediate successors:
4w lies in +/-{3,6}, at most four sites. An initially retained eight-site
filter included modular-wrap values m-2 and m+2 unnecessarily; independent
review removed them using the exact equality. The NFA bound improves from
192 to 160 states per phase, or from 384 to 320 with intermediate avoidance.

Complete implementation controls cover 322 qualifying odd bases through
1001 and both flags, yielding 644 graphs. Fifty-three bases contain
reachable second switches, but every nonterminal switch is a dead end;
only the fourteen saved accepting edge instances in base five survive
final acceptance. These bounded checks are not the proof for all bases.

### Deeper composition requires a different invariant

The [deeper transfer engine](odd-deeper-preimage-transfer.md) composes
exact finite NFAs and preserves every intermediate word and carry row.
It explicitly defines B_2=Pre(Pre(S) minus {S}) and
B_d=Pre(B_(d-1) minus {S}); exclusion of outer S is checked separately
in the finite controls. All 38 critical positive odd bases through 1001
have complete third-layer graphs. Only 5,51,767 remain nonempty in this
range. Extra products recheck emptiness at depth seven in base 51 and
depth four in base 767. This remains a bounded census.

A real finite orbit disproves extending the old three heights unchanged.
Start from the width-74 third iterate of the frozen six-map base-51
witness. It reaches S in three more maps, but its first carry row at
zero-based pair 26 has target r=25 and rho=13. The difference is
40 modulo 52, outside {0,25,27}. Complete integer states and digit-array
replay establish that this counterexample has an actual finite center.

A distinct complete fourth-preimage path in base 51 switches at target
coordinate 4w=10 modulo 109, outside the old twelve sites. That witness
has no asserted finite-center realization. A bounded center closure
attempt through width three found none; the width-four attempt was not
completed. The proof keeps these two different witness scopes explicit.

### All quaternary periods collapse to exact two-map growth

The [new quaternary theorem](quaternary-period-collapse.md) proves that
every finite normalized Q-squared cycle is fixed. Together with the
frozen normalization theorem, every infinite finite-seed Q orbit
therefore eventually enters L1, and Lp=L1 for every positive integer p.
After a sufficiently late actual term E,

    Q^(2j)(E)=1^j E 1^j,
    Q^(2j+1)(E)=1^j Q(E) 1^j,   j>=0.

The proof retains a source lookahead pair and two full Q carry rows.
Each interface vertex denotes a distinct radial prefix within that
profile occurrence. Reading one more pair extends both endpoint words.
Every actual temporal cycle stays inside one recurrent prefix component,
including a singleton self-loop; complete internal carry arcs are retained.
Canonical profile reuse preserves the injective dictionary for each
occurrence. This establishes a spatial induction, not a period cutoff.

The interface system closes after 26 profiles with 2,070 carry arcs.
Its largest component has fifteen prefix vertices; discovery depth eight
is not a width bound. At the last pair, exact even and odd center equations
produce 52 terminal graphs. Their 643 edges contain seventy self-loops;
after removing those loops every terminal graph is acyclic. Terminal
vertices encode full radial words injectively, including odd central
digits, so a constant terminal walk cannot hide a nontrivial finite cycle.
Widths zero through three are handled by all 35 normalized radial sources.

The Lp=L1 conclusion at the original source needs more than eventual
entry. A source in Lp is infinite by padding induction. Removing its
initial stationary pairs preserves infinite survival, hence every required
inner domain. The padded return can then be cancelled to give a normalized
cycle at the original normalized center. Period collapse forces its one-
block return, and restoring padding proves membership in L1.

The producer and validator use independent carry arithmetic, SCC
algorithms, and terminal acyclicity checks. Two mathematical reviews found
no gap in the occurrence dictionaries, singleton retention, parity closures,
or cancellation argument. A separate complete census of 26,411 normalized
states through width ten is an implementation control only. Q remains an
auxiliary map; the ordinary reverse-and-add embedding obstruction remains.

### Temporal restrictions in compatible bases

The [compatible-head proof](compatible-temporal-heads.md) reconstructs
complete temporal carry graphs in base 122 for periods two and three.
A successful two-map segment returning the first fifty radial pairs, or
three-map segment returning the first thirty-six, must carry the selected
critical head A at every phase. After its seventeen pairs, all mismatching
states have maximum remaining ranks 32 or 18; this proves the finite
forcing radii without any bound on the remaining center width.

The live graphs are diagonal and share the stationary grammar
(A 121^k B)*, with optional terminal A followed by infinitely many 121s.
Coordinatewise eventual period two or three therefore forces eventual A
and raw-core persistence. The converse periodic-limit statement is not
claimed. The attempted period-four graph remained capped and incomplete.

Base 26 instead has genuine nonstationary period-two necessary rays.
The saved eleven-pair cycle induces exact generalized center maps, with
both overflow conditions retained. A producer-only C++ scout examines
10,418,409 radial sources through width eight and finds no selected
22-map one-block growth return. Some centers survive the full 22 maps;
survival to this cap does not establish a return or an infinite orbit.
Its JSONL output and C++ source are retained and bound. A necessary
preimage calculation also permits return after departure, so the base-122
permanent-departure argument cannot simply be copied to this boundary.

### Reproduction and next research questions

```sh
python3 scripts/certify_odd_live_preimage_strips.py
python3 scripts/validate_odd_live_preimage_strips.py
python3 scripts/certify_odd_deeper_preimage_transfer.py
python3 scripts/validate_odd_deeper_preimage_transfer.py
python3 scripts/certify_quaternary_period_collapse.py
python3 scripts/validate_quaternary_period_collapse.py
python3 scripts/certify_compatible_temporal_heads.py
python3 scripts/validate_compatible_temporal_heads.py
python3 scripts/run_interface_tests.py
python3 scripts/audit_interface_checkpoint.py
python3 scripts/assemble_interface_checkpoint.py
python3 scripts/verify_interface_manifest.py
```

The next primary questions are a replacement invariant for deeper odd
preimages and transfer of the recurrent-interface construction to bases
with useful ordinary reverse-and-add embeddings. The base-26 necessary
rays need actual finite centers; the base-122 higher-period route remains
open. No new ordinary Lychrel number or novelty claim is made. Regeneration
of frozen package artifacts must use a working copy.

### Completed interface regression and preservation

The [full regression](../results/interface_checkpoint_test_summary.json)
passes **947 tests** in **161.262 unittest seconds** (**165.79346410604194
seconds** measured by the runner). All **771 Python sources**, **13 C++
sources**, and **635 result inputs** are byte-identical before and after
the run. The C++ binding records source integrity; the new base-26 scout
remains producer-only bounded evidence, not an independently certified
census or a premise of the unbounded theorems.

The interface audit and assembly scripts preserve all **1,351 non-overview
bindings** of the frozen recurrence checkpoint. Only README.md and this
experiment log are revised among its bound files. The new manifest
includes **151 proof and research documents** and **446 artifacts**.
Assembly requires the tested source and result-input maps to match the
audited bytes, rehashes the entire audited inventory, and rejects stale
files. The final independent verifier rehashes every manifest binding.
These integrity checks complement the package validators and mathematical
proofs; passing tests alone is not an infinite-orbit proof.

## Full center boundaries and higher temporal periods

### Both terminal carries in base 26

The [center-boundary derivation](compatible-center-returns.md) revisits
the finite cut of the selected eleven-pair nonstationary block. Complete
carry paths end at either (0,0,0,f,12+f) or (1,0,0,f,f), with f=0,1.
The coefficient k-f is independent of f, so the two second-overflow
domains combine exactly. The full alternating maps are

    F0(c,n)=12M+h+R_n(h),  h=c+R_n(c)<M,
    F1(c,n)=h+R_n(h),     h=c+R_n(c)+1<M,     M=26^n.

The earlier selected G maps imposed f=1 at every inner step. They are
valid restrictions, but miss finite centers such as F0(0,0)=(12,1).
Eight complete carry paths prove the exact head and padding identities
with both branches. In particular the outer spatial block uses f=1,
while the inner center's actual f is allowed to be either value.

This supplies a sufficient finite-center target beyond a single fixed
point: a directed cycle of actual 22k-map returns, stripping k spatial
blocks on each edge, can use different positive k values and different
residual centers. Conditional padding transports every existing exterior
block, so repeating the cycle yields one infinite F orbit and an embedded
finite-seed Q orbit. No such cycle is constructed.

Modulo 25, every return edge preserves the center value modulo five.
Its residual value is c+5k(3c-1) in phase zero or c+15kc in phase one,
modulo 25. Summing around a cycle proves that a total block count not
divisible by five forces c=2 or c=0 modulo five, respectively. Five-block
cycles evade this filter. For odd retained widths, reversal modulo 27
and the alternating block sums 0,24 force every returned center to be
0 or 12 modulo 27. The proof explicitly avoids applying this radial
argument to even widths, where opposite digit differences matter.

Independent digit arrays reconstruct all 8,010 sources through width
four across both phases, all failure-time counts, and 16,020 transport
identities with both exterior digit splits. Maximum successful-map
counts are 3,13,7,24,30 in phase zero and 0,8,13,31,37 in phase one.
No selected return or cap survivor occurs. These finite checks support
implementation; the carry transport and residue proofs have no width
or return-period bound.

The bounded solver formulation also keeps both terminal branches and
uses six-bit equations whose two sides never exceed 51. Small widths
zero and one (fixed return), and width three (any residual center),
report UNSAT. One-block queries at phase-zero widths 8,12,24 and
phase-one width 16, plus a phase-zero width-eight five-block query,
return unknown at ten seconds. These answers, exact query hashes, and
the earlier restricted one-second failures are recorded. No UNSAT
response is used as an independently certified theorem premise.

A further exact consequence of the two-branch paths connects the broad
and narrow problems. Although both f values can occur at the inner cut,
only f=1 can start the outer selected spatial block. Prefixing one block
therefore embeds every broad orbit into a narrow orbit, adding exactly
22 retained digits. The block changes phase and persists at every step.
It also preserves every positive-block return edge and any mixed-block
cycle: Sp Sp^k D=Sp^k Sp D. The reverse existence implications follow
from the narrow maps being restrictions. Thus broad and narrow finite-seed
infinite existence, as well as growth-return cycle existence, are
equivalent when width is unrestricted. Their bounded censuses are not
equivalent. The separately proved one-pair stripping law extends the
infinite-existence equivalence to the A/B system. This deduction was
checked against the complete carry paths and literal padded domains.

### Exact exterior reduction and the failure of repeated rigidity

The [recurrent-center proof](base26-recurrent-centers.md) reconstructs
three complete carry-labelled exterior relations. The narrow graph has
103 labelled edges and one cycle, phase-zero 16 to phase-one 20 and back.
Neither cycle vertex has any other predecessor. Every other symbol has
finite rank at most five; an actual width-two value 17 attains five
successful maps outside the stable cycle. Thus six maps force the stable
exterior at every width with a disjoint pair. All 54 smaller phase/source
cases are separately exhausted.

On the stable branch, stripping one pair produces

    A(c)=7M+h+R(h)+1,  h=c+R(c)-M>=0,
    B(c)=15M+h+R(h)+1, h=c+R(c)<M.

Both second-overflow cases are retained. The surrounding narrow map
can succeed while the stable output branch fails, so the equivalence
explicitly includes the output exterior. Unique predecessors force
every step of a positive 22k-map fixed growth return to be stable.
Removing that pair rotates the eleven-pair block, giving an exact
all-width, all-positive-k reduction to A/B. The same identities give
equivalence of infinite finite-seed persistence.

A width-five literal source with digits [16,25,4,15,0] survives 22 narrow
maps with the stable first pair. Its second pair at even times is
40,38,32,32,33,38,31,30,25,31,28,40. Equal endpoints therefore do not
force the next coordinate to be stationary. This actual finite witness
blocks an attempted pair-by-pair rigidity induction. The broad graph
instead has 17 live phase-symbol vertices; every infinite path enters
its ten-vertex cyclic component within three maps. Its five-symbol
phase-zero relation is recorded, with no finite-center realization
inferred. Independent checks include 2,808 stripping controls and all
three literal counterexamples.

### Period four creates a new compatible center route

The [base-122 period-four proof](compatible-higher-periods.md) completes
the graph beyond the earlier state caps: 10,764,699 states and 10,769,116
edges. There are 2,044 live states and 2,065 live edges; 2,036 edges have
unequal temporal symbols. Complete independent column enumeration
reconstructs every state, edge, and rank. The two engines deliberately
share canonical traversal, rank and serialization conventions, so the
documentation claims independent carry arithmetic rather than independent
graph algorithms. Temporary canonical arrays occupy 301,482,260 bytes;
the saved certificate keeps their digest and the full live graph.

At spatial depth seventeen, only three of 7,361 vertices are live and
the remaining ranks are at most 49. Therefore a successful four-map
return of the first 67 pairs forces the phase-head patterns (A,A,A,A),
(V,W,V,W), or its temporal swap. The global dead rank 186 gives a uniform
margin: an endpoint-prefix return through R+187 pairs forces its first
R carry edges to be live. Radius 231 therefore fixes all 44 head pairs
and their actual boundary carries on the non-A branch.

From either non-A seventeen-pair endpoint, exactly four infinite
necessary rays remain, the temporal rotations of a 44-pair head and
eight-pair tail. The tail alone has temporal period two; the differing
heads make the full rays primitive period four. A separate checked
89-pair-head/808-pair-tail ray has a primitive-period-four tail as well.
None of these necessary paths is asserted to close a finite center.

For an actual coordinatewise eventual period-four orbit, the finite
forcing radius fixes the true center carries. It therefore eventually
reduces either to permanent A and the raw core, or to the new alternating
center maps. Complementation J_n(c)=122^n-1-c gives equivalent domains
and G1(Jc)=J(G0c), reducing the latter to the autonomous map

    F(c,n)=(113M-1-z,n+1),
    h=c+R_n(c)+1-M, z=h+R_n(h),
    0<=h<M, M<=z<2M, M=122^n.

Its image has leading digit 111. The two eight-pair tails are complements,
so F has conditional stationary padding by
(199,109,129,116,43,133,113,126). A genuine sixteen-map one-block return
would suffice for persistence. Conversely, any infinite F seed embeds
behind the four exact finite heads into an infinite Q orbit; this does
not assert a coordinatewise periodic limit for the whole embedded orbit.
All 15,007 width-zero-through-two center values independently check the
complement law. Larger periods and persistent finite centers remain open.

Complete single-row head relations retain both terminal branches,
q0f=(1,1,0,f,9+f) and q1f=(0,0,1,f,111+f). Their union removes the
second-sum restriction from the displayed F formula, giving Fhat with
only 0<=h<M. The first output digit can be 111 or 112. The complete
tail relations prove the stronger conditional identity
F(S0 C)=S0 Fhat(C), with the literal inner output retained. Thus one
sixteen-digit block embeds every broad orbit into a narrow orbit, and
infinite finite-seed existence is equivalent at unrestricted width.
The actual coordinatewise-limit extraction still forces the narrow
boundary. Those two domain statements serve different implications.

Both branches are independently checked over all 15,007 literal sources
through width two. A separate producer-only census scans all 7,293,039
radial sources through width five in each domain. Narrow lifetimes have
maxima 0,6,7,14,15,19 at cap 128; broad lifetimes have maxima
4,73,130,161,166,263 at cap 480. All fail, and no sixteen-map-multiple
S0 prefix candidate occurs. Four broad width-five inputs that survived
the initial cap 256 fail by 263. These saved histograms are bounded
evidence, not independent theorem premises or universal termination.

The direct all-period spatial-profile attempt expanded to a 14,097-vertex
component and was stopped before closure; the larger Python and C++ capped
period-four trials were also incomplete. Their exact caps and counts are
retained in the proof document. The final cap-free product, rather than
any incomplete scout, supports the new classification.

### Modular filters for the new base-122 return target

The [return residue derivation](base122-center-return-residues.md) uses
the full broad formula to obtain Fhat(c)=112-4c modulo 121. Its affine
fixed point is 95 and the stationary block sums to 968=8*121, so every
positive k-block return C -> D satisfies

    d-95=4^(16k)*(c-95) modulo 121.

A cycle with total block count K therefore satisfies
(4^(16K)-1)*(c-95)=0. The order of 4 modulo 11 is five, and
4^5=1+5*11 modulo 121 makes its order modulo 121 equal to 55. Thus
5 not dividing K forces c=95 modulo 121; 5 dividing K but not 55
forces c=7 modulo 11; a multiple of 55 evades this filter entirely.
This explains why restricting the search to one-block returns could
miss longer mixed-block cycles.

At odd retained width, an even number of maps makes the literal output
112 modulo 123. Radial words include the middle digit, and the eight-pair
block has alternating sum zero, so every odd-width return target has
that same residue. Combining the filters gives c=6508 modulo 14883
when 5 does not divide K, and c=1096 modulo 1353 when 5 divides K
but 55 does not. No even-width radial modulo-123 statement is used.
Independent mathematical review and a complete 13,310-case affine
residue replay agree. The document retains the intermediate algebra,
exceptional block counts, and reproduction command; no cycle is found.

### Correct heights at every fixed odd inverse depth

The [dyadic transfer invariant](odd-depth-transfer-invariants.md) replaces
the failed unchanged three-height extension. At inverse layer j>=2,

    2^(j-2)*(rho_j-r)=m*H_j+K_j mod(2^(j-2)*(b+1)).

Comparing a raw column with the stationary reference gives
2(x-s)=delta_next+bX+Y, where |X|<=2 and |Y|<=3. When the modulus doubles,
the lower integer quotient's parity u must be retained. The updates are

    H_j,next=H_(j-1),next+2^(j-2)*(X+u)-H_j,
    K_j,next=K_(j-1),next+2^(j-3)*(X+Y+2u)-K_j.

Expanding b=2m+1 proves the congruence for unbounded m and every fixed j.
Summing these recurrences gives polynomial spatial bounds independent of
base magnitude. The resulting exact annotated NFA has per-phase degree
(d-2)(d-1) in root-word length at fixed inverse depth d; it is not a
bound on temporal depth or on the determinized automaton.

For qualifying stationary-positive b=1 modulo four above five, parity
and the four candidate switch
sites exclude the first possible first-carry switch. This all-base
rigidity gives K3=0, |H3|<=3i and improves the per-phase degree to (d-2)^2.
The proof includes exact elimination of 320 affine violation systems.
The independent checker also verifies 1,024 full symbolic lift identities
and 512 carry-coefficient cases.

The numerical controls cover all 322 qualifying positive odd bases
through 1001, with both ordinary and intermediate-avoiding third products,
plus deeper exceptional controls: 650 graphs, 834,097 state occurrences
and 1,771,516 edges. Actual accepted prefix edges in bases five and 51
disprove omitting quotient parity. A tempting seven-height conjecture
in the even-m class remains unproved: a legal but unreachable abstract
state escapes that interval, exposing the weakness of the proposed
local invariant. The proven bound remains polynomial. All terminal
center restrictions remain outside these necessary prefix languages.
The favorable class is infinite: every b=20t+9, t>=0, qualifies, since
2b+7 is divisible by five and the signed powers-of-two obstruction
cannot contain either target residue 5 or -5 modulo 2b+7.

### Integration, independent review, and reproducibility

Read-only mathematical reviews checked the base-26 exterior reduction,
the base-122 finite-prefix extraction, both broad-to-narrow padding
identities, the odd-depth quotient-parity recurrence and rigidity proof,
and the new base-122 residue filters. The base-122 validator rebuilt the
complete graph with separate column arithmetic. Its graph traversal,
rank and serialization conventions are shared, as the proof document
explicitly states. The narrow and broad center scouts remain separate
producer-only finite evidence.

The integration review found a final-freshness gap: binding the audit
JSON alone did not make the final verifier rehash every input named
inside it. The current manifest therefore directly binds every audited
non-overview input, with the two overviews in their dedicated map. The
final verifier rehashes all those paths, compares them with the audit
snapshot, and independently checks the current file inventory. Temporary
fixtures confirmed that changed input bytes and newly added files are
rejected, while an unchanged snapshot passes. No frozen predecessor
file was modified for this review.

The final full regression command
`python3 -m unittest discover -s tests -v` passes **984 tests** in
**188.136 unittest seconds** (**193.48267911397852 seconds** measured by
the runner). All **792 Python sources**, **16 C++ sources**, and **650
result inputs** are byte-identical before and after the run. The
[test summary](../results/boundary_checkpoint_test_summary.json) binds
the exact source/input snapshots and the complete test log. The C++
snapshot covers source integrity; it does not relabel the two bounded
scouts as independently reconstructed searches.

The boundary checkpoint records **156 proof and research documents**
and **461 artifacts**. It preserves all **1,389 non-overview bindings**
from `results/interface_checkpoint_verification.json`, whose SHA-256
remains `1562310819206ba3f5e84a857aaf4f34bb99bd932b2ac24d7fc1b216abcd04bc`.
Only README.md and this experiment log are revised among that manifest's
bound files. The integration scripts reject mismatched package validation
digests, changed tested inputs, stale audit bytes, or inventory changes.

```sh
python3 scripts/run_boundary_tests.py
python3 scripts/audit_boundary_checkpoint.py
python3 scripts/assemble_boundary_checkpoint.py
python3 scripts/verify_boundary_manifest.py
```

The next concrete construction target is an actual base-122 center-return
cycle, starting with sixteen-map stationary-padding returns and using
the modular filters without discarding the exceptional total block
counts five and 55. Correlated base-26 spatial interfaces and a uniform
odd temporal-depth bound remain separate open routes. The continuing
research goal is active; this checkpoint proves no new ordinary
Lychrel number and no universal termination theorem.

## Twisted returns, exact images, and isolated odd pulses

This checkpoint continues both the compatible-center and odd-base routes.
It adds four independently checked packages and a cross-package finite
bound. All new proof documents retain the important intermediate
arguments, failed routes, exact finite scopes, and reproduction commands.
No ordinary Lychrel number, infinite base-122 center, or universal
termination theorem is claimed.

### Eight-digit padding and exact finite escape

The [base-122 recurrent-center proof](base122-recurrent-centers.md)
uses P=(199,109,129,116), J_n(c)=122^n-1-c, and U(C)=P[J(C)]. It proves

    F(U(C))=U(Fhat(C)),       U^2(C)=S[C],

on every broad inner domain, retaining both second-overflow branches.
Full correlated prefix graphs have 1,2,4,8 live vertices through depths
one to four, with every retained fourth-layer arc targeting P. Every
infinite narrow orbit of initial width at least eight therefore has P
at time one. The fifth layer instead has 878 live vertices and a
105-vertex cyclic component; deeper uniform rigidity does not follow.

A complete shortest-dead-prefix quotient has 1,929 vertices, 2,658 edges,
and maximum rank 27. Its acyclicity bounds finite escape. With 29
successful maps, both the initial and time-one prefixes must be live,
which forces P at time one without assuming an infinite continuation.
All P-source outputs have prefix P or V=(199,109,129,115), whose rank
is 26. When the broad inner orbit ends after L successful maps, the
padded narrow orbit takes one map to V and at most 26 more. Thus its
lifetime is between L+1 and L+27, proving the same-seed equivalence

    U(C) is infinite under F iff C is infinite under Fhat.

The independent checker rebuilds all prefix layers and quotient edges,
checks 30,014 literal padding cases, and replays all 366 boundary radial
sources through width two. An abandoned full four-pair escape search
stopped at 200,001 vertices without completion; only the complete
shortest-prefix quotient supports the theorem.

### Complete finite census and one actual return edge

The [center-search package](base122-center-search.md) reconstructs
86,097,312 radial sources in ten exact scopes. Even widths through six
are unrestricted; odd widths through seven impose c=112 modulo 123.
Widths eight and nine additionally impose c=95 modulo 121. The two C++
column schedules share enumeration and representation, while a separate
Python generating-function calculation checks source counts. All
failure histograms are reconstructed, every maximal-lifetime witness
is replayed with whole integers, and all sources terminate before the
cap. The larger even and odd rows have maxima 262 and 286.

The half-block transport is d-95=46^k(c-95) modulo 121. Its multiplier
has order ten modulo eleven and order 110 modulo 121. Total cycle
half-block count K not divisible by ten forces c=95 modulo 121; ten
dividing K but 110 not dividing K forces c=7 modulo eleven; a multiple
of 110 escapes this modulus. Odd-width cycle vertices are 112 modulo
123. The census excludes every selected mixed positive-half-block
cycle through width seven and those with total count not divisible by
ten through width nine. It does not establish unrestricted odd-width
broad termination or eliminate the remaining exceptional classes.

An actual width-twelve source C with radial word
(138,171,6,178,49,227) has eight successful maps ending at U(D), where
D=(197,150,144,186,226,188) radially. The full retained-integer trace is
saved. Lifetimes of canonical C and D are 98 and 30. This is an edge
between different centers; it does not close a cycle. Eighteen exact
SMT queries and their results are archived. Solver UNSAT answers have
no independent proof certificate and are not used as negative theorems;
unknown answers exclude nothing. The positive edge is justified by its
literal replay.

### An exact all-positive-half-block image language

The [image-language proof](base122-center-images.md) reverses both
additions and closes their actual middle columns. Its inverse state
has four carry bits and one pending digit. The full stationary block
leaves frontier I_9, and a single twisted half block leaves I_112.
Complementing all four bits and the pending digit maps these frontiers
into one another and preserves both parity-specific center closures.
This proves one exact language L with

    C in L iff U^k(C) is a literal broad-map image, for every k>=1.

An accepted width-n residual has a constructive width-(n+7) preimage
for U(C). This is an actual finite preimage theorem, not merely an
unclosed necessary carry path. The zero-half-block variant is false.
The complete determinized graph has 23,025 states and 5,595,075 labelled
transitions; all 1,952 possible inverse carry/pending states occur.
The full graph is reconstructed by the checker. Producer and checker
share BFS, serialization, and counting conventions; their local inverse
column implementations are separate, as explicitly documented.

Controls compare all 30,012 residual radial candidates through width
three, construct 246 literal preimages, and check all 89,061 literal
image targets through output width four. An independent mathematical
review also checks 474,336 inverse state-symbol cases and 240,096
central closures by direct source enumeration, including complement
transport. A preliminary 5,000-state cap was incomplete and is not
used to support closure; the later uncapped graph closes completely.

Every vertex of a positive-half-block return cycle must belong to L,
since its incoming edge supplies a literal predecessor of U^k(C).
The actual edge above has C outside L and D inside L. Indeed, C's
first two radial symbols already empty the inverse frontier. That edge
is excluded from every such cycle, even the modularly exceptional
ones. Membership of D does not imply persistence.

### Combining the packages: narrow termination through width fourteen

The [combined proof](base122-combined-bounds.md) supplies the missing
reason why the filtered odd census can be used after exterior stripping.
For even retained input width n, reversal changes sign modulo 123,
so every defined Fhat output is 112 modulo 123. For odd residual D,

    U(D)=199-109+129-116+J(D)=101-D modulo 123.

The involution fixes 112. A time-one image U(D) extracted from an
even-width narrow source therefore automatically has D=112 modulo 123.
With residual width r=n-7 and broad bound B_r, finite forcing and escape
give narrow bound max(28,B_r+28). At narrow widths eight through fourteen
this yields 31,158,157,194,193,290,314; smaller widths have bound 39-n.
Every narrow center through width fourteen consequently terminates
within 314 successful maps, regardless of its initial residue.

The extra modulo-121 filter at residual width eight is not automatically
supplied by an arbitrary image. The same argument therefore does not
prove narrow width-fifteen termination. The combination report binds
both certified inputs and their matching validation reports; it does
not claim to reconstruct their census again. Independent residue
controls and mutation checks test the exact transfer and scope.

### At most four intermediate words in favorable odd bases

The [odd pulse theorem](odd-rigid-depth-pulses.md) applies to every
stationary-positive odd base b=2m+1>5 with even m, including critical
bases. Complete second-predecessor paths have reference first carries
and exact normalized lift rho=r+m*h. Sharpening the aligned-carry digit
range to 0<=rho<=b-1 leaves four spatial modes. The unequal-carry
nonzero mode cannot reach the final A state; the apparent postcritical
mode violates the required critical triple on its next edge. Complete
paths therefore have only isolated signed height pulses at the at most
two critical reference sites.

Each chosen critical A site subtracts m at two adjacent intermediate
symbols; each chosen D site adds m there. Disjoint critical neighborhoods
permit every subset, and an explicit all-second-carries-one path proves
realization in the necessary prefix relation. Exactly 2^q<=4 different
intermediate words W1 occur in complete W2->W1->S chains, despite the
much larger number of W2 inputs. This is not a four-word bound on the
whole second-predecessor language and does not close a finite center.

At a selected pulse, the preceding input displacement divided by m/2
is odd and cannot vanish. Thus no predecessor of a nonstationary pulse
word equals S. Third avoidance is exactly the union of double-predecessor
languages of the at most three nonstationary pulse words. Uniform
emptiness of those languages remains open. The new result is not merely
the noncritical infinite subfamily b=20t+9, which was covered earlier.

Producer and validator independently eliminate opposite variables in
126 unbounded affine violation systems; neither uses a numerical base
cutoff. Complete controls cover 190 favorable bases, including 1205.
A targeted reachable third-layer prefix in base 1205 has r=300, m/2=301,
H=-1, rho=1205, and quotient defect one. It refutes the proposed exact
lift rho=r+(m/2)H even for odd H. The modular invariant survives, and
the full third-avoidance language is still empty at that base. The
counterexample prefix does not complete to an accepted third path;
the distinction is retained in the proof and saved witness.

### Independent review and continuing targets

Read-only mathematical reviews passed the inverse columns, middle
closures, all-positive-half-block equivalence, exact exclusion of the
actual edge, finite escape and per-seed padding theorem, odd complete-path
mode elimination, every-subset construction, exact third-avoidance
reduction, and the combined width-fourteen bound. The package validators
remain distinct from these reviews and from the final repository audit.

The next work proceeds in parallel, following the chosen research
preference: attempt a uniform double-preimage obstruction for each
nonstationary odd pulse word, and seek actual base-122 cycles whose
vertices pass the exact residual image language. The exceptional total
half-block counts ten and 110 must remain in scope. Failed prefix
invariants, finite edges, and necessary carry rays will continue to be
distinguished from a realizable infinite finite-seed construction.

### Completed twisted checkpoint regression and preservation

The full command `python3 -m unittest discover -s tests -v` passes
**1,027 tests** in **192.199 unittest seconds**, with
**197.47574042296037 seconds** measured by the runner. All **816 Python
sources**, **17 C++ sources**, and **666 result inputs** remain
byte-identical before and after the run. The
[test summary](../results/twisted_checkpoint_test_summary.json) records
the exact snapshots and binds the complete log. The four current
integration outputs are excluded from the input snapshot so that
finishing the audit and manifest does not invalidate the regression.

The predecessor `results/boundary_checkpoint_verification.json` remains
at SHA-256 `3015e952fde13693880779869aa6381cdb5f0268879d6986c647f6eff1a4a2bf`.
All **3,122 non-overview bindings** are preserved. Only README.md and
this experiment log are revised among its bound files. This checkpoint
contains **161 proof and research documents** and **477 artifacts**.
The audit checks source bindings, English-script/control/whitespace
constraints, local links, and parsed result formats. The assembler
requires the successful package reports to match their current
certificates and the tested inputs to match the current audit snapshot.
The final verifier freshly rehashes every bound input and enforces exact
inventory equality. The two overviews remain in their dedicated map,
so a later checkpoint can revise them without weakening other bindings.

```sh
python3 scripts/run_twisted_tests.py
python3 scripts/audit_twisted_checkpoint.py
python3 scripts/assemble_twisted_checkpoint.py
python3 scripts/verify_twisted_manifest.py
```

The continuing research goal remains active. The next checkpoint should
preserve all non-overview bindings of the new manifest before pursuing
the parallel odd-pulse and compatible-center routes.


## Ancestry bounds, padding ranks, and odd double predecessors

This checkpoint continues the two selected routes in parallel. The
base-122 route now has an all-width obstruction to the specified growth
cycles, so further search must change its target. All new claims concern
the stated auxiliary maps or necessary prefix languages. No new ordinary
Lychrel number or universal auxiliary termination theorem is claimed.

### Exact backward stripping and all-width cycle exclusion

Let U(C)=P[J(C)], P=(199,109,129,116), and retain the actual middle
digit of every radial center. The [padding-rank proof](base122-padding-rank.md)
first shows that the exact residual image language L satisfies

    U(C) in L iff C in L,       Image(Fhat) is contained in L.

The latter follows because C=Fhat(B) gives U(C)=Fhat(U(B)). The frozen
one-image equivalence then puts C in L. This makes actual image
membership available throughout the subsequent backward argument.

There are 32 labelled broad forward paths emitting P, with 16 distinct
source words. Intersecting their source prefixes with L leaves only P
and two exact broad inner carry endpoints. The successive scalar
frontier offsets are 9,34,99,14,112. A width-seven source cannot be
silently stripped: the complete radial preimages of U(empty) are

    ((138,171,6),89), ((138,171,67),28),
    ((199,49,7),28),  ((199,49,67),89).

Every one lies outside L. The equivalent central equation
4m=110+121f, f in {0,1}, has no integral solution. Thus, on L,

    Fhat(X)=U(C) => X=U(D), D in L, Fhat(D)=C.

Define nu(C) as its maximum number of initial U layers. Exact backward
stripping proves nu(Fhat(C))<=nu(C) on L. A return edge
Fhat^(8k)(C)=U^k(D), k>=1, therefore requires

    nu(D)+k<=nu(C).

All cycle vertices lie in L by their incoming edges. Summing this
inequality excludes every finite mixed positive-half-block cycle at
every width and every positive block count. This includes the formerly
exceptional totals ten and 110 without an additional residue assumption.
It does not exclude infinite broad orbits that never accumulate padding.

The independent checker enumerates the local prefix paths separately,
closes the width-seven inverse boundary, and checks 120,048 membership
cases, 105,043 actual map images and 965 rank cases. The direct
mathematical review also verifies the all-image inclusion, the exact
inner domains and the strict cycle-rank inequality.

### Arbitrary ancestry depth and actual period-four limits

The [ancestry proof](base122-image-depths.md) establishes, for every d,k>=1,

    U^k(C) in Image(Fhat^d) iff C in Fhat^(d-1)(L).

For d>=2 the last predecessor is an actual image and hence lies in L.
Backward stripping k times reduces its full history to the previous
residual image level. Conditional forward padding proves the converse.
Since every Fhat step increases retained width by one, this implies

    d<=width(C)+1.

If an orbit starts at width m and its time-t state has k positive U
layers, its residual width is m+t-8k. Applying the ancestry bound at
depth t gives 8k<=m+1. Thus the positive-time padding rank is bounded
uniformly by floor((m+1)/8), even along a hypothetical infinite orbit.

The frozen complete period-four classification has four noncritical
necessary rays H_j S_j^infinity, with 44-pair heads. Actual stabilization
of 67 and then 231 pairs extracts one fixed finite center orbit. A
time-dependent complement turns its alternating maps into the narrow
F map and every phase tail into S=P Pbar=U^2. Coordinatewise eventual
period four would then require arbitrarily many initial S blocks.
The fixed initial center width contradicts the uniform padding bound.
Consequently any actual finite-seed infinite Q orbit with a coordinatewise
eventual period-four limit must eventually retain the critical head A
and reduce to the raw core. The 808-pair necessary cycle within that
critical alternative remains untouched.

Independent ancestry streams retain each inverse layer's initial delay
and flush every actual middle digit through the remaining layers. They
check 360,144 padded residual cases, replay 364 finite ancestry witnesses,
and compare 356,244 ordinary radial image targets with literal images.
For residual widths zero through three, the accepted counts at depths
one through four are (1,1,122,122), (0,1,1,113), (0,0,1,1), (0,0,0,1).
The maximal-depth residual is the orbit of the empty center, which
exists through width four and then fails. A scratch two-layer free-suffix
determinization was interrupted; no complete DFA claim relies on it.
Two independent proof reviews confirm the ancestry induction and the
actual finite-prefix extraction needed for the period-four consequence.

### Image-compatible return edges consume existing padding

The [finite return package](base122-image-returns.md) retains 41 exact
SMT queries, totaling 25,728,838 uncompressed SMT-LIB bytes. They produce
seven SAT, eighteen uncertified UNSAT and sixteen UNKNOWN responses.
The seven positive results have widths 10,12,16,20,11,13,17. Each is
an open one-half-block edge, every endpoint has a literal U-preimage,
and all endpoints terminate. Each edge has source rank one and target
rank zero, with zero slack in the rank inequality. Stripping its source
replays an ordinary eight-map broad trajectory to the target.

For example the width-ten radial source (199,109,129,116,21) maps in
eight steps to U(D), where D=(176,171,112,40,92). Its stripped source
has the single radial pair 221. The canonical source and target have
lifetimes 54 and 11. A width-twelve example has lifetimes 84 and 35.
These are exact finite arithmetic facts; they supply no cycle. The
search report binds the final rank certificate and its successful
independent report. Query regeneration shares the producer encoding,
while SAT witnesses are independently replayed with whole integers.
Neither UNSAT nor UNKNOWN is used as a negative theorem premise.

### Uniform double-preimage emptiness in favorable odd bases

The [odd double-preimage theorem](odd-pulse-double-preimages.md) applies
to every stationary-positive base b=4t+1>5. Every nonstationary pulse
word P in the frozen exact family satisfies Pre(Pre(P))=empty. Hence
in every complete necessary chain W3->W2->W1->S one has W1=S, and

    Pre^d(S)=Pre^2(S) for every d>=2.

This stabilizes the necessary inverse prefix languages uniformly in
base and depth. All terminal carries are still accepted. The theorem
neither closes a finite center nor proves universal finite-center
termination, and it does not address b=3 modulo 4.

The proof keeps the quotient in rho=r+tH+(b+1)q. Before the first
selected pulse, H is even and g=H/2 obeys the frozen three-height
recurrence. The processed critical triples extend to a legal first-
preimage bit word; this permits the reached-prefix theorem without
assuming that the outer prefix itself completes. N cannot reach the
equal-carry precritical phase, T fails an earlier triple, and ordinary
second-carry switches die before the modified edge. Thus H=q=0 just
before the first pulse. Its entry forces H=-1 at A or H=1 at D, with
q=0 in either case.

Thereafter the normal odd heights are A,D:{-1,1}, B:{-3,-1},
C:{1,3}. An unbounded affine classification has 96 normal-transition
cases: 66 infeasible, 18 normal, six dead endpoint cases and six
forbidden-landmark cases. Dead endpoints have an impossible next low
digit. The other switches force 8w=15 or -15 modulo N=8t+9.
Criticality makes both 3 and 5 units modulo N and puts 3/5 in the
subgroup generated by -1 and 2. Either forbidden landmark would also
put 3, hence 5, in that subgroup, contradicting stationary positivity.
This argument remains valid for composite N.

An odd normal-height segment cannot enter the root A(r=1) or its
complement D(r=4t-1). If both critical sites occur, their coordinates
are negatives and their phases differ by half the root-cycle length.
The complementary root lies strictly between them, preventing a second
selected pulse from resetting the odd parity. A one-pulse choice meets
either that barrier or the final root. Every nonempty pulse subset is
therefore excluded. Appending S->S and removing forced innermost S
words gives the all-depth language equality.

A separate mathematical review reconstructed the 96 unbounded cases
without the new producer arithmetic and checked the ordinary-prefix
completion, unit argument, exact half-cycle ordering, and stabilization
corollary. It requested explicit g=H/2 scaling and critical-triple cut
indices; the final proof includes both. The earlier base-1205 quotient
defect remains valid. The new fully replayed base-185 witness reaches
phase 40 with t=46, r=45 and H=-1: the actual normalized carry is 185,
while r+tH=-1 and q=1. Its lower path completes and avoids S, but its
outer prefix is dead. This has the same necessary-prefix scope as the
frozen base-1205 witness and does not contradict it. Excluding these
endpoint defects only after a completion argument is essential.

The final package checks 118 unbounded affine cases, including 86
infeasible systems, using opposite integer-elimination orders in producer
and validator. Finite controls cover all 390 favorable positive bases
through 2001: 52 are critical, with twenty one-site and thirty-two two-site
cases. All 116 exact nonstationary-pulse double-predecessor graphs are
empty at completion. These controls support implementation verification;
the theorem has no upper base bound. Focused tests also compare the exact
Pre^2, Pre^3 and Pre^4 languages in bases 9,65,173.

### Next targets and checkpoint reproduction

The specified base-122 U-cycle search is closed negatively. Subsequent
work should analyze actual persistence with bounded U-rank, the critical
raw core, or nonperiodic limits, and pursue correlated structures in
other compatible bases such as 26. On the odd route, the next concrete
step is to turn the uniform prefix stabilization into actual finite-center
entry bounds, checking the shortest central boundaries explicitly, then
investigate the distinct b=3 modulo 4 class. No claimed finite center
may be inferred solely from a necessary prefix path.

The checkpoint binds the four new packages and their successful
independent reports. It preserves all 3,214 non-overview bindings of
results/twisted_checkpoint_verification.json, whose SHA-256 remains
83b132e6af0fcdf259f4bfb4500fb5f7ab0198a1486ae650afd2a4094440fdb3.
Only README.md and this experiment log are revised among those bound
files. The new runner snapshots every Python source, C++ source and
result input before and after the full regression. The audit screens
English-script/control/whitespace constraints, syntax, local links and
source bindings; assembly freshly rehashes its complete snapshot, and
the final verifier independently enforces exact current inventory equality.
Embedded SMT query text digests are kept distinct from file bindings.

```sh
python3 scripts/run_ancestry_tests.py
python3 scripts/audit_ancestry_checkpoint.py
python3 scripts/assemble_ancestry_checkpoint.py
python3 scripts/verify_ancestry_manifest.py
```

A read-only integration review checked all four new scripts and ran ten
temporary baseline/mutation fixtures outside the repository. The runner
rejects changed source or result bytes and added result inputs; the final
verifier rejects changed, missing, or newly added audited inputs and
any overlap between overview and non-overview bindings. These fixtures
use a mocked unittest invocation and are separate from the real full
regression recorded below. Normal package preflight follows the final
odd-document clarification and certificate regeneration.

### Completed ancestry checkpoint regression

The full command `python3 -m unittest discover -s tests -v` passes
**1,063 tests** in **205.426 unittest seconds**
(**210.75004176795483 seconds** measured by the runner). All **837 Python
sources**, **17 C++ sources** and **680 result inputs** are byte-identical
before and after the run. The [test summary](../results/ancestry_checkpoint_test_summary.json)
binds the complete log and exact tested snapshots. Only the four current
integration outputs are excluded from the result-input snapshot.

This checkpoint contains **165 proof and research documents** and
**491 artifacts**. The final audit, assembly and independent rehash use
the frozen successful package bytes and the completed regression
snapshot. They preserve every one of the predecessor's 3,214 non-overview
bindings while keeping the two revised overviews in a separate map.
The continuing research goal remains active.


## Uniform finite-center entry and recurrent branch constraints

This checkpoint advances both selected routes beyond the preceding
ancestry result. The odd route now has an actual finite-center theorem,
including the shortest central boundary. The base-122 route now has a
complete necessary recurrent region and explicit branch-run constraints.
No new ordinary Lychrel number or universal auxiliary termination
result is claimed.

### The missing odd central boundary

Let b=4t+1>5 be stationary-positive, S its length-L stationary root word,
and H=Pre^2(S) its complete necessary predecessor basin. The frozen
three-chain theorem forces W1=S in every W3->W2->W1->S chain and
makes H inverse closed. It does not directly supply a length-L input
prefix for an actual source of only 2L-1 digits.

The [finite-entry proof](odd-finite-entry.md) supplies the missing
embedding. After the L-1 actual source pairs, let z be the middle digit
and (a,d,e,f,p) the carry state. Exact closure has

    u=2z+a-bd, low=2u+e-bf, final output pair=low+p.

A synthetic final input pair 2z, with terminal state (d,a,f,e,low),
produces the same output pair under the raw column equations. Both first
sum digits equal u and both second sum digits equal low, so every digit
condition is exactly the actual center condition. The embedding works
for every base, without asserting a new realizable finite source.

If an actual width-(2L-1) source mapped to Y in H, choose Y->Z->S and
prepend that embedded path. The three-chain theorem gives Z=S. Hence
the embedded path is a complete second-predecessor path into S, where
first-carry rigidity applies. Its penultimate first carries are (1,0),
so reflection makes its final pair (0,1), contradicting the required
root pair (0,0). Every short boundary is therefore empty uniformly.

Independent review found another contradiction after the same reduction.
Every full word in Pre(S) has even digit sum: its symbols differ from S
by multiples of m=2t, and sum(S) is twice the sum of the reference r
coordinates. Its value is even in odd base, whereas every actual Q
output v+R(v)+1 is odd. The reduction from H to Pre(S) is essential.
H itself can contain odd full words: the saved base-173 single pulse
at phase 54 gives a complete necessary word with odd sum. Its chain is
replayed but is not claimed realizable as a finite center.

### Uniform actual entry, persistence, and depth

Any trajectory starting below width 2L and later reaching S would have
to cross the empty width-(2L-1) boundary into H. Thus initial width
n<2L forbids S at every defined time. For n>=2L, first entry must occur
within two maps, because a longer first-entry path contradicts the
three-chain theorem. S cannot depart and return: a two-edge excursion
S->Y->S can be prefixed by S->S, immediately forcing Y=S; longer
excursions have the same three-chain obstruction.

At first entry j<=2, stripping S leaves an actual center of width
n'=n+j-2L<=n-(2L-2). Persistence to a later S occurrence guarantees every
inner Q domain by the exact conditional padding identity. Strong width
induction, including the empty center and time zero, gives

    depth k>=1 => n>=2L+(2L-2)(k-1).

Repeated positive stationary growth returns accumulate their block
counts. The fixed initial-width bound therefore excludes every finite
mixed positive growth cycle in the stated base class. Arbitrary Q
trajectories need not accumulate S, so their termination is not proved.
The theorem does not cover b=3 modulo 4 or the separate base-five case.

The producer and checker reconstruct 390 complete control basins through
base 2001, including 52 critical bases, with 374,170 saved language nodes.
All 390 exact short central boundary languages are empty. There are 16
unbounded symbolic center identities and 3,272 legal embeddings among
13088 exhaustive attempted local closures in bases 2..13. The finite
controls check implementation; the theorem has no upper base cutoff.
Independent mathematical review checked both boundary contradictions,
no reentry, width induction and the mixed-cycle consequence.

### A combined base-122 rank-zero recurrent region

The [rank-zero proof](base122-rank-zero.md) starts with the exact image
language L and nonincreasing U-rank. Any hypothetical infinite broad
orbit has eventually constant rank. Backward stripping then gives an
actual infinite rank-zero orbit in L; the stripped branches must not
be confused with the outer padded branches. The reduction supplies
no bound on the original stabilization time.

Of 1,929 shortest dead prefixes in the frozen narrow quotient, 492 have
nonempty L frontiers. Among its eight live four-pair heads, only P
passes L, so every L rank-zero word of width at least eight lies in
exactly one of the 492 classes. Adding both broad branches produces a
coarse graph with 725 labelled edges and one 159-vertex cyclic component.
It still admits spurious broad-only cycles between first symbols 158
and 159. Refining exactly those two classes by one additional pair gives
738 classes. Six adaptive carry paths need one more pair to identify
their output class; every expansion closes immediately, and none uses
more than four source pairs.

The complete refined graph has 3,510 carry-labelled endpoints and 1,247
branch-labelled edges. Its unique cyclic component has 404 vertices;
720 vertices can reach it, and the exterior live graph has maximum
entry rank 20. Thus every actual infinite projected orbit enters that
component within twenty maps and remains there. Its narrow-only
subgraph is acyclic with maximum path length 7; its broad-only subgraph
is acyclic with maximum path length 10. Every subsequent eight-map
window contains a broad-only map and every eleven-map window contains
a narrow map. Mixed-branch cycles remain, with no implied finite center.

The exact recurrent classes are 102 one-pair classes, 124 classes of
form (158,s),123 of form (159,s), and 55 of form (199,s); their intervals
are written in the proof. An actual width-eight source with pairs
(199,154,67,121) attains seven narrow maps entirely within the component
and then takes the other branch. Both complete graphs, all image
frontiers, adaptive expansions, cyclic components, ranks and this
literal witness are independently reconstructed. The mathematical
projection argument explicitly uses actual L invariance, nonincreasing
rank, prefix-free classes and the width-eight availability of all pairs.

### Finite branch bounds and essential hypotheses

The [separate branch-run check](base122-branch-runs.md) gives a bound
before any eventual-region assumption. The broad-only one-pair graph
has 243 arcs and only the live symbols 158,159. Its two-pair expansion
has 972 arcs and no live vertex. The L-compatible shortest dead quotient
has 370 classes, 492 edges and maximum rank 10. Thus every L-source of
width at least four has at most ten consecutive broad-only maps,
regardless of padding rank.

The canonical source 69009787 at width 4, pairs (159,61), attains that
bound and then uses the narrow branch. The all-graph narrow bound is 26
for L rank-zero sources of width at least eight. Source 467020636721267015351
at width 10, pairs (199,109,129,115,127), has an initial narrow run of 24.
A completed scout of 89,061 raw residual tails of widths 0..4 appended to
the departure prefix observed maximum 24 after filtering exact L. It
is not used to exclude 25 or 26 at larger widths.

Dropping rank zero is false: U(13739,2), canonical 467020636785735066895
at width10, has rank1 and95 initial narrow maps. Its broad orbit
continues afterward and terminates after 150 total maps. The three
complete literal controls have total broad lifetimes 28,70,150 and are
independently replayed across 248 maps and 251 states. This also records
why an arbitrary broad escape cannot be stripped using the conditional
padded narrow equivalence.

Independent mathematical review rederived the forward columns from
literal digit addition, checked that width eight supplies every pair
consumed by the adaptive graph, and verified the rank-zero partition,
eventual constant-rank stripping, SCC entry rank, and branch-window
counts. It also checked the rank-one counterexample directly: its
original residual (13739,2) has broad lifetime 72, shorter than the
padded source's 95-map initial narrow run. Thus some later padded maps
cannot represent defined steps of that original residual. This finite
example does not decide a broader infinite-survival equivalence.
The residual calculation can be reproduced without the graph code:

```python
def reverse(c, n):
    out = 0
    for _ in range(n):
        c, digit = divmod(c, 122)
        out = 122*out + digit
    return out

c, n, lifetime = 13739, 2, 0
while 0 <= (h := c + reverse(c, n) + 1 - 122**n) < 122**n:
    c, n = 113*122**n - 1 - h - reverse(h, n), n + 1
    lifetime += 1
assert lifetime == 72
```

### Preservation and continuing targets

The next odd target is the distinct stationary-positive b=3 modulo 4
class, retaining the known exceptional delays in bases 51 and 767. For
base 122, the surviving mixed-branch graph must be refined across more
coordinates or tested with exact finite-center compatibility. Necessary
graph cycles alone cannot establish infinite persistence. Correlated
constructions in other compatible bases, especially 26, and the raw-core
problem remain useful routes.

The new packages preserve all 3,292 non-overview bindings of
results/ancestry_checkpoint_verification.json at SHA-256
0d8aa378323b3cd5f47762c8a2a0854c0653da2178a663cf9d7feb7c6ea40aed.
Only README.md and this experiment log change among those bound files.
Full regression, fresh source/result snapshots, complete repository audit,
assembly and independent final rehash are reproduced by

```sh
python3 scripts/run_entry_tests.py
python3 scripts/audit_entry_checkpoint.py
python3 scripts/assemble_entry_checkpoint.py
python3 scripts/verify_entry_manifest.py
```

The completed [full regression](../results/entry_checkpoint_test_summary.json)
passes 1,090 tests in 213.465 unittest seconds (219.147 wall seconds),
with no skips. The runner binds 853 unchanged Python sources, 17 unchanged
C++ sources, and 690 unchanged result inputs across the run. The latter
include the six new package artifacts and the four preceding integration
outputs, while excluding exactly the four current integration outputs.

Independent integration review rehashed all 3,292 preserved predecessor
bindings and checked the final package schemas and scope gates. Ten
temporary baseline and mutation fixtures verify rejection of changed
source/result bytes, added result inputs, changed/missing/added final
inputs, and overlapping overview/non-overview maps. The final checkpoint
contains 168 proof and research documents and 501 accumulated artifacts;
its audited input snapshot is freshly rehashed at assembly and again by
the independent final verifier. These file-integrity checks complement
the separate mathematical reviews and independent package validators.
The continuing research goal remains active.


## Odd interval pulses and stronger base-122 spatial constraints

This checkpoint continues both selected routes. It proves a uniform odd
intermediate-word classification, reduces the base-122 necessary recurrent
region using more spatial coordinates, and sharpens the transient narrow
bound to an attained value. These results do not produce an ordinary
Lychrel number or prove arbitrary auxiliary termination.

### A dyadic interval family in all stationary-positive odd bases

The [interval-pulse proof](odd-interval-pulses.md) covers every
stationary-positive odd b=2m+1>5. Let q<=2 be the number of critical
reference sites and nu=v2(b+5). The possible intermediates W1 in complete
necessary chains W2->W1->S are exactly (nu+1)^q distinct words.

The frozen height recurrence is

    h_0=0, h_(j+1)=beta_j+d_j-1-h_j,
    rho_j=r_j+m*h_j, h_j in {-1,0,1}.

At a critical site i with sign sigma (-1 for A, +1 for D), choose a
length ell in 0..nu. The nonzero interval has alternating heights
h_j=sigma*(-1)^(i-j) for i-ell+1<=j<=i. All other heights are zero.
The intermediate symbols are W1_j=S_j+m*(h_j+h_(j+1)). Adjacent nonzero
heights cancel, so only the two boundary symbols of each interval change.
Every intermediate therefore differs from S in at most four positions.

The new global argument follows the reference orbit backwards from a
critical site. Before critical A, unequal predecessors at distance j have
k=(b+5)/2^(j+1)-1 in C for odd j, and k=b-(b+5)/2^(j+1) in B for even j.
There are exactly nu-1 such states. Writing b+5=2^nu*u, the preceding
equal state has k=(u-3)/2 in A when nu is odd, or k=b+(1-u)/2 in D when
nu is even. The critical orbit excludes u=1 and u=3, so this equal state
is neither an endpoint nor critical. This eliminates the apparent
endpoint excursion that could otherwise continue into another pulse.
The allowed supports are precisely suffixes of these unequal runs
followed by the critical site.

Sufficiency is constructive. Choose second-carry bits around normalized
values zero and 2m so all endpoint digit inequalities hold; opposing
critical sites are sufficiently separated to avoid conflicting choices.
Then choose A=d, D=(rho_next-a) mod2, E=f, and form the explicit input
pair from the raw addition equations. Every selected interval yields
legal columns, including odd m where the first carries need not agree
with the stationary reference. These are necessary paths with unrestricted
terminal carries, not claims about realizable finite centers.

The controls compare complete projected languages, not only counts:
662 favorable bases, 78 critical cases, 955 patterns and constructed paths,
and 154,997 saved language nodes. Independent unbounded integer checks
exclude 758 local violation systems. Base 51 has 16 patterns, base 75 has 25,
base 767 has 3, and targeted base 2555 has 10 with interval length 9. This
records why the older isolated-pulse formula cannot simply be copied
into b=3 modulo4. Actual base 51/base 767 entry delays remain separate
finite-center results; no uniform temporal entry bound follows here.

### Ancestry needs spatial resolution

The [new base-122 region](base122-ancestral-region.md) uses
A_d=Fhat^d(L). A time-t actual orbit starting in L is guaranteed to
belong to A_d for d<=t. Each ordinary inverse stream consumes its first target pair
without emitting a source pair. Thus an l-pair exterior prefix activates
at most l inverse layers, and its frontier nonemptiness is identical
for all ancestry depths d>=l. Full finite-center membership still needs
central flushing; the finite-center languages do not thereby stabilize.

Filtering the previous graph's 3,510 carry endpoints at ancestry depths
one through four removes 12 endpoints and 4 edges, but leaves all 404
recurrent classes. The complete second-coordinate expansion has 12,949
L-compatible words. Its graph has 48,680 carry-labelled endpoints and 24,538
branch-labelled edges. A unique 9,268-word cyclic component is reached by
any infinite projected path within three maps. Deeper ancestry alone
again leaves this component unchanged.

Next refine the 71 two-pair classes whose leading symbol has at most 20
recurrent second symbols. Their first symbols are 121, 126, 134, 149, 164, 224, 233.
Replacing them by all L-compatible third-pair extensions gives 17,996
classes. Exactly 278 forward paths need one extra input pair for target
classification; every expansion closes immediately, using at most three
source pairs. The full adaptive relation has 101792 endpoints and 38,584
edges. Its recurrent region projects onto 9,260 two-pair words, excluding
an additional eight formerly recurrent words listed in the proof.

Ancestry filtering now removes five more recurrent three-pair classes.
They need not individually have empty ancestry frontiers: edge removal
can propagate through the graph. The final relation has 101540 endpoints,
38,536 edges, and one 16,350-class cyclic component with 36,924 internal
edges. Its two-pair projection remains 9,260, versus 12,949 at the start.
The recurrence still admits both branch types and retains maxima seven
narrow and ten broad-only maps. No graph cycle is declared realizable.

For the timing proof, choose fixed times 20, 23, 25. At time 20 an infinite
L rank-zero orbit of initial width at least eight is in the old region.
At time 23 it is in the new two-pair component and has enough actual
history for all saved ancestry filters. Two more maps place it in the
final adaptive component. Its 25-map bound is measured from this eligible
rank-zero start, not from an arbitrary exterior before rank stabilization.

### The transient narrow bound is exactly 24

The [sharp-bound proof](base122-narrow-sharp.md) retains four full pair
coordinates while using the earlier necessary narrow rank as a pruning
condition. For sources in L of rank zero and width at least eight,
a hypothetical 25-map narrow run can start in only two classes:
V=(199,109,129,115), of rank 26, or W=(199,109,129,117), of rank 25.
At time t its remaining 25-t maps require quotient rank at least 25-t.
L membership and rank zero persist, and width increases, so all four
pairs exist at every step.

Enumerate all four-column narrow paths, retain their complete endpoints,
and filter outputs by their L frontier, rank-zero class, and remaining
rank requirement. The exact frontier sizes are

    V:1,1,2,3,5,10,20,40,0,
    W:1,2,3,5,10,20,40,0.

Both possible sources empty before 25 steps. The independent checker
reconstructs all 163 word occurrences and 652 complete carry-labelled
endpoints, including discarded paths. No bound on the remaining center
width or solver result enters this emptiness proof.

The actual L, rank-zero source (467020636721267015351,10) has 24 initial
narrow maps, then a broad-only map. All 71 states and 70 broad maps are
replayed through its first undefined step. This proves sharpness 24 for
the uninterrupted run, not a total lifetime bound. For initial L,
rank-zero width n<8, reaching width eight takes 8-n maps, giving the
simple corollary 24+max(0,8-n), without smaller-width optimality claims.
The positive-rank 95-step counterexample continues to show why rank zero
cannot be dropped.

Unpruned full-word scouts exceeded a 100,000-word cap at time 21 (107,845
from V, 153,359 from W); those capped searches prove no exclusion. A
separate temporal integer rectangle was interrupted before returning a
solver status. It is not used as evidence of satisfiability or emptiness.
The remaining-step rank filter is what makes the complete finite proof
small enough to check directly.

### Preservation and next directions

The next odd step is to analyze deeper predecessors of these explicit
sparse interval words, then close the actual finite central boundaries.
The base-122 step is to impose additional spatial or finite-center
compatibility on the surviving mixed region; the delay theorem rules
out expecting further progress merely by increasing ancestry depth on
the same fixed exterior words. Constructive routes in other compatible
bases, especially 26, and raw-core persistence remain open.

All 3,350 non-overview bindings of results/entry_checkpoint_verification.json
at SHA-256 c4ef5fce7d7a50c4eea17a3922cbeb9cc162b4e0a29446c228b8e4ade7b4f979
are preserved. Only README.md and this experiment log change among those
bound files. Reproduce full integration with

```sh
python3 scripts/run_spatial_tests.py
python3 scripts/audit_spatial_checkpoint.py
python3 scripts/assemble_spatial_checkpoint.py
python3 scripts/verify_spatial_manifest.py
```

Independent mathematical review checked the odd backward valuation run,
endpoint-mode exclusion, critical-neighbor indices, and every digit range
in the constructive path. Separate review checked the sharp narrow
proof's complete starting classes, persistent hypotheses, all four-pair
frontiers, and the actual attaining witness. The spatial-region proof
was checked against its fixed-time ancestry hypotheses and available
source pairs; its graphs were independently rebuilt using different
column and SCC implementations. All reviews passed within the stated
necessary-prefix scope.

Independent integration review also rehashed the 3,350 preserved
predecessor bindings and checked all three packages' current source maps.
Ten temporary baseline and mutation fixtures passed, including rejection
of changed source/result bytes, added result inputs, changed/missing/added
final inputs, and overlapping overview maps. These integrity checks are
separate from the mathematical proofs and the real full regression.

### An explicit family with unbounded interval length

The uniform interval theorem has a further elementary consequence that
requires no enumeration of large root cycles. For every integer j>=1, set

    nu=8j+1, b_j=5*2^nu-5, N_j=2b_j+7=5*2^(nu+1)-3.

Then b_j is three modulo four and v2(b_j+5)=nu. Since 2^8=1 modulo 17
and nu+1=8j+2, N_j is divisible by 17. The signed powers of two modulo 17
are exactly

    {1,2,4,8,16,15,13,9}.

Neither 5 nor -5=12 occurs. Therefore 5 cannot be a signed power of two
modulo N_j either. The frozen stationary-Q classification proves that
every b_j is stationary-positive.

To prove that these positive bases actually have a critical site, use
the [modular reference coordinates](auxiliary-stationary-rays.md).
The root coordinate is w_0=b_j+6, with 2w_0=5 modulo N_j, and one
reference step multiplies w by -2. Critical A has 4w_A=-3 modulo N_j;
critical D has w_D=-w_A. Since nu is odd,

    4*(-2)^nu*w_0 = -5*2^(nu+1) = -3 modulo N_j.

Multiplication by four is invertible modulo the odd N_j, so the root
orbit reaches critical A. The root coordinate is a unit: N_j=2 modulo 5
and 2w_0=5. Its period L is greater than nu, because for 1<=t<=nu,

    0 < |(-2)^t-1| <= 2^nu+1 < N_j,

which rules out N_j dividing (-2)^t-1. Thus the displayed critical site
occurs at phase exactly nu without wrapping around the root cycle.
The interval theorem now supplies a pulse of length nu and at least
nu+1=8j+2 distinct intermediates in complete necessary prefix chains
W2->W1->S, with unrestricted terminal carries. Both the alternating-height
interval length and intermediate-family cardinality are unbounded across
these explicit stationary-positive critical bases. The interval length
is not the number of changed symbols: each interval changes only its two
boundary symbols.

There is also an exact-count subfamily. Put j=3r+1 for integer r>=0:

    nu=24r+9, b=5*2^(24r+9)-5.

Now 7 divides N as well as 17, since nu+1=24r+10 is 1 modulo 3 and two
has order three modulo 7. A power (-2)^t could equal -1 modulo 7 only
when t=3 modulo 6, which is odd. Modulo 17 it could equal -1 only when
t=4 modulo 8, which is even. Hence -1 is absent from the subgroup
generated by -2 modulo N. The root and critical coordinates are units,
so an orbit containing A cannot also contain its negative D. There is
exactly one critical site, q=1, and therefore exactly

    nu+1=24r+10

intermediate words. In particular the first base is 2555, already in the
certified finite controls: L=168, one critical A at phase 9, and ten
intermediates. The subsequent large root cycles are not claimed to have
been enumerated. Their properties follow from the modular argument and
the uniform interval theorem.

Independent read-only mathematical review checked both families against
the frozen coordinate table, the mod 17 positivity obstruction, critical
reachability, and the incompatible mod 7/mod 17 parity conditions. This
corollary is a written deduction from the certified theorem, not a new
serialized computational certificate. It constructs unbounded auxiliary
prefix structures, without asserting finite central realization, an
infinite actual center orbit, or an ordinary Lychrel number.

### Full regression for the spatial checkpoint

The [full regression summary](../results/spatial_checkpoint_test_summary.json)
records 1,122 passing tests, with 305.366 seconds reported by unittest and
314.432 seconds of wrapper wall time. The run binds 869 Python source files,
17 C++ source files, and 700 result inputs; their bytes and inventories
were unchanged throughout the run. This includes the complete independent
base-122 spatial reconstruction and all three new packages' tests. Binding
C++ source bytes does not imply a separate C++ test run.

An earlier execution was interrupted by an environment reset and had no
completion summary. Its incomplete log was retained separately; it is not
counted as a passed run. The successful replacement is the run linked above,
started at 2026-10-20T00:22:22.495456+00:00.

The spatial manifest covers 171 proof and research documents and 511
artifacts. Its assembly requires the tested source and result snapshots to
match the audit, rehashes the full audited inventory, and retains all 3,350
non-overview predecessor bindings. Final verification independently
rehashes every manifest binding and compares the complete current inventory.
The two overview documents were finalized after the regression and before
the audit; no tested Python or result-input file changed in that interval.

## Actual centers, late critical entry, and strict branch densities

This continuation advances the odd-base and base-122 routes in parallel.
The four new packages retain complete derivations, independent arithmetic
checks, and their finite controls. The preceding spatial checkpoint is
frozen at SHA-256
7f795005548805b0668efddf4977f02bd1b93d4664380b85ca289382b26c67d1;
all 3,408 non-overview bindings are preserved. Only README.md and this log
change among the predecessor's bound files.

### Every odd interval intermediate has an actual finite center

The [center theorem](odd-interval-centers.md) resolves the finite-closure
question left by the interval classification. For b=2m+1>5 with stationary
root S of L pairs, let P be specified by critical interval lengths ell_j.
The exact minimum initial width of an actual two-map realization with P
at time one and S at time two is

    2L + (m*sum_j ell_j mod 2).

Every pattern also has a realization at width 2L+1. The proof needs two
different parity identities. The height representation
P_i=S_i+m(h_i+h_(i+1)), with h_0=h_L=0, makes sum(P) even. Every actual Q
output is odd in an odd base. Separately, reducing the exact raw inverse
equation modulo two gives terminal first-carry parity

    a_L+d_L = m*sum_j ell_j mod 2.

This holds for every complete path, including first-carry switches, so it
is a necessity argument rather than a property of one chosen witness.
At initial width exactly 2L, the empty center remaining after all L
prefix pairs can close only when this parity is zero.

The exact width-(2L-1) middle reflection embeds any actual map into the
necessary length-L relation. A hypothetical image in Pre(S) would then
be an even interval word and an odd actual output simultaneously. Thus
finite Pre_(2L-1)(Pre(S)) is empty in every stated odd base. This excludes
the shorter width, but does not exclude the boundary of the entire deeper
basin; the base-51 and base-1535 distinctions remain essential.

The constructive interval path ends in (a,d,0,0,1). For equal a,d, an
empty center gives output middle one and the second map closes with new
pair five. Otherwise append middle z=(epsilon-a+bd)/2, where
epsilon=a+d modulo two. The first output's new pair is t=1+2epsilon;
the second map emits pair 2t+1 and middle 2t. All digits are legal for
m>=4. The source's final prefix pair is 0 or b, whereas S ends in m,
which proves it is nonstationary. Every nonzero interval therefore has
first entry exactly at time two.

For b=5*2^(24r+9)-5, the frozen modular argument gives one critical site
and 24r+10 patterns. The new closure makes their interval lengths, up to
24r+9, actual finite examples. Exactly 12r+5 patterns have minimum width
2L; the other patterns need 2L+1. Independent controls cover 662 bases,
955 patterns, 955 odd-width and 863 even-width witnesses, including 293
nonstationary patterns. Six symbolic center cases and the written parity
proof establish the unbounded result; finite sampling does not.

### A conditional all-time corollary without even-m rigidity

The new short-boundary lemma also extends the logic of the earlier
[finite-entry proof](odd-finite-entry.md). Fix a stated stationary-positive
odd base, and add the explicit necessary-language hypothesis

    W3 -> W2 -> W1 -> S implies W1=S.                 (C)

Then, at every defined time of any actual Q orbit,

    S-depth k>=1 implies initial n>=2L+(2L-2)*(k-1).

Here is the reduction, including the extra boundary step. Set
H=Pre^2(S). Since S->S, hypothesis (C) makes H backward closed. If an
actual width-(2L-1) source mapped into Y in H, choose Y->Z->S and use
the exact center reflection to obtain X*->Y->Z->S. Hypothesis (C) gives
Z=S, so Y lies in Pre(S), contradicting the universal short-boundary
lemma. Any eventual entry from a still shorter source must cross this
excluded boundary, so every initial width below 2L is ruled out.

At widths at least 2L, a first entry later than two maps would violate
(C). Departure from S followed by recovery would also violate (C),
using stationary self-loops to pad a short contrary chain to length
three. Strip the first persistent S block at its first entry j<=2.
The exact stationary padding identity gives an actual residual orbit:
an undefined inner map would change the last outside pair, contrary to
the observed persistence of S. Its initial width is
n+j-2L<=n-(2L-2)<n. Here L>=2, since a length-one root orbit would
require 2b+7 to divide 15, impossible for b>5. Strong induction on n,
including empty residual centers and time zero, proves the displayed
depth bound and excludes finite cycles of positive S-block growth returns.

This is a conditional written deduction, not a newly enumerated basin.
It does not assert (C) for all b=3 modulo four. Indeed the next result
constructs infinitely many counterexamples to (C). Its value is that
first-carry rigidity and the parity of m are no longer needed once the
explicit temporal collapse premise has been established.

### Base 1535: the fourth exact horizon matters

The [base-1535 theorem](base1535-growth.md) has L=360 and one late
critical D at phase 349. Complete avoiding languages A_j have counts

    A0: 1; A1: 5*2^357-1; A2: 9*2^356; A3: 2^361; A4: 0.

Their backward-closed union H has 51*2^356 words and 410 reachable
canonical nodes. All saved basin and short-boundary DAGs use 2,538 nodes.
The exact width-719 predecessor of H has 2^359 words, whereas its
width-718 predecessor is empty. This necessary width-719 boundary is
nonempty, so it cannot be discarded by the interval parity argument.

To decide actual entry from width 719, crossing to width 720 leaves at
most three further maps. The complete list of entry horizons is therefore
one, two, three, **and four**. For each horizon, keep every remaining
target pair and middle digit unrestricted and pull back through exact
finite maps. All four languages are empty; together they use 3,709 nodes.
Checking only the first three would have left a logical gap. The true
all-time minimum entry width is 720.

A fixed 360-pair source U surrounding any m>=0 zero digits first enters
S exactly at time three. The three-row prefix relation has 361 layers
and eight terminal stacks. Processing successive zero pairs gives subset
sizes 8,64,64,64,64, with B4=B3 as actual sets. Every layer admits both
an empty and a middle-zero closure, propagated compatibly through all
three maps. This proves every center length, including m=0; eleven literal
controls at m=0..8,16,31 supplement the fixed-point proof.

First entry is at most three and S cannot be left and later recovered.
Stripping its first block decreases the initial residual width by at
least 720-3=717. Strong induction proves

    S-depth k>=1 implies initial n>=720+717*(k-1).

Delay three is sharp at every width at least 720. A producer-only scout
also found necessary avoiding rank three and threshold 839 in base 3071;
no all-time actual theorem for that base follows from that scout. Its
finite three-step realization below is a separate construction.

### Infinitely many bases with actual three-map first entry

The [late-critical proof](odd-late-critical.md) constructs
W3->W2->P->S for every stationary-positive b=3*2^k-1, k>=3. All three
source prefixes differ from S. The critical site is at phase L-k-2,
class A for even k and D for odd k. The valuation v2(b+5)=2 alone does
not force a two-map entry bound: the critical site's position matters.

The local proof retains all carry switches and digit inequalities. Its
critical-A outer normalized coordinates satisfy, for 2<=j<=k,

    z_j=m/2+(-1)^j*(j+1/2-3*2^(j-2)).

The remaining suffix phases are explicit, and complementation handles
odd k. The inequality m>2k+3 controls the full unbounded suffix. Ordinary
reference columns before that suffix splice it into the complete root
cycle; the critical phase is at least three, so the needed preceding
edge exists. Local controls at all 126 exponents 3..128 and complete
chains in bases 767,1535,3071,49151 check the implementation.

Finite closure is an additional theorem. At even k>=4 append a source
pair x=m; at odd k>=5 append x=3m+1. Explicit terminal stacks carry
this extra pair through all three rows. In the even case, the first
row closes to middle 2m; the next produces pair J=3m+2k; the last emits
pair 8k+2 and middle 4k-1. In the odd case, the first row closes to
middle one; the next produces pair J=m+2k+10; the last emits pair 8k+34
and middle 4k+20. The raw digit bounds follow from m>=2k+2 and
m>=2k+10 respectively. The proof records the intermediate emitted
pairs and all inward carry bits, not merely the final center values.

The resulting actual source has width 2L+2, and the unchanged exterior
flags are false,false,false,true. Thus first entry is exactly three.
The certificate adds 126 compatible centers at exponents 4..129, with
504 independently replayed raw columns, and three complete literal
trajectories in bases 767,1535,3071. Their nine maps are checked using
digit-array addition independently of the producer's integer arithmetic.
The base-49151 literal control also passed during discovery; its full
prefix chain is serialized, while its literal trajectory is recorded
as a discovery control in the proof rather than part of these nine maps.
The remaining exponent k=3 gives nonpositive base 23. For
k=360r+9, both 17 and 181 divide N=3*2^(k+1)+5. Signed powers of two
modulo 17 exclude five, proving stationary positivity. A power of -2
can equal -1 modulo 17 only at t=4 modulo eight, and modulo 181 only
at t=90 modulo 180; these conflict modulo four. Hence there is exactly
one critical site. This proves infinitely many positive bases with
actual three-map first entry. It gives neither minimal width in the
whole family nor a uniform maximum delay for arbitrary sources.

### Base 122: extremal prefix cycles cannot maintain their coordinates

The [density theorem](base122-branch-density.md) starts with the frozen
16,350-class, 36,924-edge recurrent region. For each branch j, a saved
integer potential obeys 8*[branch=j]-1>=p_j(v)-p_j(u) on every edge.
Potential spans are ten and seven. These yield preliminary density bounds
1/8 and 7/8, attained by necessary eight-edge cycles in tight cyclic
components of nine and eight vertices.

Extend only those tight cores by every allowed next pair, retaining all
forward carry endpoints and necessary ancestry frontiers. Narrow-counting
cyclic sets at depths three through six have sizes 10,50,8,0. The temporary
increase at depth four shows why monotone shrinkage must not be assumed.
The broad-only-counting lift is already acyclic at depth three. The
independent checker reconstructs 41,984 raw and 25,392 retained endpoints.

Each lifted tight graph has at most one cyclic component. A path enters
it at most once. Add the complete entry length, recursively bounded
internal length, and exit length, and compare with paths avoiding the
component. This gives at most 84 and 26 consecutive tight edges. Thus
each block of 85 or 27 maps has at least one positive integral slack.
Telescoping the potentials proves, for eligible T-map windows,

    T-10+floor(T/85) <= 8*N1 <= 7*T+7-floor(T/27).

For a hypothetical infinite broad orbit starting in L at zero U-padding
rank and width at least eight, every window starting at time at least
25 is eligible. For a standalone finite window, require all T+1 states
in the recurrent region, initial width at least twelve, and initial
membership in A3. A finite orbit is not presumed to enter the region
after 25 maps. Dividing by T gives

    43/340 <= liminf narrow_frequency
           <= limsup narrow_frequency <= 47/54.

No limiting frequency or sharp endpoints are asserted. These constraints
do not decide whether any infinite actual center orbit exists.

Two failed scouts are retained in the proof. Full three-pair homogeneous
branch propagation left nonempty frontiers, so the prior run bounds seven
and ten were not improved. A bounded C++ cycle-mean scout suggested 1/8;
the final proof instead checks exact integer inequalities on every edge
and reconstructs all spatial lifts independently. No floating-point or
solver status serves as a proof premise.

### Reproduction and next research questions

Each linked proof gives its certificate, independent-validator, and
focused-test commands. The integration commands for these four packages
are

```sh
python3 scripts/run_realization_tests.py
python3 scripts/audit_realization_checkpoint.py
python3 scripts/assemble_realization_checkpoint.py
python3 scripts/verify_realization_manifest.py
```

The next odd-base question is the complete deeper avoiding basin in the
explicit dyadic family: actual three-step examples now exist uniformly,
but a uniform upper delay bound has not been proved. The base-122 question
is compatibility away from the two extremal tight cores, where mixed
paths survive the current density restriction. Both directions still
need exact finite centers or a new global obstruction. No new ordinary
Lychrel number or literature priority is asserted by this checkpoint.

Independent mathematical review checked the interval parity obstruction,
both finite-center parity cases, the conditional all-time deduction,
the complete four-horizon base-1535 exclusion, and the base-122 tight-run
decomposition and density inequalities. The formal late-critical upgrade
was separately reviewed against its terminal stacks, newly emitted middle
pair, central compatibility across all three rows, literal suffix checks, and all
twelve current source bindings; it passed without further changes.
The overview review also checked
that the width-2L empty-center parity condition was not extended to
arbitrary even center widths, and that cyclic-component sizes were not
misreported as cycle lengths.

The integration review ran a normal temporary assembly and final rehash,
then rejected all 15 scope, hash, freshness, inventory, and overview-map
mutations. The final verifier explicitly requires the overview map to
contain exactly README.md and docs/experiments.md. These temporary guard
checks are separate from the mathematical validators and full regression.

### Full regression for the realization checkpoint

The [full regression summary](../results/realization_checkpoint_test_summary.json)
records 1,168 passing tests, with 321.265 seconds reported by unittest and
330.673 seconds of wrapper wall time. The run began at
2026-10-20T01:05:45.578285+00:00 and completed successfully. It binds
889 Python source files, 17 C++ source files, and 712 result inputs;
all their bytes and inventories remained unchanged across the run.
The four new packages contribute 46 tests: six interval-center, fourteen
branch-density, nine base-1535, and seventeen late-critical tests. Binding
C++ source bytes is not a claim that a separate C++ test suite was run.

The realization manifest includes 175 proof and research documents and
523 artifacts. Assembly requires the successful test snapshots to match
the repository audit, freshly rehashes the complete audited inventory,
and retains all 3,408 non-overview spatial-checkpoint bindings. Final
verification independently rehashes every direct manifest binding and
requires the exact current inventory. README.md and this log are finalized
after regression and before audit; no tested source or result input is
changed in that interval. The ongoing Lychrel research goal remains active.


## Arbitrary-width centers and temporal-interface obstructions

This continuation keeps the odd-base and base-122 routes in parallel.
Its frozen predecessor is
[the realization checkpoint](../results/realization_checkpoint_verification.json),
SHA-256 `2e2033642ad66f331ac90f3a52cf64696772d9a07ff640628d9373270e5234aa`.
All 3,480 non-overview bindings must remain unchanged. README.md and this
log are the only revisable previously bound documents. Every new proof
package separates necessary prefix paths from actual finite centers.

### Odd dyadic bases: compatible centers at every positive length

The [center-word theorem](odd-late-center-words.md) fixes the existing
three-step chain W3->W2->P->S in stationary-positive bases
b=3*2^k-1, k>=4. It realizes that chain at every initial width n>=2L+1.
Set h=3*2^(k-2), b=4h-1, m=2h-1. In low-to-high digit order, the
one-digit centers are h-1 for even k and 3h-1 for odd k. For each r>=0,
centers of length r+2 are

    even k: [m,0^r,0];
    odd k:  [2m,(2m)^r,m+1].

The three successive terminal stacks are fixed by the frozen prefix
proof. Each central transduction performs both reverse-and-add passes
with their prescribed incoming and outgoing carry bits, then appends
the pending high digit. That newly generated digit participates in the
next row. This preserves compatibility across all three maps.

For the prescribed stacks, the exact one-digit acceptance intervals are

    even: h-floor((k+2)/4) <= z <= h-1;
    odd:  3h-1 <= z <= 13h/4-floor((k+11)/4).

The proof derives both necessity and sufficiency, including the last
high carry. An empty center cannot close these particular stacks. This
does not assert a global width minimum: another base-1535 prefix reaches
S from width 2L. The new existence theorem applies in particular to the
infinite stationary-positive family k=360j+9.

Every digit is affine in h,k. The checker verifies all addition identities
coefficientwise and proves digit bounds over the unbounded cones
k>=4,h>=2k+4 and k>=5,h>=2k+5 for even and odd exponents respectively.
There are 24 finite affine cases, with center lengths one through twelve
for each parity, comprising 1,080 raw addition columns. The longest case
has six constant-run insertion loops per parity. Insertion at position
six commutes with reversal because its reflected insertion position
lies in the same constant run. Each inserted column has a fixed incoming
and outgoing carry, and the output symbol matches the next pass's input.
These twelve exact loops prove every larger length by induction.

Independent finite controls check all 6,089 one-digit candidates for
exponents four through ten and replay fifteen literal sources across
bases 767,1535,3071, totaling 45 maps. The producer uses integer arithmetic;
the checker uses independently implemented digit-array addition. A
separate mathematical review checked the exact intervals, cone bounds,
all-length insertion argument, carry-stack premises, and all thirteen
source bindings. It found no unresolved issue.

Failed constructions are retained in the proof: zero-filled odd centers
lose the required carry, and appending filler to the one-digit witness
fails in the sampled lengths two through ten. The boundary digits must
also change. A separate bounded residual-center scout reaches its cap
in many bases, while k=9 terminates after 82 inner Q maps. These are
inner-center observations and give neither an infinite orbit nor a full
exterior lifetime after S changes.


### One critical site of valuation two: a sharp conditional entry bound

The [single-critical theorem](odd-single-critical-depth.md) concerns every
stationary-positive odd b>=51 with exactly one critical root site and
v2(b+5)=2. The frozen interval classification leaves only S and two
nonstationary intermediates, P1 and P2, of interval lengths one and two.
The new complete necessary inverse products obey

    Pre^2(P2)=empty,     Pre^3(P1)=empty.

Thus the fourth avoiding prefix language is empty. For an actual source
of width n>=2L, if S is reached at all, the first entry occurs within
three maps. The theorem allows trajectories that never enter S. Together
with the late-center constructions, it gives a sharp conditional bound
in the infinite subfamily b=3*2^(360j+9)-1.

The main proof obligation is resetting every inverse row before the
unique critical site i. Before i-2, the frozen local noncritical invariant
applies. For critical A the equal boundary is D with normalized value
(7m+3)/4; for critical D it is its complement A with (m-3)/4. Neither
is a landmark admitting the invariant's changed mode. Induction across
the inverse rows forces every row into unchanged mode at that boundary.
All but the outermost row also emitted S on the preceding edge, fixing
one second-carry bit. This yields complete supersets of eight incoming
stacks for the twofold product and sixteen for the threefold product.
No later critical carry choice or terminal carry is restricted.

The local A reference values at phases i-2 through i+5 are

    (7m+3)/4, (m-1)/2, m, 0, 2m-1, 4, 2m-10, 22.

The final value is 22; an earlier scratch value 24 was corrected by the
independent recurrence. Splitting m=64t+r over all sixteen residues
r=3 mod4 gives integer affine digits and exact unbounded t intervals.
All 32 cases have the same state-domain counts within each product:

    twofold P2: 8,16,20,20,16,28,24,0;
    threefold P1: 16,64,24,56,64,32,32,0.

The checker reconstructs all 6,720 state-domains by first-digit
sum/difference equations and rational interval bounds, independently of
the producer's input-elimination formula. Twelve whole-root controls,
including every eligible base through 2001, reconstruct 11,098 stack
columns. The uniform theorem comes from the unbounded calculation and
reset proof, rather than extrapolation from these twelve bases.

The proof also retains the elementary obstruction for the prescribed
canonical third word in all positive dyadic bases: its forced normalized
pending digit exceeds the required output at critical phase two, or its
complemented maximum output is too small. The deficit is (m+1)/2. This
excludes a predecessor of that particular word even without the
single-critical hypothesis. It is weaker than classifying all third
words and was not used alone to claim the conditional maximum delay.

The scope boundary has an explicit witness. At valuation three, a local
three-row stack survives the same short window. Its nine stacks and
24 raw columns are saved and independently replayed. This explains why
the current local exclusion cannot simply be extended to higher
valuations; it does not claim root reachability or a literal finite
counterexample. Multiple critical sites also require a new reset argument.

### Base 122: complete periodic interfaces and actual finite-return bounds

The [periodic-interface proof](base122-periodic-interfaces.md) constructs
all reachable spatial carry states for temporal periods p=1,...,9.
Each vertex has p complete forward rows. For every input radial sum
0..242, every legal p-row column is retained if its final output equals
its first input. All 2^p broad exterior branch roots are included, with
no image-language or finite-center filter. Cyclic rotation of temporal
rows is an exact automorphism. The quotient keeps each phase word and
the target's canonicalizing rotation, so quotient paths lift with their
phase alignment preserved.

| p | Vertices | Labelled edges | Maximum dead rank D_p | Forbidden rank-zero return radius R_p |
| --- | ---: | ---: | ---: | ---: |
| 1 | 16 | 16 | 0 | 4 |
| 2 | 32 | 48 | 1 | 4 |
| 3 | 112 | 144 | 3 | 4 |
| 4 | 164 | 288 | 1 | 4 |
| 5 | 37232 | 37424 | 29 | 30 |
| 6 | 33352 | 34240 | 12 | 13 |
| 7 | 20960 | 21824 | 8 | 9 |
| 8 | 34396 | 37760 | 5 | 6 |
| 9 | 179392 | 186368 | 7 | 8 |

For each period, exactly eight vertices can continue indefinitely. They
form the stationary eight-cycle emitting
S=(199,109,129,116,43,133,113,126) identically in every temporal phase.
Every other vertex has a finite remaining path rank. A complete binary
artifact saves all roots, vertices, ranks, phase labels and rotations.
The second C++ implementation enumerates Boolean carries, decodes
rotations row by row, reverses exploration order, and computes ranks by
DFS; the producer uses forced-carry division and sink pruning. Canonical
serialization permits complete byte comparison, beyond matching counts.

An actual p-map trajectory whose first R radial pairs return supplies
a length-R graph path when its initial width is at least 2R. A path of
length R>=h+D_p+1 must spend its first h edges in the live graph: a dead
vertex at depth at most h would have more edges remaining than its rank.
Hence every phase begins with the first h symbols of repeated S.
For an L source of padding rank r, set h=4(r+1); this would force another
U block and contradict its rank. The return radius
4(r+1)+D_p+1 is therefore impossible.

A stronger rank-zero calculation follows all phase masks through four
columns, rotating each mask together with its target carry tuple. In
an actual L trajectory every phase keeps rank zero, so the final mask
must be zero. The maximum remaining ranks are
(-1,-1,-1,-1,25,8,4,1,3), giving R_p=max(4,5+d_p) as in the table.
These are sufficient exclusion radii, without a sharpness claim for
literal centers. They apply only with all p maps defined, initial
membership in L and rank zero, and initial width at least 2R_p.

Finally suppose an infinite broad orbit starts from a finite seed of
width n_0. Its first image belongs to L; all later ranks are at most
r=floor((n_0+1)/8). Fix one p<=9 and R=4(r+1)+D_p+1. Eventually widths
supply R pairs. Coordinatewise eventual p-periodicity would then give
an actual p-map return of these pairs, contradicting the finite bound.
The stabilization time may depend on R. This excludes every such
periodic radial exterior from every finite seed, while leaving the
existence of aperiodic or higher-period infinite orbits unresolved.

The graph proof does not presume that an infinite necessary carry ray
closes a finite center. Its implication is always from an actual finite
trajectory to a necessary finite graph path. The previously frozen
all-width padding-rank theorem supplies the bridge from finite forcing
to the infinite-orbit contradiction.

The full unquotiented period-nine and period-ten scouts hit their
one-million-state caps. Quotient period ten and eleven also hit that
cap; increasing period ten to five million stopped at 5,000,816 states
and 5,244,224 edges. All these runs exited with explicit cap status three.
The completed quotient resolves period nine only. The proof records
all cap counts and does not extrapolate an all-period classification.


### Independent review and reproduction of this continuation

Independent mathematical review accepted the one-digit intervals and
all-length center pumping, then separately accepted the single-critical
reset lemma, exact unbounded parameter coverage and conditional time-three
bound. The canonical-word obstruction and surviving higher-valuation
local witness are preserved alongside the main proof so that successful
constructions and failed generalizations remain inspectable.

Independent review also accepted the complete base-122 graph construction,
cyclic quotient lifting, rank-zero phase-mask alignment, dead-rank forcing
and finite-seed periodic-limit quantifiers. The final read-through checked
the independent Python validator, all 25 source bindings, both compressed
and uncompressed graph digests, and the overview wording.

Integration review accepted the real three-package baseline and rejected
all 57 scope/evidence mutations. Temporary assembly and final-verifier
fixtures rejected eleven freshness and inventory mutations, including
changed binary graph bytes, missing tested inputs and incorrect overview
maps. These isolated guard tests are separate from the full regression
and mathematical validators. The preflight repository audit passed with
all 3,480 prior non-overview bindings preserved.

Package reproduction commands appear in each of the three linked proofs.
The integration sequence is

```sh
python3 scripts/run_periodic_tests.py
python3 scripts/audit_periodic_checkpoint.py
python3 scripts/assemble_periodic_checkpoint.py
python3 scripts/verify_periodic_manifest.py
```

The next odd-base questions are short-source central boundaries and
extension beyond one critical site of valuation two. In base 122, the
remaining temporal questions include periods above nine and aperiodic
exteriors. No result here proves that all surviving necessary structures
have actual centers, or that any actual finite seed survives forever.


### Full regression and final periodic checkpoint

The [full regression summary](../results/periodic_checkpoint_test_summary.json)
records 1,202 passing tests, with 337.047 seconds reported by unittest and
347.717 seconds of wrapper wall time. It began at
2026-10-20T01:54:42.878701+00:00 and completed successfully. The run binds
905 Python source files, 19 C++ source files, and 723 result inputs;
all bytes and inventories were unchanged across the run. The three new
packages contribute 34 tests: seven center-word, nine single-critical,
and eighteen periodic-interface tests. The new periodic-interface tests
compile and execute the independent C++ reconstruction; the source count
of nineteen is not a claim that all nineteen files form a separate test
suite.

The [periodic manifest](../results/periodic_checkpoint_verification.json)
retains 178 proof and research documents and 534 artifacts, including the
complete binary graph evidence. Assembly requires the successful test
snapshots to match the audit, freshly rehashes every audited input, and
preserves all 3,480 non-overview realization-checkpoint bindings. The final
verifier independently rehashes every direct manifest binding and requires
the exact current inventory. README.md and this log are finalized after
regression and before the final audit; no tested source or result input
changes in that interval. The ongoing Lychrel research goal remains active.


## All-width growth, higher-valuation entry, and normalized carries

This continuation follows both selected research routes. All new packages
pin the periodic checkpoint with SHA-256
`d0b5b6106baafa716a9a7840fa93463c2beb4ae2879e1a311f6d18bdb4b8a68f`.
Its 3,544 non-overview bindings remain unchanged; README.md and this
research log are the only revised previously bound files. The conclusions
below concern the stated auxiliary maps and carry relations. No ordinary
reverse-and-add Lychrel number is established.

### Odd single-critical bases: the exact short threshold and all-width depth

The [all-width growth proof](odd-single-critical-growth.md) applies to
stationary-positive odd bases `b>=51` with exactly one critical site and
`v2(b+5)=2`. If S has L radial pairs, every defined iterate from initial
retained width n satisfies

    S-depth d>=1 => n>=2L+(2L-3)(d-1).

Thus the depth is at most `max(0,1+floor((n-2L)/(2L-3)))`. No source
narrower than `2L` ever acquires S. The threshold is attained at time zero;
positive-time attainment at that width is not asserted in every base.
The conditional first-entry bound remains three, sharp in the infinite
dyadic subfamily `k=360j+9` at every width at least `2L+1`. Neither the
depth coefficient nor its bound is claimed optimal.

The main new work is the missing short-center boundary. A width `2L-1`
source can gain its final pair on the next map, leaving four possible
entry horizons. Reflecting its middle digit z into a synthetic pair 2z,
with both carry pairs exchanged, embeds that first map into the complete
necessary prefix relation. The frozen emptiness of `Pre^2(P2)` and
`Pre^3(P1)` implies that every complete four-edge chain into S has its
last predecessor equal to S. This excludes the fourth horizon without
an avoiding assumption on the reflected word.

For the third horizon, the last nonstationary intermediate is P1 or P2.
The P2 branch contradicts complete double-predecessor emptiness. The P1
branch forces odd terminal first-carry parity; the actual width-`2L`
predecessor has an empty center and requires equal first carries. The
first two horizons are excluded by the frozen universal short-boundary
parity lemma. Any smaller source would have to cross width `2L-1`, so
this proves the all-width threshold.

The same full predecessor emptiness prevents S from being lost and later
recovered: stationary self-edges extend a short hypothetical excursion
to a forbidden predecessor chain. Strip S at its first occurrence, at
some j<=3. The compatible literal residual trajectory starts at width
`n+j-2L<=n-(2L-3)`. Strong induction gives the depth bound and excludes
all compatible positive S-block growth cycles, including mixed block
counts. The argument makes no assumption that arbitrary Q trajectories
enter S or terminate.

The certificate retains complete DAGs for all 44 short-width horizons
in eleven bases, totaling 110 exact finite pullbacks and 40,459 nodes.
The independent checker reconstructs the unrestricted targets and every
pullback. All exact source languages are empty. These controls verify
the finite computations; the unbounded base and width implication is the
written proof. Seven tests cover full reconstruction, missing horizons,
wrong widths or roots, incomplete targets, forged emptiness and scope
inflation. Independent analytic review accepted the reflection, all four
horizons, no-recovery argument and width induction.

### A genuine fourth entry at higher valuation

The [higher-valuation package](odd-higher-valuation-entries.md) gives an
actual source in base 3507, with one critical site, `v2(b+5)=3`, root
length 696, and source width 1393. Its first-entry flags at times zero
through four are `[false,false,false,false,true]`. The middle digit is
232. The four chronological terminal rows are

    (0,0,0,0,826), (0,0,1,1,871),
    (1,0,0,0,1),   (0,0,1,0,0).

The low-to-high center words are `[232]`, `[928,826]`, `[2,2,871]`,
`[1747,8,1747,1]`, and `[3497,3,4,3497,0]`. The full outer words and
actual digit trajectory are retained, so this is more than a locally
surviving carry stack.

Complete predecessor products give `Pre^2(P2)=empty`,
`Pre^3(P3)=empty`, and `Pre^4(P1)=empty`. Their first empty phases are
686, 684, and 692, respectively. The interval classification therefore
excludes first entry at time five or later for initial width at least
1392. Combined with the literal example, four is the exact conditional
maximum in this particular base. The scope excludes a uniform
valuation-three theorem and any short-width threshold claim.

A broader census and a proposed uniform short-window argument are
recorded separately in that proof as exploratory evidence. Surviving
unbounded parameter domains invalidate the proposed local cutoff; they
do not establish a complete fifth-entry path. The
[two-critical reset observations](odd-two-critical-reset-observations.md)
also explain why the old single-critical reset cannot simply be reused:
the observed incoming set has 64 states instead of 16. Proving control
of those earlier critical transients remains an analytic obligation.

### Base 122: a period-uniform outer interface and limits on simple invariants

The [carry normal-form proof](base122-carry-normal-form.md) starts with a
complete legal column `(a,d,e,f,k) --x/y--> (A,D,E,F,k')`. Eliminating
its intermediate digits and setting `r=k+e-f`, `r'=k'+E-F` gives

    y=242-r-r'+123(E-f).

All 474,336 raw columns are retained. The exceptions to `A=d` and `E=f`
occur in exactly 1,952 columns, require `x` in `{60,121,182}`, and have
`k'` in `{0,121}`. In an outer temporal cycle, every phase must satisfy
the broad-domain requirement. This eliminates the exceptional columns.
Writing `z=x-121` then gives

    z_next=113-2z+121*f-D,    r'=112-z_next.

The complete temporal graph has one cyclic component with 105 symbols
and 400 carry-labelled arcs. Every positive temporal period is covered
by this first-column representation. No arbitrary-period extension
through all spatial columns is asserted, and the graph alone does not
close a finite center.

Two routes toward simpler all-period invariants were tested. First, the
unconstrained pending-digit transfer is `-2*(2I+T)^(-1)`, with T a cyclic
temporal shift. Its spectral magnitude ranges from `2/3` to `2`, so it
is not uniformly contractive. Digit and carry legality cannot be omitted
from a future contraction argument.

Second, consider a separable additive law
`V(q')+W(y)=V(q)+W(x)` required on every raw column. There are 1,952 row
variables and 243 symbol variables. An exact GF(2) witness has rank
2,193. The real matrix has at least that rank; two independent constant
solutions bound it above by 2,193. Thus every real solution has constant
V and constant W. This rules out this unrestricted additive ansatz,
leaving restricted-language or context-dependent invariants open.

For monotone inequalities of the same separable form, alternating SCC
propagation forces equalities; the numbers of equality classes are
`(1924,124), (565,112), (477,2), (21,2), (21,2)` for rows and symbols.
The largest row class contains 1,932 states, including both outer roots.
The middle symbols 1 through 241 form one class; 0 and 242 share the
other. These constraints are necessary for such a potential. They do
not assert that every remaining class assignment is feasible or that
all monotone potentials are constant.

### Independent review and reproduction

The final all-width proof review checked the complete four-edge implication,
all four short-source horizons, the no-recovery argument, actual residual
transport and strong induction. It also checked that the finite DAG targets
include every legal remaining pair and middle digit, and that every exact
pullback is compared with the independent implementation.

A separate reviewer accepted the base-3507 interval-to-five-map reduction,
all-root product completeness, center closure and actual first-entry flags.
That reviewer additionally reconstructed the whole retained-width integers
and independently replayed all four Q maps. The initial leading retained
digit is zero; the witness is correctly interpreted in the auxiliary
retained-width system, not as a canonical-width ordinary reverse-and-add
example.

The base-122 review checked the normalized algebra and exception proof,
the arbitrary-period first-interface quantifiers, the exact GF(2)-to-real
rank argument, the soundness and limited scope of equality propagation,
and the failed spectral-contraction calculation. Review also accepted the
new two-critical first-site reduction while preserving the unproved status
of the enlarged reset at the second critical site.

Each package has producer, independent validator and focused-test commands
in its linked proof. Together the packages add 31 tests: seven for the
all-width growth controls, nine for the higher-valuation example, and
fifteen for carry normalization. The new integration scripts preserve the
periodic checkpoint and bind exact package scopes, current source bytes,
result inputs, proof documents, and the successful full-regression log.
The integration sequence is

```sh
python3 scripts/run_threshold_tests.py
python3 scripts/audit_threshold_checkpoint.py
python3 scripts/assemble_threshold_checkpoint.py
python3 scripts/verify_threshold_manifest.py
```

The most concrete next odd-base obligation is control of the enlarged
reset after an earlier critical site. Higher valuations also require
longer complete prefix histories than the old local window. In base 122,
the next obligation is a compatible spatial transfer using the normalized
variables while retaining exceptional inner columns. The unrestricted
additive-law obstruction motivates restrictions to reachable histories
or potentials with additional context.

Independent integration review accepted the temporary assembly and final
verifier baseline, then rejected all nine stale-byte, inventory, tested-map
and overview-separation mutations. The three actual package baselines also
passed. All 525 in-memory scope and report mutations were rejected,
including wrong values, wrong scalar types, missing required fields,
checkpoint or status changes, invalid certificate hashes and source-binding
defects. These guard checks are separate from the mathematical proofs and
full regression. No repository bytes were changed by that review.

At the user's request, the [standalone research paper](carry-structures-research-paper.md)
provides an English narrative of the current results and necessary
background, including proof dependencies, retained-width conventions,
complete finite evidence, limitations and research directions. It is an
additional exposition; the topic-specific proof documents and certificates
remain the detailed reproducibility sources.

### Full regression and threshold checkpoint

The [full regression summary](../results/threshold_checkpoint_test_summary.json)
records 1,233 passing tests. Unittest reported 346.495 seconds; the wrapper
elapsed time was 356.990 seconds. The run began at
2026-10-20T02:35:13.349230+00:00 and completed successfully. All 921 Python
sources, 19 C++ sources and 733 result inputs had unchanged bytes and
inventories across the run. The 31 added tests are included in that total.
No further implementation or result-input changes were needed afterward.

The [threshold manifest](../results/threshold_checkpoint_verification.json)
retains 183 proof and research documents and 544 artifacts. It preserves
all 3,544 non-overview bindings of the periodic checkpoint. Assembly
requires the tested source and result-input maps to match the fresh audit,
rehashes every audited input and rejects any inventory change. The final
independent verifier rehashes all direct manifest bindings and requires
exact current inventory equality. The English paper and the two overviews
are finalized before this final audit; mathematical package source and
result bytes remain those exercised by the successful regression.

The Lychrel research goal remains active. These results remove specific
growth mechanisms, construct a longer actual finite entry, and give a
stronger algebraic description of carry compatibility. They do not
establish a new infinite ordinary reverse-and-add orbit.

The standalone manuscript was reviewed against the mathematical packages
and frozen prerequisites. Its retained-width definitions, all four short
horizons, no-recovery argument, induction, finite-base sharpness, arbitrary-
period first-interface scope and real-rank deduction were checked. The review
also checked the three actual two-critical control bases and distinguished
this paper's open questions from the repository's existing base-4073906
ordinary Lychrel family. Mathematical delimiters and all 15 relative links
were checked. The manuscript is additional exposition, with no changes to
tested mathematical code or result artifacts.


## Two-critical resets and lossless spatial normalization

This continuation starts from the verified threshold checkpoint
`333022587057aa022c5bda66d4a7a4e6668c5b26d3651663d0ae5a085c385dda`.
Its independent verifier passed before new files were added, checking
3,608 bindings and the exact 1,933-input inventory. All 3,606 non-overview
bindings remain frozen. The prior checkpoint was completed research
progress; no running process from it was restarted.

### The odd two-critical reduction

The [new reset proof](odd-two-critical-reset.md) covers stationary-positive
odd bases b>=51 with two critical sites and v2(b+5)=2. Before the second
critical window, the first two inverse rows have the reference normalized
pending value, even after histories through the first critical site.
The proof uses prefix-local versions of the one-step bit form, three-height
bound, exact-lift exclusion, and four-mode classification. It does not
assume that the partially processed inverse rows admit a later center.

The seven-column symbolic calculation starts with every carry bit free.
At depth two it excludes the length-two pulse from all 256 normalized
reset stacks; at depth three it excludes the length-one pulse from all
4,096 such stacks. The complete layer counts are, respectively,
`256,124,90,104,56,52,32,0` and
`4096,1008,768,380,192,64,64,0`. Sixteen residue classes of m modulo 64
cover every allowed base without a finite upper bound. The independent
sum/difference checker verifies all 32 cases and 116,576 state-domains.

Consequently `Pre^2(P_(0,2))` is empty uniformly. Combining this with the
frozen first-site argument excludes seven of the eight nonzero interval
selections from a fourth avoiding chain. Only `(0,1)` remains. Its
third-row normalized reset is still unproved; the previous 16-state
carry restriction is unnecessary for the new local theorem.

Nineteen finite controls independently reconstruct 30,778 complete layers
and 5,637,363 state occurrences. Each second-window frontier is exactly
the observed 64-state set. These checks support the remaining conjecture
without supplying an all-base proof. The stronger relaxation allowing an
arbitrary third pending digit leaves local survivors, and the proposed
complemented-root barrier also remains exploratory. Both unsuccessful
shortcuts and the exact missing premise are retained in the topic proof.
The independent mathematical review passed, and all ten package tests
passed. The producer and checker preserve the threshold bindings.


### Exact base-122 spatial carry reconstruction

The [spatial normalization proof](base122-spatial-normalization.md) removes
one redundant carry bit without discarding any exceptional inner column.
For any base b>=2, the raw second-carry defect is determined by the next
normalized value: E-f is +1 at r'=b, -1 at r'=-1, and zero otherwise.
Writing tau_b for the involution exchanging these two endpoints gives
`low+k=r+tau_b(r')`. In base 122, the complemented broad output therefore
satisfies `r'=tau_122(242-r-y)`.

Retain the reduced row `(a,d,e,r)` with r=k+e-f. Once both labels x,y
are prescribed, r', A and u are fixed. The two possible D values change
s+E by only one or two, so at most one makes `(s+E-r')/122` an integer
source f. Every legal target F is then available. This final fact is
essential: it allows successive normalized edges to be joined in the
original relation. A finite reduced paired path has exactly one or two
raw lifts, differing only at its terminal row; an infinite paired path
has exactly one. An earlier four-lift/backward reconstruction and its
apparent all-121 exception were unnecessary and are recorded in the proof.

There are 984 reduced states and 238,632 paired-label transitions, lifting
to all 474,336 raw columns. Of these transitions, 2,928 have one terminal
choice and 235,704 have two. The temporal-ring construction retains the
phase correlations and target rotations for every positive period.
Normalization does not preserve each individual raw state's rank: a
particular hidden carry can be dead even when its normalized row is live.
Exact full-path lifting is the valid premise for the new graph method.

For period nine the rotation quotient shrinks from 179,392 raw vertices
to 394 normalized vertices. The new complete period-eleven graph has 922
vertices and 3,102 labelled edges; period twelve has 38,754 and 44,216.
Their largest dead ranks are 6 and 30. For rank-zero L sources, the
forbidden return radii are respectively 8 and 32, at source width at
least twice that radius. Every completed graph has the same eight-edge
stationary live cycle, so the padding-rank argument additionally excludes
coordinatewise eventually periodic exteriors of periods eleven and twelve
for every finite starting seed of a hypothetical infinite broad orbit.
The full proved set is **1,...,9,11,12**, with a deliberate gap at ten.

The fresh normalized period-ten scout reached its 100,000-state cap after
fully processing 95,409 vertices and 103,527 edges, with 100,025 vertices
discovered. It is an unfinished exploration, not a theorem premise.
Neither of the old capped raw searches was resumed or reclassified.
The exact quotient theorem has no period cutoff; the live-cycle
classification applies only to the listed completed graphs. Arbitrary
periods, aperiodic exteriors, finite-center closure of other surviving
structures, and broad termination remain open.


### Independent reviews and checkpoint integration

The final odd proof was reviewed against the frozen one-step, three-height,
exact-lift, interval, and critical-window arguments. Its prefix extension
uses only bit constraints and does not assume future acceptance of an
inverse row. The third-row gap remains explicit. The base-122 proof was
reviewed independently from the literal raw equations, including all
474,336 local columns, full terminal fibers, infinite lifts, rotation
orientation, the all-live D_p=-1 case, and the quantifiers in the
finite-seed eventual-periodicity argument. The opening finite-word bound
was clarified to fix the exterior root. Independent graph reconstruction
then compared every saved vertex and labelled edge in all eleven graphs,
a total of 42,230 vertices and 51,058 edges.

The integration review accepted six valid mechanics fixtures and rejected
40 mutations of frozen hashes, byte snapshots, inventories, audit freshness,
output exclusions and final manifest bindings. It also accepted both actual
packages and rejected 524 scope, report, graph-metric and provenance
mutations. Scope checks apply to both certificates and reports. Those
fixture checks are separate from the real mathematical regression.

The four new integration scripts preserve the previous checkpoint while
binding the final new sources and result inputs across the regression.
The final audit also checks English-script/control characters, whitespace,
local links, exact inventories, source bindings and syntax. Assembly
requires the test snapshots to match those audited bytes. The independent
final verifier freshly rehashes the complete manifest and rejects files
added or removed after assembly. The only revised old bound files are
README.md and this experiment log. The earlier standalone paper and its
proof dependencies remain frozen at their documented threshold checkpoint.


### Next structural questions

The endpoint identity also gives a concrete connection between the two
routes. For the uncomplemented odd auxiliary Q column, its output y obeys
`y=r+tau_b(r_next)`, hence `r_next=tau_b(y-r)` whenever the argument is
legal. This follows from the all-base algebraic lemma, without asserting
a new third-row reset. It provides a way to track the unresolved normalized
row directly while retaining the first carries and the paired-label
correlations. The omitted high carry alone cannot settle that reset:
the earlier rows still emit variable words that must be accounted for.

In base 122, the smaller exact graph representation permits further
investigation of the remaining period-ten component and other periods.
The immediate proof obligation is to classify complete reachable graphs
or produce a uniform invariant, not to extrapolate the same eight-edge
cycle from the eleven completed cases. Any proposed growing finite-center
structure still needs simultaneous center closure and a proof of continued
iteration. These questions keep the broader Lychrel research goal open.


### Full regression and the spatial-reset checkpoint

The [full regression summary](../results/spatial_reset_checkpoint_test_summary.json)
records **1,254 passing tests**, including all 21 new package tests.
Unittest reported 382.435 seconds; the wrapper
elapsed time was 392.843 seconds. The run began at
2026-10-20T03:19:09.955189+00:00 and completed successfully. All 933 Python sources,
19 C++ sources and 741 result inputs had unchanged bytes and inventories
across the run. No mathematical source or result input was changed afterward.

The [spatial-reset manifest](../results/spatial_reset_checkpoint_verification.json)
retains 185 proof and research documents and 552 artifacts. It preserves
all 3,606 non-overview bindings of the threshold checkpoint, while the two
overviews record the new results. The fresh audit, assembly and independent
final rehash bind the complete current inventory and the exact regression
inputs. The general research goal remains active: this checkpoint proves
new structural restrictions and an exact smaller search representation,
without claiming a new ordinary or decimal Lychrel number.


## Prime-power families, pulse memory, and the completed period-ten graph

This subsequent checkpoint adds three packages to the preserved spatial-reset
baseline. The [paper supplement](carry-structures-research-supplement.md)
organizes their definitions, mathematical arguments, evidence boundaries,
and open obligations in a single independently readable narrative. The
earlier standalone paper remains unchanged.

### An infinite two-critical family at every valuation

The [prime-power proof](odd-prime-power-families.md) starts from
`N_k=1781^k=13^k*137^k`, `b_k=(N_k-7)/2`, for every integer k>=1.
The fixed divisor 137 proves stationary positivity: signed powers of two
have 68th power one there, whereas five has 68th power minus one.
The exact local orders of -2 lift to `12*13^(k-1)` and `68*137^(k-1)`.
Their lcm is `L_k=204*1781^(k-1)`. Local logarithms for 3/5 are both one
modulo four, the gcd of the local orders, so generalized CRT places the
critical A coordinate in the root orbit. The common half-order sends it
to critical D. Exactly two critical sites occur.

The exponent identity `v2(1781^n-1)=2+v2(n)` implies that powers of 1781
exhaust units congruent to one modulo four at every dyadic modulus. For
each nu>=1 exactly one class `k=a_nu mod2^nu` has `v2(b_k+5)=nu`.
The first classes are 0 modulo 2, 1 modulo 4, and 3 modulo 8. Every
class contains infinitely many positive exponents. Their classified
intermediate count is `(nu+1)^2`, and the imported finite-center theorem
realizes every selection in an actual two-map Q trajectory with exact
minimum width `2L_k+(m*(ell_A+ell_D) mod2)`.

The producer records 19 arithmetic members, using k=1,...,16,25,32,64,
and 66 valuation classes, using nu=1,...,64,128,256. The independent
checker enumerates all local logarithm lifts instead of using the
producer's linear congruence. It checks exact orders, both labelled
critical phases, every valuation congruence and minimum-width counts.
Only the first member's length-204 root is materialized. High-valuation
controls use modular powers, not enormous base integers. The unbounded
family assertion rests on the written proof, not the finite controls.

### One remaining pulse and an exact smaller machine

The [pulse-memory theorem](odd-pulse-memory.md) concerns the full class
of stationary-positive odd b>=51 with two critical sites and valuation
two. At the second-site boundary J=i2-2, a possible third-row reset
failure can arise only from an isolated first-site length-one pulse.
The stationary history resets by the preceding theorem, and the
first-site length-two history is already excluded locally.

Sixteen unbounded affine cases prove an exact eight-state seed at
boundary i1+2; the complete four-column counts are 8,16,4,8,8 and total
704 state-domain occurrences. Beyond the seed, the inner inverse row
retains the stationary normalized value and a deterministic alternating
first-carry discrepancy. Its emitted symbols form a two-element alphabet
at each column. Removing it gives an exact single-row inverse automaton,
including all endpoint-switch columns and full target fibers.

The 19 finite controls independently check 11046 root-to-seed layers,
313 tail layers, and 178426 raw state occurrences. The largest observed
outer frontier has 16 normalized rows. All tails disappear 12 through
33 phases after the first critical site. Uniform disappearance is still
unproved. A saved base-887 counterexample rejects the stronger assertion
that every equal reference phase resets the third row. The normalized
discrepancy equation retains endpoint correction terms; deleting those
terms without proof would change the problem.

The separate half-period lemma proves `L/2=2 mod4` in this entire class,
even for composite moduli with repeated prime factors. It supplies an
arithmetic constraint on the remaining tail, not an extinction theorem.

The [family review](odd-prime-power-families-review.md) and
[pulse review](odd-pulse-memory-review.md) independently check the proofs,
implementations, finite-center import, and explicit unproved scopes.
The [additional column review](odd-pulse-memory-column-review.md) preserves
the compact formulas for all five symbolic seed layers and the detailed
full-fiber lifting and discrepancy checks.

A separate [large-parameter annex](odd-prime-pulse-tail-observations.md)
records k=1,5,...,101 in the prime-power family. Advancing only the local
postcritical reference and the reduced row avoids constructing enormous
stationary root words. All 26 sampled tails become empty, over 14385
processed columns in total; the largest base has 1090 bits. The explicit
cap is 10000 columns per parameter. At most 16 projected rows and no outer
endpoint exception were observed. The artifact includes 14 source hashes
and full layer counts. It is producer-only evidence, not independently
replayed and not included among the 28 package tests. Neither observed
bound is promoted to a theorem.

### Closing the period-ten gap

The [new period-ten package](base122-period-ten.md) completes the exact
normalized graph with 176588 vertices, 180090 labelled edges and eight
live stationary states. Its explicit 10000000-state cap is not reached.
The earlier capped scout remains unchanged and correctly described as
incomplete at its own checkpoint.

Two independent C++ engines generate identical complete graph bytes.
One uses direct normalized columns and breadth-first discovery; the
other enumerates Boolean raw columns and uses stack traversal. Their
rank algorithms also differ. Python checks all 1800900 local phase
columns, every canonical rotation, graph reachability, rank recurrence,
prefix-mask layer and recorded witness. The uncompressed artifact has
8574304 bytes.

The maximum dead rank is 100. After the complete depth-four rank-zero
mask filter, 261 states remain with maximum rank 97. Thus an actual
rank-zero L source of width at least 204 cannot return on its first
102 pairs after ten defined broad maps. For rank r the general radius
is `4*(r+1)+101`, with initial width at least twice that radius.
Together with the frozen graphs, coordinatewise eventual exterior
periods **1 through 12** are excluded for every hypothetical infinite
broad orbit starting from a finite seed.

A recorded 101-edge path makes radius 102 sharp only for this necessary
graph and mask filter; it is not asserted to have an actual finite center.
The graph also disproves a shortcut through period-five row repetition:
primitive-period-ten symbol words can break the repeated row symmetry,
increasing finite rank by as much as 87. One saved source has old rank
four, new rank 91, and a primitive-period-ten target of rank 90.

### Delta verification and next priority

All 3650 non-overview bindings of the passed spatial-reset checkpoint
are preserved. Its 1254-test full regression is inherited by byte
identity. The added packages have 28 focused tests; the
[new test report](../results/prime_pulse_checkpoint_test_summary.json)
records their execution and exact input hashes. This is a focused
regression, not a claimed rerun of the full old suite.

The [delta manifest](../results/prime_pulse_checkpoint_verification.json)
binds every new file and both revised overviews. Its verifier rechecks
the frozen baseline, exact new inventory, package source/certificate/report
bindings, test snapshots, English text, Python syntax, local links and
whitespace. Reproduce with:

```sh
python3 -B scripts/check_prime_pulse_checkpoint.py --run-tests
python3 -B scripts/check_prime_pulse_checkpoint.py --write
python3 -B scripts/check_prime_pulse_checkpoint.py
```

The user's next priority is the odd-base proof: establish uniform
extinction or sufficient final normalized-value control of the remaining
single-row tail. Larger base-122 temporal periods remain a secondary
direction. Neither route currently proves arbitrary auxiliary termination
or a new ordinary Lychrel seed. The overall research goal remains active.

## Odd pulse scalar projection and logarithmic transient: 20 October 2026

The [new paper](odd-pulse-scalar-research-paper.md) records three written,
independently reviewed results: exact scalar existence projection through
the first outer boundary, at most 16 normalized rows before that boundary,
and closed initial frontiers under m>=3*2^(T-1)-2T+5. The latter implies
that no base-independent constant extinction phase exists for the exact
incoming-superset tail, even within the qualifying prime-power family.
A separate three-column A/D interval gives sufficient extinction while
retaining an explicit integer discrepancy. Inevitable entry into that
interval is unproved.

The [range scout](odd-pulse-tail-range-scout.md) covers 12,499,994 local
parameters below 100,000,000, with 359,356,505 processed columns and no
cap hits. All 123 special controls, successive delay records, and base
887 give 141 independently replayed raw two-row controls. None of the
123 special controls is positive with exactly two critical sites. The
full range remains a single-producer experiment. Positive q1 base
30,973,311 reaches an exceptional endpoint, so positivity and the
existence of a critical site alone cannot justify endpoint exclusion.

The [scalar validator](odd-pulse-scalar-projection.md) independently
replays all 26 previously producer-only prime-family tails, covering
14385 columns up to a 1090-bit base. All empty before J and none touches
any of {-1,0,b-1,b}; the old scout is preserved unchanged. These are
local seed-tail checks, without enumerating the large root words.

Important failed approaches are retained in the
[independent mathematical review](odd-pulse-scalar-transient-review.md):
a local infinite endpoint-hit family, finite subgroup tests through
exponent 20, and the failure of removing the safe-prefix endpoint margin.
Uniform tail extinction, the third reset, and ordinary Lychrel existence
remain unproved. Existing checkpoint bindings are preserved; only this
log and README are revised among inherited files.

## Pulse memory through endpoints and root arithmetic: 20 October 2026

The [new continuation](odd-pulse-memory-research-continuation.md) proves
an exact pathwise lift through exceptional second-carry switches, a bound
`|s_t|<=6t-11`, and at most `24(3t-5)` normalized rows while the reference
interior reduction applies. The new tagged raw replay covers 184 distinct
controls, 19,267 columns, and 314,276 raw-stack occurrences, including 482
exceptional edge occurrences. No universal bound is inferred from the
observed maximum of three simultaneous memories or 48 normalized rows.

The [occupancy atlas](odd-pulse-extinction-atlas.md) gives all twelve
transitions on L,U,F and four explicit inequality labels. Its complete
length-n first-excursion atlas has `2^(n-1)` words. Base 1455 and family
k=5 disprove mandatory three-A/D encounter before extinction; only six
of 44 distinct archived qualifying controls meet that criterion while
nonempty. A later reference visit after extinction remains compatible
with a possible sufficient proof strategy.

The [root-orbit obstruction](odd-pulse-root-orbit-obstruction.md) has
base 412,316,860,271 and an elementary CRT/order certificate. Its actual
Q root is positive q0, but another positive stationary cycle has two
critical points and a local pulse endpoint at phase 37. This rules out
a root-independent weakening without refuting the actual q2 target.
The [base-four cocycle](odd-pulse-root-arithmetic-cocycle.md) identifies
root membership with a small-numerator orbit condition and preserves
the distinction between necessary memory, exact existence, and formal
whole-cycle symmetry. Uniform extinction and third reset remain open.

The [signed-root visit lemma](odd-pulse-root-visit-occupancy.md) further
proves that exactly one of the root and complemented-root landmarks
occurs at relative phase `3<=t<=J-1`, with `J=i2-i1-2=L/2-2`.
Six small modular comparisons exclude the unusable edge positions.
Its exact one-column occupancy tables show why the mandatory visit alone
does not prove extinction: odd-phase visits kill no nonempty occupancy,
and even-phase visits kill only a specified singleton, away from boundary
residues. The next obligation is the correlation with the critical seed
and any earlier boundary history. Important failed shortcuts and all
intermediate derivations are retained in the English topic notes.

The combined lifted-memory and atlas suite passed 14 tests; the earlier
1,254-test baseline and 28- and 21-test deltas are inherited without rerun.
The [integration audit](odd-pulse-lift-atlas-audit.md) and
[checkpoint verifier](../scripts/check_lift_atlas_checkpoint.py) preserve
2,018 non-overview direct bindings across 2,016 distinct paths. The bounded
threshold scouts now have a [source/output archive](../results/odd_pulse_threshold_scout_archive/README.md);
their n=77 case remains unresolved and no new scan was performed.

## Root windows and uniform extinction in an infinite odd base family

The [new research continuation](odd-pulse-root-window-research-continuation.md)
settles the first-site pulse and third-reset question for every
`N=1781^k`, `b=(N-7)/2`, with `k>=1` and `k=1 mod4`. The integer 1781
is composite, `13*137`. This is an unbounded proof for that qualifying
family, not an extrapolation of the 26 previously checked family tails.
All intermediate arguments and failed shortcuts are retained in English.

The [critical-to-root cocycle](odd-pulse-critical-root-cocycle.md) sharpens
the mandatory visit to `7<=t<=P-4`, where `P=L/2`. It supplies exact
base-four digit-count formulas for the formal memory and an eight-state
potential controlling every actual exceptional history:

    s_t=s_t^0+4Z_t,
    |Z_t|<=floor((t-2)/3),
    |s_t|<=F(t)=2t-3+4*floor((t-2)/3).

The [two-column theorem](odd-pulse-root-window.md) requires
`|s_t|>=m-6` to survive an even signed-root visit and its preceding
column, including paths with previous boundary contacts. In the family,
write `u=1781^(k-1)`, so `P=102u`, `m=(1781u-9)/4`, and both signed
root visits are even. The exact comparison is

    F(t)<=F(P-4)=340u-19,
    (m-6)-F(P-4)=(421u+43)/4>=116.

Thus the entire incoming-superset tail is empty by `t+1<=P-3=J-1`.
The [family proof](odd-pulse-family-extinction.md) combines this with the
frozen history reduction and 4096-triple local exclusion. It proves the
third normalized reset at absolute `i2-2`, then
`Pre^3(P_(0,1))=empty`, and closes all fourth avoiding chains in the
same necessary L-pair prefix relation for this family. General odd-base
extinction, unrestricted all-width entry bounds, arbitrary auxiliary
termination, and ordinary Lychrel existence remain open.

At odd root visits there are explicit two-sided raw windows of every
finite radius. The qualifying family `N=6661^k` supplies their reference
cycles, with an exponent congruence ensuring `m=3 mod2^W`. The windows
satisfy absolute linear memory bounds and the common modulo-four class.
They do not prove critical-seed reachability, compatibility with the
new centered correction band, or failure of general extinction.

Two additional arguments clarify the remaining routes. The
[fiber recovery theorem](odd-pulse-fiber-recovery.md) restores complete
second-carry freedom after two interior targets. A scalar path with at
least two interior states between boundary contacts therefore has a raw
lift. One interior state is insufficient in general: outputs
`(b+1,0,b+1)` give the false scalar continuation `1 -> -1 -> 1 -> -1`.
The [odd-order divisor obstruction](odd-threshold-odd-order-obstruction.md)
resolves the archived threshold n=77 as nonqualifying because 1619
divides its modulus and `(-2)^809=1 mod1619`. It excludes 809 CRT
exponent classes of period 1,309,771. The original unresolved primality
record is preserved; no primality claim about its large cofactor is needed.

The new finite controls have separate roles:

| Control | Checked scope |
| --- | --- |
| Cocycle | 19 arithmetic controls, 39,103 formal phases, 3,840 exceptional-source columns, 16 potential inequalities |
| Root restarts | Two base-887 restarts at the root itself, omitting its preceding column; neither contradicts the two-column theorem |
| Targeted visits | All 44 archived actual tails die before their mandatory signed-root visit; minimum gap 15 |
| Odd local raw propagation | Five unrestricted incoming windows die in 18-33 columns; 7,246,534 component row occurrences, allowing overlap |
| Interior recovery | 18,048 one-column and 24,832 two-column controls, plus 20 false scalar continuations |
| Family arithmetic | Exact affine gap and small modular identities; among 19 archived bases, four pass the whole-half-arc criterion and eleven pass the visit-specific one |

The [composition review](odd-pulse-family-extinction-review.md),
[cocycle and recovery review](odd-pulse-cocycle-and-recovery-review.md),
and [root-window review](odd-pulse-root-window-review.md) independently
check the deductions and their scope. The new focused suite contains
seven tests. The inherited 1,254-test baseline and deltas 28, 21, and 14
are preserved without rerun. The
[integration checkpoint](../scripts/check_root_window_checkpoint.py)
binds the final reports, reviews, paper, and complete new inventory while
preserving 2,052 non-overview direct bindings across 2,044 distinct paths.
The expensive targeted raw replay is retained by source hash rather
than repeated during integration.

A final [centered even-root refinement](odd-pulse-centered-root-criterion.md)
uses the common modulo-four class to raise the necessary memory magnitude
to `m-4`. With the exact formal center, it tests whether the correction
interval can meet one of four necessary classes modulo m. All fourteen
archived even visits pass; bases 2295,2703,5463 are additional to the
eleven covered by the earlier visit-specific bound. All fourteen already
pass the simpler centered magnitude test, so the table does not demonstrate
extra coverage from the full modular test. The five odd visits are outside
the criterion. The document's read-only reproduction recomputes all nineteen
formal memories from exact integer quotient digits; no raw replay is used.
The [unfinished arithmetic routes](odd-pulse-unfinished-arithmetic-routes.md)
retain the character-sum idea, boundary-spacing questions, and modulo-eight
observations with their unresolved assumptions explicit.


## Character estimates, sparse exceptions, and odd-root global extinction

The [new standalone continuation](odd-pulse-character-research-continuation.md)
combines five proof packages while preserving the preceding root-window
checkpoint. All intermediate derivations, including the limitations of
local centering, remain in the topic documents. This continuation makes
three unbounded extinction advances in the qualifying stationary-positive,
two-critical, valuation-two class, with `N=2b+7` and `L=ord_N(-2)`:

- Every even-root instance with `N>=2^96` is extinct by relative J-1.
- Every instance of either root parity with `N>=2^128` and `L>=N/16`
  is extinct by J-1. This includes `N=6661^k`, `k>=13`, `k=1 mod4`.
- The independent-exponent family `N=13^a*29^c*137^d`, with
  `a,c>=0`, `a+c>=1`, `d>=1`, `a+c+2d=3 mod4`, and the prime-power
  family `N=12037^k`, `k=1 mod4`, satisfy uniform extinction without
  a large-modulus cutoff.

Each theorem includes all prior ordinary and exceptional boundary history.
Each gives the third normalized reset and excludes fourth avoiding chains
in the same complete necessary L-pair relation. None proves unrestricted
all-width entry, arbitrary auxiliary termination, or ordinary Lychrel
existence. The smaller moduli and sufficiently short odd-root orbits have
not been exhausted by the existing controls.

The [character proof](odd-pulse-character-bound.md) writes formal memory
as an incomplete parity sum on a coset of the powers of four. Primitive
Gauss estimates, imprimitive inclusion-exclusion, normalized subgroup
averaging, and the time-interval Fourier norm prove

    |s_t^0|<=16N^(3/4)(1+ln N)(2+ln N)+3.

The explicit cutoff comparison is exact:
`72*16*97*98=10950912<2^24`. The universal order bound `L<N/3`
then leaves a positive gap `N/72-5/4` below the even-root survival barrier.
Finite complex-arithmetic controls check identities; their tolerances do
not establish any infinite inequality.

The [boundary-contact classification](odd-pulse-boundary-contact-constraints.md)
finds at most two candidate columns for consecutive boundary contacts on
the critical half-arc. For consecutive exceptional visits k columns apart,
ordinary boundaries inside the gap are retained, and

    4(2^k-1)w=A modN, |A|<=14k+10.

Counting solutions proves `E<=1+M_K(N)+floor(n/(K+1))`, where
`M_K=sum_(k=2)^K(28k+21)gcd(2^k-1,N)`. Thus `E=O(n/log n)` uniformly.
For `N=6661^h`, the exact divisor sum gives the stronger bound
`O(n^(2/3)log(n+2)^(1/3))`, uniformly in h.

The [long-orbit theorem](odd-pulse-long-orbit-extinction.md) uses K=64 and
`N>=2^128` to bound every actual memory throughout the half-arc by m/16.
A second character expansion counts visits to the robust A interval
`21m/32<=r<=43m/64` at even phases. Its discrepancy is at most
`4N^(3/4)(1+ln N)(2+ln N)`. For `L>=N/16` there is a usable visit,
forcing extinction within three columns. The method works at odd-root
instances because it does not require the decisive interval to be the
root window.

The [centered construction](odd-root-centered-compatibility.md) and
Section 9 of the analytic note also show why global information matters.
For every fixed radius there are infinitely many qualifying 6661 powers
with complete local raw windows satisfying `s=s^0` and `Z=0` at every
phase. Alternating translations preserve the raw scalar sums, and the
exact clearance is `(8N-144W-1017)/144`. The new global theorem excludes
seed survival through J in sufficiently large members; it does not rule
out reaching an earlier local window and dying later. Exact formal-memory
agreement does not reconstruct prior history.

The fixed finite controls have separate scopes:

| Package | Controls |
| --- | --- |
| Arithmetic extensions | Four small prime certificates, three product-order cases, eleven product controls, five prime-power controls |
| Centered windows | Three complete local paths, twelve raw columns; no seed-to-window replay |
| Boundary and gaps | 192 raw boundary edges, 1,040 reference columns, 171,798 raw edges, 696 gap certificates, 24 prime-power mass comparisons |
| Analytic parity estimate | 46 primitive and four imprimitive character controls, 84 subgroup sums, 43 interval lengths; theorem constants checked exactly |
| Long-orbit interval estimate | Exact cutoff and density comparisons plus bounded interval-character controls, separately recorded in its report |

The [integration audit](odd-pulse-character-integration-audit.md) links the
independent mathematical reviews. The
[checkpoint verifier](../scripts/check_character_pulse_checkpoint.py)
preserves 2,083 non-overview direct bindings across 2,072 distinct inherited
paths. It binds the final sources, reports, reviews, paper, and new
inventory, with English text, syntax, JSON, links, and whitespace checked.
The inherited 1,254-test baseline and deltas 28, 21, 14, and 7 are retained
without rerun. No old broad scan or expensive raw replay is repeated at
integration.


## Conductor compensation, antipodal counting, and complete 6661 coverage

The [standalone conductor continuation](odd-pulse-conductor-research-continuation.md)
improves the preceding character checkpoint without changing its frozen
non-overview files. In the same qualifying stationary-positive, two-critical,
valuation-two class, the independently reviewed results are now:

| Result | Sufficient hypotheses | Conclusion |
| --- | --- | --- |
| Even-root cutoff | N>=2^28 | Complete incoming-superset extinction by J-1 |
| Either-parity cutoff | N>=2^44 and L>=N/1024 | Same extinction, with all previous boundary histories |
| General length bound | N>=2^44 and L>(200/3)sqrt(N)(1+ln N)+50/3 | Same extinction |
| Entire 6661 family | N=6661^k, every positive k=1 mod4 | Same extinction, including k=1,5,9 |

All four statements inherit the third normalized reset and exclusion of
fourth avoiding chains in the same necessary L-pair inverse-prefix relation.
They do not establish unrestricted auxiliary termination, all-width entry,
or an ordinary Lychrel seed. The remaining smaller moduli and short odd-root
orbits have not been exhausted.

The [conductor refinement](odd-pulse-conductor-refinement.md) retains the
primitive conductor q when expanding an imprimitive character. If R is
the product of missing primes, then `4^omega(R)q<=N`, so the factor
`2^omega(R)` is absorbed by sqrt(q). This proves

    |s_t^0|<=8sqrt(N)(1+ln N)(2+ln N)+3.

The local-order valuation also gives gcd one unless four divides k. For
`k=4*2^a*h`, h odd, it gives
`gcd(2^k-1,N)=gcd(2^(2h)+1,N)<=(2^(2h)+1)/5`. The weighted finite
masses are U_23=130970, U_43=56976822, and U_51=1108095590.
At the even-root cutoff the exact survival margin is
`(571/115200)N-2095573/4>0`.

The [expanded interval proof](odd-pulse-robust-interval-union.md) uses the
even-phase seed congruence `s-2d=3 mod4`. Under |s|<=S and m>=9S+24,
the entire A/C interval

    (7m+S-6)/16<=r<=(11m-S-8)/16

is fatal in three columns; complemented B/D states give two further
intervals. Initial height h=3 is retained near r=m/2. The modulo-four
restriction removes the exceptional beta=-1 escape, while ordinary beta=0
remains in the proof. An actual local path with the wrong residue shows
why the congruence cannot be dropped.

The four coordinate intervals have union F=-F and at S=m/16 satisfy
`|F|>=(31N-855)/128`. Since `4^(P/2)=-1`, any P/2 consecutive indices
contain exactly half the full-orbit hits. The principal character gives
the unit-density main term; the nonprincipal interval bound contributes
error `4sqrt(N)(1+ln N)` after halving. Removing unusable terminal
phases costs at most one hit. This is why an extra time logarithm is
unnecessary in the new encounter condition.

The [cutoff composition](odd-pulse-antipodal-cutoff.md) uses K=51 to make
every actual memory smaller than m/16 at N>=2^44. Its exact margin is
`(104159/127795200)N-283672471497/64`, positive at the cutoff. The
unit density exceeds 6/25. Under L>=N/1024 the usable encounter margin
is greater than `(741/26214400)N-1>0`. The same coarse calculations
with K=52 or denominator 2048 have negative margins at the cutoff;
these failed estimates are recorded without inferring actual survival.

The [6661 refinement](odd-pulse-refined-family-extinction.md) is an
independent analytic route retaining omega(N)=1 and exact short-gap mass
M_64=59535. Its cutoff N>=2^60 covers all qualifying k>=5. The existing
independently validated k=1 archive becomes empty at relative phase 13,
before J-1=1107. This finite bridge closes all positive qualifying
exponents; no huge orbit for k=5 or k=9 is enumerated or replayed.

The [short-orbit analysis](odd-pulse-short-orbit-symbolic-obstructions.md)
constructs two full six-column limiting survivor branches with inverse
maps `(v+80)/64` and `(v+64)/64`. Their concatenations give exponential
word growth. Those complete cycles fail antipodality; a different
twelve-column denominator-thirteen survivor is antipodal but fails
actual root hypotheses. In contrast, actual odd-root membership proves

    2*4^A*5^B<N implies P>=2(A+1)(B+1),
    N<=2*20^floor(sqrt(P/2)).

A weighted count sharpens the rectangular bound but does not bridge
the logarithmic-squared order scale to the analytic encounter threshold.
The [finite-cover attempt](odd-pulse-short-orbit-cover-attempt.md)
preserves further nonqualifying avoidance examples and the arithmetic
conditions they fail. Earlier local-window reachability is not inferred
from extinction at the later required endpoint.

The new exact controls are recorded separately from unbounded proof:

| Package | Recorded controls |
| --- | --- |
| Conductor and gaps | 66 conductor cases, 640 gcd identities, two negative hypothesis controls, 42 mass terms |
| Expanded raw interval | 22,072 parameter cases, 710,752 complete raw sources, 1,420,584 edges; initial exceptional and intermediate ordinary boundaries included |
| Antipodal cutoff | Fifty new mass terms, all rational cutoff margins, two failed-bound controls |
| Limiting language and packing | Two full affine branches, seven periodic words, twelve antipodal-cycle columns, twenty-eight signed residues |
| Complete 6661 family | Exact order/lifting and cutoff arithmetic, plus archived k=1 certificate and validation bindings |

The [integration audit](odd-pulse-conductor-integration-audit.md) records
independent proof reviews. The
[checkpoint verifier](../scripts/check_conductor_pulse_checkpoint.py)
preserves 2,111 non-overview direct bindings across 2,097 distinct paths.
The inherited 1,254 tests and deltas 28,21,14,7 are retained without rerun.
Integration checks source bindings, exact report scope, the new inventory,
English text, local links, JSON, Python syntax, and whitespace; it does
not rerun historical scans or raw-tail replays.

## Arithmetic support and finite fatal words for short odd-root orbits

The [new standalone continuation](odd-pulse-short-orbit-research-continuation.md)
keeps the qualifying stationary-positive, two-critical, valuation-two scope,
with N=2b+7, L=ord_N(-2), P=L/2, and J=P-2. Four new proof packages
have independent reviews. At this historical checkpoint, the general
odd-root theorem remained open. The balanced orbit continuation below
subsequently proves extinction for every qualifying N>=2^44.

The [fixed-support proof](odd-pulse-fixed-support-extinction.md) retains
the exact lifting depth w_p=v_p(2^(p-1)-1). With

    W(N)=product_(p|N) p^min(e_p,w_p),

elementary lifting and CRT prove N/W(N) divides L. Combined with the
frozen antipodal length theorem, N>=2^44 and N>=16W(N)^4 imply complete
first-pulse extinction by J-1. The positive rational margin at the cutoff
is 8232020634. For fixed finite prime support S, the explicit cutoff is
max(2^44,16C_S^4), where C_S=product_(p in S) p^w_p. Only finitely many
potential exceptions remain on that support; the smaller cases have not
been exhausted.

Varying support is also allowed when every e_p>=5w_p at N>=2^44, or
every e_p>=3w_p at N>=2^72. The latter uses L>=N^(2/3) and the exact
threshold coefficient 1285/1536. A failed shortcut is retained:
ord_(1093^2)(-2)=364<1093=N/rad(N). Dropping delayed lifting would
therefore invalidate the general order bound. All qualifying extinction
consequences retain earlier boundary histories and the same third-reset
and fourth-avoiding-chain scope.

The [local-phase proof](odd-pulse-local-phase-arithmetic.md) identifies
odd-root moduli by Jacobi(15,N)=+1 under critical membership. Their
classes modulo 240 are 53,181,197,229. At p-1=2^a q with q odd,
the fourth-root signature (3/5)^q must select the same logarithm phase
modulo four at every prime. Odd roots require one common sign.
This excludes the factor 137 from every odd-root modulus, and excludes
every modulus containing both 6661 and 8389 from critical membership.
It also supplies the complete family N=8389^k, positive k=1 modulo four:
order 2796*8389^(k-1), nonzero lift 7849, logarithm phase two modulo
four, and positivity witness 5^2796=691 modulo 8389. For k>=5 the
frozen analytic theorem applies. The archived complete k=1 superset
is empty at relative phase 14, before J-1=1395, closing the finite bridge.

The [finite-word proof](odd-pulse-short-memory-fatal-words.md) turns a
limiting height word into an exact raw extinction certificate under the
explicit clearance

    dist(v_j,(1/2)Z)>
        [S+2j+2+4(2^j-1)]/(2m).

The actual reference error is at most 2(2^j-1)/m. The induction
excludes boundary exchanges only inside the certified window and permits
all histories before it. A direct integer calculation using s=3 modulo
four enlarges the A/C fatal interval to

    (7m+S-6)/16<=r<=(23m-S-12)/32, m>=9S+24.

The ordinary third-column value gamma=2m is retained; the exceptional
value gamma=2m+1 is excluded by parity. A four-edge wrong-residue
witness records why this step cannot ignore the seed class. With
S=F(P-8)<5L/3, even starts through P-8 are covered, and N>=60L+105
is a simple sufficient local size condition. The four-coordinate union
has size at least (9N-12S-209)/32. Its limiting density is 9/32 when
L/N tends to zero, and it catches the former modulus-17 obstruction.

The [paired-avoidance proof](odd-pulse-short-orbit-paired-avoidance.md)
keeps an important failed relaxation. For h=25u, u positive odd and
coprime to five, N=(4^h+1)/125 has the required modulus congruence,
L=4h, antipodality, and positivity. Both 231K and 385K avoid the old
fixed-budget region F. Eighteen dyadic entries have minimum clearance
53/262144; a uniform perturbation below 2^-36 proves avoidance for
the whole family. However 3/5 and 77 are outside K, so the required
same-orbit and starting-coordinate conditions fail. The actual critical
3K meets old F at P-8. The new time-dependent F4 also catches the
entire paired family at P-16. Neither encounter manufactures an actual
raw seed history for a nonqualifying coset.

The sign-restricted necessary gcd condition
N dividing gcd(4^h+1,3^h-sigma*5^h) remains available for the next
step. Its two sign branches are coprime; local factors from different
branches cannot be combined independently. This arithmetic route gives
no uniform gcd growth estimate. The later balanced orbit argument below
supplies global short-orbit coverage by a different method.

| Package | Exact producer controls | Independent review |
| --- | --- | --- |
| Fixed support | Ten prime certificates, 42 prime-power and eight mixed orders, delayed lifts and failed radical bound | Separate arithmetic reconstruction, additional negative-base lifts, constants and quantifiers |
| Local phase | Eight parity classes, three fixed prime certificates, CRT phase obstruction, archived 8389 base case | Complete proof, small arithmetic, and archived boundary inspection |
| Finite fatal words | 3,168 parameter cases, 101,376 raw sources, 284,268 edges, 700 ordinary boundary rows; 256 clearance cases and 64 rational cylinders | Algebra, 64 cylinders, 80 clearance conditions, four saved raw witness edges; no full scan repeat |
| Paired avoidance | 167 endpoints, 102 atoms, 244 edges; eighteen dyadic entries and 1,100 coset residues | Exact reconstruction and all unbounded arguments, including the new F4 encounter |

The [integration audit](odd-pulse-short-orbit-integration-audit.md) and
[checkpoint verifier](../scripts/check_short_orbit_pulse_checkpoint.py)
preserve the conductor baseline's 2,140 direct non-overview bindings
across 2,125 distinct paths. Only the two overview documents change
among inherited files. The inherited 1,254 tests and deltas 28,21,14,7
are retained without rerunning historical suites or scans. The checker
binds all four reports, four independent reviews, the English continuation,
and exact new inventory. The research goal remains active.

## Balanced orbit counts and uniform qualifying pulse extinction

The [standalone continuation](odd-pulse-balanced-research-continuation.md)
proves complete first-site pulse extinction by J-1 for every
stationary-positive, two-critical, valuation-two odd-base reference with
N=2b+7>=2^44. Both relative root parities and all earlier boundary
histories are covered. The new odd-root sufficient condition is
N>1280 and N>=60L+328, where L=ord_N(-2). It combines with the
inherited range L>=N/1024 at N>=2^44; the exact overlap margin at
that cutoff is 16561393893048. Even roots retain the stronger
inherited cutoff N>=2^28.

These are necessary L-pair auxiliary-prefix results. They imply the
third normalized reset and fourth avoiding-chain exclusion in that
relation. Phase is an inward spatial coordinate, not an iteration
count for ordinary reverse-and-add. Smaller qualifying moduli, other
reference classes, all-width entry, unrestricted auxiliary termination,
and earlier local-window reachability remain separate tasks. This
continuation supplies no new ordinary Lychrel construction; previously
proved ordinary constructions elsewhere in the repository remain valid.

### Exact interval counts force a short orbit encounter

For K=<4> modulo N, the actual odd-root condition gives 3K=5K.
The two scaled orbits therefore have exactly equal counts in every
interval. The [balanced-cover proof](odd-pulse-balanced-orbit-cover.md)
uses the closed core

    E=[57,91]/512 union [165,199]/512
      union [313,347]/512 union [421,455]/512,

with open bands of radius 1/4096 removed around 9/64,23/64,41/64,
and 55/64. The resulting antipodal set H has eight components.
For every N>1280 coprime to thirty with 3K=5K, the scaled coset
3K/N meets H. This arithmetic theorem needs neither primality nor
an order-length bound, but it uses the actual starting orbit K
containing 1/N; arbitrary translated cosets are not covered.

Pulling H back by three and five, adding 256-bin boundaries, and
closing endpoints under multiplication by four produces an exact
partition on denominator 61440. It has 1953 endpoints, 1024 safe
open atoms, and 2160 edges. The strongly connected component
containing atom zero, (0,1/1280), has 386 vertices and 852 edges.
The [integer certificate](../results/odd_pulse_balanced_orbit_cover_certificate.json)
has vertex potentials V and common bin weights lambda satisfying

    V_i-V_j+lambda_(bin3(i))-lambda_(bin5(i))>=0.

The four nonself exits from atom zero have cost one. A positive
periodic orbit starting at 1/N must take an exit. Summing costs
around it gives a positive result; telescoping potentials and
equal bin counts give zero. The contradiction proves the encounter.
Two independent implementations reconstruct the graph and check all
852 inequalities without importing the authored builder or a solver.
The archived unpunctured certificate has 248 vertices and 558 edges;
it records the successful encounter step before terminal timing was
resolved.

### Every encounter supplies a usable fatal window

At even phases, w_t=-3*4^((t-2)/2) modulo N. Antipodality supplies
an H hit in phases 2,4,...,P, where P=L/2 and J=P-2. Use the
all-history budget S=F(P-6)<5L/3, with
F(t)=2t-3+4floor((t-2)/3). The exact four-column core inclusion
requires N>=32S+328 and N>=16S+252; the local size requirement
is N>=36S+105. All follow from N>=60L+328.

The terminal values at P and P-2 are outside E. At P-4, only
coefficients 9 and 41 in (aN+3)/64 can meet E, and both fall within
the removed bands. At P-6, only coefficients 41,89,169,217 in
(aN+3)/256 can meet E. All four are in the old three-column
region when 3N>=16S+143. The eight endpoint margins are checked
exactly. These three columns end at P-3=J-1; earlier hits use
four columns. The [independent temporal review](odd-pulse-same-orbit-arithmetic-balanced-review.md)
checks this full composition and the short/long overlap, and rejects
a deliberately altered graph potential.

### Parallel structures and the limits of relaxed arguments

The [order-absorption derivation](odd-pulse-same-orbit-arithmetic-bounds.md)
proves L=lcm(D,M)=DM/gcd(D,M), with D the lcm of prime orders
and M=N/W the lifted prime-power factor. Weighted-squareful
exponents with bounded absorption yield eventual extinction, as
does a fixed cofactor with a varying prime. Their explicit
extinction cutoffs are subsumed by the uniform theorem; the
arithmetic identities and terminal residue calculations remain useful.

The [new paired family](odd-pulse-four-column-paired-endpoints.md),
N=(4^h+1)/125 with h=25u, u positive and coprime to thirty, has
distinct cosets 549K and 915K avoiding the closed limiting F4 region.
It retains positivity, antipodality, and the modulus congruence, but
3/5 and 183 are outside K. The bin [3/64,4/64) has counts two
and zero. This supplies an unbounded obstruction to treating two
separate avoiding cosets as the actual equal coset.

The [longer-language proof](odd-pulse-longer-fatal-language.md)
gives the exact four-state recurrence

    M=[1 0 0 1]
      [1 1 0 2]
      [0 1 0 0]
      [0 1 1 1],
    U_(q+4)=3U_(q+3)-U_(q+2)+2U_(q+1)-U_q,
    U_0,U_1,U_2,U_3=2,7,20,57.

The total surviving length at 2q columns is U_q/4^q, bounded by
(83/17)(5/7)^q. For fixed initial low carry and incoming budget S,
the number of possible raw surviving starts after even k=2q columns
is at most

    2U_q*(floor(m/2^(k+1))+1)
      +5(k+1)(S+k-2)+50*2^k-25.

This includes all failed clearance guards and gives density zero
when S=o(m) and k grows at the stated controlled rate. It does
not force a prescribed arithmetic orbit to leave the survivor set.
Indeed, Horder=25+150k, k>=0 and k!=4 modulo five, gives
N=(4^Horder+1)/125 and n=(53N+391)/252 with a full-occupancy
antipodal limiting cycle from u_0=4n/N of period 4Horder. Every
member fails 3/5 in K. The explicit affine construction therefore
explains why arbitrary word length alone does not replace actual
root arithmetic, without asserting a finite-base raw survivor.

### Evidence and preservation

| Package | New authored controls | Independent evidence |
| --- | --- | --- |
| Balanced cover | 1410 integer inequalities in two certificates; terminal arithmetic and five selected cosets | Two final-graph reconstructions; one complete temporal and cutoff review |
| Order absorption | 28 local orders, four mixed orders, sixteen terminal classes, and the 11701 example | Exact arithmetic reconstruction and source-bound proof review |
| Paired F4 avoidance | 139 endpoints, 66 atoms, 116 edges; twenty dyadic entries and 1900 coset residues | Independent graph, endpoint direction, family, and bin-count review |
| Longer fatal language | 24 states, thirteen depths, three grids, 32 raw cases/7680 edges, six branches, and 2100 cycle columns | Independent recurrence, grids, branches, cycles, and all saved raw guards; raw edges not replayed |

The [integration audit](odd-pulse-balanced-integration-audit.md) and
[new checkpoint verifier](../scripts/check_balanced_pulse_checkpoint.py)
preserve 2156 direct non-overview bindings across 2145 distinct paths.
Only README.md and this experiment overview change among inherited
files. The 27 new bound files plus the manifest contain four authored
reports, three independent checker reports, five review notes, the
certificate, and the English continuation. The checker validates 65
report source bindings and six additional review-table bindings.
The inherited 1254 tests and deltas [28,21,14,7] are retained without
rerunning historical suites or scans. The research goal remains active;
the next priority is lowering the cutoff and resolving the smaller
qualifying moduli.

## Lower uniform cutoff and complete bounded orders

The [new standalone continuation](odd-pulse-residual-research-continuation.md)
lowers the uniform sufficient cutoff from N=2b+7>=2^44 to **N>=2^28**,
a factor of 65536. Every qualifying stationary-positive, two-critical,
valuation-two odd-base reference in that range has complete first-site
pulse extinction by J-1, for either relative root parity and every earlier
boundary history. The theorem remains within the necessary L-pair
inverse-prefix relation, yielding its third normalized reset and fourth
avoiding-chain exclusion.

### Memory proof and retained intermediate derivations

The [initial adaptive memory proof](odd-pulse-adaptive-memory-bound.md)
shows that unit reference coordinates remove the previous exceptional-gap
gcd loss. For gaps of length k>=2, only nonzero multiples of
d=gcd(2^k-1,N) can occur; their total solution count is at most 28k+20.
This gives a uniform O(n^(2/3)) exceptional-visit bound. Antipodality
annihilates every even time Fourier frequency. Together these prove the
intermediate cutoff 2^30, which remains archived with its independent
review.

The [half-character supplement](odd-pulse-adaptive-memory-half-character.md)
factors imprimitive half-sums exactly into a primitive half-sum and
product_(p|R)(1-psi(p)). Odd primitive frequency pairing supplies the
bound sqrt(q)*[(8/25)ln q+109/300] for qualifying conductors. Charging
the length of short exceptional gaps as well gives

    E<=1+n/(K+1)+W_K,
    W_K=(14/3)K^2+(58/3)K-48+48/(K+1).

At K=167 the combined all-history memory bound is strictly below
(N-105)/36 for every N>=2^28. The exact positive margin at the cutoff
is 506943471155623/820312500; monotonicity proves the estimate for
every larger N. The [general budget interface](odd-pulse-budgeted-finite-bridge.md)
then transfers the frozen balanced encounter to odd-root extinction.
The centered compulsory-root barrier proves the even-root case directly.
Both temporal compositions have independent review.

### Complete classification below an order bound

For L=4h with h odd, every qualifying odd-root modulus divides one of
gcd(4^h+1,3^h-sigma*5^h), sigma=+1 or -1. This finite divisor
reduction gives an exhaustive order-bounded classification without any
ceiling on N. For h<=2001, equivalently L<=8004, the exact counts are:

| Stage | Count |
| --- | ---: |
| Signed gcd calculations | 2002 |
| Nontrivial gcds factored completely | 527 |
| Divisor incidences from nontrivial gcds | 1680 |
| Modulus-congruence candidates | 335 |
| Exact-order candidates | 101 |
| Even ratio logarithms | 60 |
| Positive qualifying odd-root moduli | 9 |

The nine are 6661, 8389, 9829, 11701, 20101, 23269, 57781,
82021, and 484069. Their complete outer pulse frontiers first become
empty at phases 13, 14, 33, 25, 14, 14, 18, 16, and 23 respectively.
The new raw certificate contains 2440 edges and 2472 complete
source/output sets, including empty sets. An independent inverter
reconstructs every set from all four incoming rows. It permits boundary
rows; their absence in these examples is an observed result.

The classification proves the global minimum qualifying odd-root order
is 1284, attained only at N=57781. Since L<N/3, the first six listed
moduli are also the complete qualifying odd-root list for N<=24012.
In particular, the minimum qualifying odd-root modulus is 6661.

The [same arithmetic package](odd-pulse-residual-arithmetic.md) proves
extinction for every N=109^a*4441^b with a,b>=1 and a+2b=3 modulo four.
Its proof already closes using the frozen 2^44 theorem and two explicit
exceptions; only its first member lies below 2^28. The counterexample
N=3597109 retains a failed shortcut: synchronized local fourth-root signs
do not guarantee compatible ratio logarithms modulo the odd-order overlap.

### Review, preservation, and remaining scope

The [integration audit](odd-pulse-residual-integration-audit.md) binds
four authored reports and four independent checker reports, with 94
report source bindings and three additional review-table bindings. The
new checker preserves 2189 predecessor non-overview bindings across
2173 distinct paths. Only README.md and this overview change among
inherited files. There are 27 new bound files plus the new manifest.

```sh
python3 -B scripts/check_residual_pulse_checkpoint.py
```

The inherited 1254 tests and deltas [28,21,14,7] remain retained.
New targeted raw replays were performed for these nine cases; no old
census, historical suite, or broad modulus scan was rerun. The analytic
proofs use exact estimates and independent mathematical reviews; the
finite controls are not used as substitutes for unbounded arguments.

The former 2^44 and intermediate 2^30 cutoffs remain valid historical
sufficient results, superseded by the present 2^28 cutoff. Any unresolved
qualifying odd-root case must satisfy N<2^28 and L>8004, hence L>=8012
and N>24036, after removing previously proved families and cases.
Smaller even-root cases, other reference classes, all-width entry, and
unrestricted auxiliary termination remain separate. No new ordinary
Lychrel construction follows from this continuation. The research goal
remains active, with the remaining smaller qualifying range as the next
proof target.

## Complete valuation-two pulse extinction and all-width stationary growth

The [new standalone continuation](odd-pulse-completion-research-continuation.md)
closes the smaller-range problem left by the preceding checkpoint.
Every stationary-positive odd b>=51 with two critical sites and
v2(b+5)=2 has complete first-site pulse extinction by J-1, for either
relative root parity and every earlier boundary history. No modulus
or reference-order restriction remains within that class.

### Exhaustive analytic and finite composition

The frozen N=2b+7>=2^28 theorem supplies the unbounded part. For
L=ord_N(-2)<=8004, the new even-root divisor reduction is

    N divides gcd(4^h+1,3^(2h)+5^(2h)), L=4h, h odd.

The [complete even-order classification](odd-pulse-finite-arithmetic-even-orders.md)
checks all 1001 odd h<=2001. It has 626 nontrivial factorizations,
5037 divisor incidences, 1052 congruence candidates, 431 exact-order
candidates, 83 odd ratio logarithms, and 27 positive qualifiers.
The [independent reconstruction](odd-pulse-finite-arithmetic-even-orders-review.md)
rebuilds every gcd, factorization, and candidate disposition and directly
measures candidate orders by first return. Twenty-six qualifiers have
direct F4 windows. At N=1781 the compulsory centered-root visit at
phase 90 has all-history memory at most 293, below the survivor
requirement 439; extinction follows by 91, before J-1=99.

Together with the nine frozen odd-root cases, this gives all 36
qualifying moduli with L<=8004, without a modulus ceiling. Exactly
21 lie below 24037. The minimum qualifying two-critical modulus is
1781, corresponding to base 887.

The remaining range has L>=8012 and P>=4006, so every even start
t<=3998 is usable. The [finite cover](odd-pulse-finite-cover-scan.md)
checks every N=5 modulo sixteen with 24037<=N<2^28 using exact
integer F4 inequalities and the all-history budget

    F(t)=2t-3+4 floor((t-2)/3).

| Complete scan statistic | Value |
| --- | ---: |
| Moduli tested | 16775714 |
| Moduli with a sufficient window | 16775697 |
| Failures requiring arithmetic exclusion | 17 |
| Even-phase points evaluated | 246261907 |
| Largest successful first-hit phase | 120 |
| Corresponding sufficient extinction bound | 124 |
| Sum of successful first-hit phases | 492473576 |

A [separate radial implementation](odd-pulse-finite-cover-review.md)
reconstructs the entire domain and compares every byte of the complete
first-hit stream. The compressed archive contains 33551428 uncompressed
bytes, including a zero for each failure. All seventeen failures are
nonqualifying: sixteen are not coprime to 30, and the remaining
617093=43*113*127 cannot have the required antipodal identity because
-2 has odd order seven modulo 43. A failed sufficient test is never
treated as pulse survival. The three proof ranges exhaust the class.

### Stronger predecessor exclusion and finite centers

The [new growth deduction](odd-two-critical-growth-completion.md)
uses complete extinction to prove

    Pre^2(P_(1,ell2))=empty for ell2=0,1,2.

Each output agrees with the isolated first-site pulse before the second
site's earliest modification, and the complete incoming superset dies
strictly before that boundary. Together with the frozen length-two
exclusions, only P*=P_(0,1) can have a twofold predecessor among the
nonstationary interval words, and Pre^3(P*) is empty. Every complete
four-edge chain into S therefore has penultimate word S, with no
avoidance restriction.

This gives conditional entry within three maps and excludes loss followed
by recovery. Reflection of a width-(2L-1) source creates a full necessary
edge. The universal short-boundary lemma excludes its first two entry
horizons, the four-edge result excludes the fourth, and terminal carry
parity for P* excludes the third. Every smaller source must cross that
width. Exact stationary padding and strong induction then give, for
every initial retained width n and every defined iterate,

    S-depth>=d>=1 => n>=2L+(2L-3)(d-1).

The [independent growth review](odd-two-critical-growth-completion-review.md)
checks the written all-base implication and complete language DAGs for
bases 887, 3327, and 4191. It reconstructs 24 necessary exclusions,
12 actual short-source horizons, and 181033 saved nodes, with every
free pair sum and center digit retained. Five corrupted-certificate
controls are rejected. The proof documents why P_(1,1) cannot be
removed by terminal parity alone, and why avoiding-language emptiness
would be insufficient for the stationary self-edge argument.

The initial recursive certificate attempt hit Python 3.12's C-recursion
constraint after base 887. Increasing Python and process stack limits
did not resolve it. The completed producer and independent checker use
explicit iterative traversals and retain all language alternatives;
no inherited implementation changes.

### Unified corollary, review, and preservation

The paper combines the new two-critical theorem with the frozen
single-critical result. At zero critical sites the interval family
contains only S, giving one-map conditional entry, no recovery, and
the stronger depth coefficient 2L-1. The same short-boundary lemma
and padding induction include times zero and one directly.

Thus every stationary-positive odd b>=51 with v2(b+5)=2 has the
common all-width bound above, irrespective of critical-site count.
For this corollary L means the length of the primitive stationary word;
the special two-critical order identity is not assumed at other critical
counts. The [paper review](odd-pulse-completion-paper-review.md) separately
checks the composition and this distinction.

The [integration audit](odd-pulse-completion-integration-audit.md) binds
three authored evidence packages, three independent reconstruction
packages, the paper, and its review. Their six reports and certificate
check 88 source bindings, with additional paper-review table bindings.
All 2216 inherited direct non-overview bindings across 2201 paths remain
unchanged. Only README.md and this overview change among inherited
files. There are 27 new bound files plus the new manifest.

```sh
python3 -B scripts/check_complete_pulse_checkpoint.py
```

The inherited 1254 tests and deltas [28,21,14,7] remain retained.
A new broad bounded sufficient-window scan was performed and independently
reproduced over its entire domain. No old raw census or historical test
suite was rerun. Integration checks saved reports, source hashes, exact
inventory, and the complete archive rather than rerunning the producers.

This completes the specified two-critical pulse class and the common
valuation-two stationary-growth bound. Other valuations, nonstationary
infinite auxiliary trajectories, and connections to new ordinary Lychrel
constructions remain open research directions. No new ordinary Lychrel
construction follows from this continuation. The research goal remains
active, with other odd-base valuations as the next structural proof target.

## Higher odd valuations: local exclusions, minimum width, and arithmetic limits

The [standalone continuation](odd-higher-valuation-research-continuation.md)
separates three new proof tasks: uniform local prefix extinction at
valuation three, actual short finite-center closure in base 3507,
and arithmetic restrictions on the remaining one-row tail. All important
intermediate arguments and failed extensions are retained in the linked
notes and exact evidence.

### Complete local products over an unbounded parameter domain

For every stationary-positive odd b>=51 with v2(b+5)=3, write
m=(b-1)/2=8t+1, t>=3. The first critical site's reset at i-3
provides a complete incoming superset. Exact affine products prove

    Pre^2(P_first,2)=empty by boundary i+5,
    Pre^3(P_first,3)=empty by boundary i+3.

The [local package](odd-valuation-three-local-windows.md) retains 28
complete layers and 1276 affine state/domain records. Its independent
sum/difference reconstruction rejects seven corrupted certificates.
The terminal digit gaps are m-17 and (m-1)/2, both positive. With two
critical sites, their separation is at least eight, so every second
interval of length zero through three starts changing columns only
after those used in the first-site exclusion. No reset after an earlier
uncontrolled pulse is assumed.

The length-one seeds have 8 raw / 2 normalized states at depth two
and 48 raw / 6 normalized states at depth three. The first inner row
can be deleted exactly on the interior reference segment; the coupled
middle row at depth three cannot be deleted merely from its initial
value. A universal local double-predecessor P3 survivor is saved, which
prevents a stronger same-window exclusion without extra reachability
information.

### New memory and the failure of an old shortcut

The [memory supplement](odd-valuation-three-memory-window.md) rederives
s_2=1, h_2=-3 and the exact lifted updates for the changed seed. Every
earlier legal boundary history obeys |s_j|<=6j-11. A sufficient
parity-free four-column window is

    (11m+S+8)/16<=r<=(23m-S-12)/32, m>=9S+24.

Its stronger lower bound prevents the exceptional 2m+1 to -1 exchange.
There are 208 exact endpoint margin checks and 456 selected complete
raw windows. A [separate mathematical review](odd-valuation-three-local-memory-mathematical-review.md)
checks the reset, exact deletion, memory recurrence, complement scope,
and 26 independently minimized inequalities. None of these local
results proves inevitable encounter or uniform P1 extinction.

The [arithmetic note](odd-higher-valuation-arithmetic-pulse-obstructions.md)
proves the single-critical reference family

    N=7^a*17^e*59^c, a,e,c>=1, a+c even,
    L=696*7^(a-1)*17^(e-1)*59^(c-1).

Its exact valuation-three subclass has a odd and c=7-2a-4e modulo
eight, including N=7021^k, positive k=1 modulo eight. An unbounded
raw counterexample at m=16u+1, u>=2, disproves extending the old
larger F4 parity argument unchanged. The counterexample is local and
not asserted reachable from a pulse seed.

On the new family, an even-phase A/C exceptional exchange requires
s=7 modulo eight and 13-4s in -48*<4> modulo N. All twenty memories
with |s|<81 fail at one of 7,17,59. This repairs the A/C extension
strip under the local output/lift hypotheses and S<=80, but does not
prove that the pulse reaches it with that budget. At s=-81 the numerator
337 passes at every lifted family member, showing the limit of this
membership-only argument. No infinite family of fourth-entry witnesses
is inferred from the arithmetic family.

### Exact minimum finite width in base 3507

The [new short-entry theorem](odd-higher-valuation-short-entry.md)
uses the frozen unrestricted five-edge prefix conclusion to reduce
all possible entry times from width1391 to the single horizon four.
It computes the entire width1395 target language S,x,z, containing
24594591 radial words, and five exact actual pullbacks. Width1391 is
nonempty; width1390 is empty. Since every smaller source must cross
1390, and every entering width1391 source first enters at four, this
proves the all-time minimum1391.

The saved literal source has leading digit1751 and middle digit206;
its initial retained width is canonical. Its five prefix flags are
false,false,false,false,true. The [independent reconstruction](odd-higher-valuation-short-entry-review.md)
checks eleven finite pullbacks, 7841 certificate nodes, and 11140
literal addition columns; five corruption controls are rejected.
The all-width consequence is

    S-depth>=d>=1 implies n>=1391+1388(d-1).

This excludes compatible positive stationary-block growth cycles in
base3507, including mixed block counts. It is not a proof of arbitrary
auxiliary termination. The review also proves a general boundary-union
criterion: include every allowed actual entry horizon before pulling
the language down to smaller widths. A single maximum-horizon pullback
can otherwise miss a trajectory that becomes undefined after an earlier
entry.

### Preservation and remaining target

The [integration audit](odd-higher-valuation-integration-audit.md)
binds the new proof packages and reviews. The complete valuation-two
baseline retains all 2242 direct non-overview bindings over 2229 paths.
Historical suites and producers were not rerun during integration.
The next proof target is a usable fatal-window encounter, or a stronger
reachable-state invariant, for the valuation-three length-one tail.
No new ordinary Lychrel construction follows from this continuation.
The research goal remains active.

## Selective valuation-three extinction and the coupled-row obstruction

The [new continuation](odd-valuation-three-selective-research-continuation.md)
corrects an overly broad next target: the frozen actual fourth-entry
witness in base3507 already supplies complete double and triple
predecessors of P1. Universal disappearance of that one-row tail before
the root is false. This does not invalidate the conditional local windows
or the base-specific fourth-predecessor exclusion.

The [mantissa selection theorem](odd-valuation-three-mantissa-extinction.md)
proves Pre^2(P1)=empty for infinitely many bases in
N_k=7021*2401^k. The exact predicate is

    179*N_k<=1024*(3*4^t)<=181*N_k.

It forces a usable four-column parity-free extinction window at relative
phase2t+2, retaining every earlier boundary history. The equivalent
base-four mantissa interval is [192/181,192/179]. Irrational rotation
by log_4(2401) proves infinitely many hits. The all-width consequence
for each selected single-critical base is minimum width2L and
n>=2L+(2L-3)(d-1), with L=696*7^(4k). The proof excludes short
sources by actual empty-center parity before applying width induction.

Exact selection through1000 gives k=167,276,398,507,616,738,847,969.
The first four controls compare15192 complete projected frontiers from
all raw two-row seed stacks. They check30376 raw row-columns; the
maximum parameter has5707 binary digits, and no full stationary word
is enumerated. Four deliberately corrupted certificates are rejected.
The normalized producer and raw checker are separate equation paths
by one author. A separate end-to-end mathematical review of this new
infinitude-to-growth composition is not recorded at creation.

The [exceptional-memory proof](odd-valuation-three-exceptional-memory.md)
and its [independent review](odd-valuation-three-exceptional-memory-review.md)
prove |Z_j|<=floor((j-2)/3), hence
|s_j|<=2j-3+4floor((j-2)/3). Events can have gap two: the potential
bounds their signed contribution, not three-column event spacing.
Critical membership and Jacobi signs give ord_N(2)=ord_N(-2).
Unit cancellation then bounds the number of gap-k starts by28k+20;
weighted gap counting yields a uniform O(n^(2/3)) exceptional correction
on an interior nonrepeating segment n<L. It does not bound formal
memory sublinearly or prove extinction.

The [terminal-row package](odd-valuation-three-terminal-row-obstruction.md)
extracts the base-3507 triple survivor and its second-row terminal memory
-13, with every switch zero. It checks the complete frozen fourth-row
terminal layer of128 stacks and gives strict output-capacity gaps124
and563. A new explicit four-row path at m=256u+217, u>=22, survives
through relative boundary11. All56 affine row-columns and fourteen
reference columns are legal on the entire domain. This family intersects
N=7021^k, k=1 modulo256, k>=257, but root reachability of the chosen
incoming stack and complete-word survival remain unproved.

The [integration audit](odd-valuation-three-selective-integration-audit.md)
records exact source bindings and the preserved baseline of2269 direct
bindings over2255 paths. Historical producers and test suites were not
rerun. The general next target is full-root coupled-row control, alongside
independent review and expansion of the selective infinite-family theorem.
No new ordinary Lychrel construction follows from this continuation.

## Uniform valuation-three four-row cutoff and non-antipodal memory

The [new standalone continuation](odd-valuation-three-uniform-research-continuation.md)
proves a broad sufficiently-large-base result. For every stationary-positive,
single-critical odd base with v2(b+5)=3 and m=(b-1)/2>=786433,
Pre^4(P1)=empty at relative boundary19. The domain is the complete
union m=256u+r, r=1,9,...,249, u>=3072, without an upper parameter cap.
The [independent reconstruction](odd-valuation-three-four-row-cutoff-review.md)
compares all736 affine layers and238592 state/domain records, checks704
stationary reference columns, and rejects seven certificate/scope mutations.

At boundary18, the four-row product forces the first normalized rows
(0,0,1,2m-196606) and (0,1,1,(3m-393179)/2). The first row can offer
only196607 or m+196607; the second pending digit is at least
(3m-393181)/2. The positive gap (m-786395)/2>=19 kills every stack.
The outer rows are essential to forcing this earlier frontier. A provisional
u>=2000 domain had isolated boundary survivors and was rejected.

The resulting unrestricted five-edge chain theorem gives conditional
first entry within four maps from widths at least2L and excludes recovery.
The width2L-1 boundary, if entering at all, can enter only at horizon4
through P1. Its source at that final predecessor has a middle digit,
so the empty-center parity exclusion no longer applies. No exact minimum
width or general all-width growth coefficient is claimed. Every member
of N=7021*2401^k with k>=1 satisfies the new theorem; its first such
base is8428707, with stationary pair length1671096.

The [formal-memory package](odd-valuation-three-formal-memory.md)
extends character completion to valuation three without antipodal
symmetry. Every critical modulus has prime factors at least seven,
which suffice for conductor absorption. All time frequencies, including
the zero frequency, remain in the general bound. On a usable first-site
segment n<L it proves

    |s_j^0|<=8sqrt(N)(1+ln N)(2+ln N)+3.

Combining the frozen exceptional correction with K=2000 proves the
all-history budget |s_j|<(N-105)/36 for N>=2^36. The exact sufficient
cutoff has rational margin121361770248241/600300. This is a memory
theorem, not a proof of inevitable fatal-window encounter.

The same package derives the odd-root quotient formula and proves exact
zero drift for the full formal-memory cycle of N=7021*2401^k. The latter
uses a348-residue exact base lemma and full principal-unit lifting;
there is no antipodal symmetry. The
[independent completion review](odd-valuation-three-formal-memory-completion-review.md)
reconstructs the base coset by CRT, checks the rational cutoff and a
smaller-threshold negative control, and audits the analytic scope change.

The prior selected-family theorem and its paper now have a separate
[end-to-end review](odd-valuation-three-mantissa-composition-review.md),
including the irrational rotation, usable range, finite-center boundary,
and width induction. No source corrections were required. Its selected
members retain the stronger entry bound3 and minimum-width2L theorem.

The [integration audit](odd-valuation-three-uniform-integration-audit.md)
binds the new evidence while preserving all2281 previous direct bindings
over2273 paths. Historical suites and producers were not rerun. Next
priorities are the remaining actual fourth-center pullback, smaller-base
exceptions, and sufficient first-site window encounters on a usable
two-critical arc. No new ordinary Lychrel construction follows from this
continuation; the research goal remains active.


## Sharp valuation-three fifth-predecessor bound and finite center returns

The [new paper continuation](odd-valuation-three-five-row-research-continuation.md)
completes the one-critical valuation-three necessary-prefix depth question.
An adaptive exact product covers all25<=m<=786425 with m=1 modulo8.
Together with the frozen unbounded domain m>=786433 and the three
small disqualification controls, this covers the entire class. All32
residue cases and1402 complete layers contain12723312 state/domain
records. The independent checker reconstructs complete layers using
sum/difference columns, comparing canonical layer hashes, full stopping
stack sets, interval domains, and arithmetic qualification.

The [finite-remainder theorem](odd-valuation-three-finite-remainder.md)
retains both oriented roots. Exactly four parameters reach such a stop:
m25,217,7633,112345. The first has two critical sites; the next two
meet traps. The last is base224691, with N449389, L74154, and a unique
critical A at74133. Thus the initial conjecture that every small-base
four-row product disappears was rejected. Stopping only at the A root
and extrapolating the large-base itinerary were also rejected routes.

The [exceptional-depth witness](odd-valuation-three-exceptional-depth.md)
closes the exterior reachability gap. Its first three rows follow S;
the outer row needs only two boundary-state overrides before a saved
24-column tail. All74154 columns start at legal exterior roots.
The separate-equation checker verifies296616 coupled witness row-columns,
36 complete local layers, and29248 raw stacks, and rejects five mutations.
It proves Pre^4(P1) is nonempty at this base, while the complete five-row
reset product dies at relative boundary7. This is the unique fourth-row
exception and proves Pre^5(P1)=empty throughout the one-critical
valuation-three class. Six-edge chains into S have penultimate S;
actual first entry from width at least2L is at most five, and recovery
after loss is impossible. Necessary-prefix sharpness is distinguished
from actual five-map entry, which was not yet proved at that checkpoint.
The finite-center continuation below now supplies such an entry.

The [fourth-entry center filter](odd-valuation-three-fourth-entry-center-filter.md)
gives exact reflection, empty-center, and inner one-digit gates for the
complete width2L-1 four-step language. Its residual is q_T=2T(b+1)+1,
T odd in1..2m-1, and each q_T literally equals Q_b(T,2). Local
realizability of every T does not prove full-root reachability. A
separate review uses m=2h+1 and T modulo four, checking16 unbounded
domains,224 digit inequalities,29200 finite center choices,416
reflection cases, and three frozen witness last columns.

The [center-return reduction](odd-valuation-three-center-return-reduction.md)
turns unbounded S-depth into a cycle question on these m kernels,
assuming the four-row no-recovery and horizon-four hypotheses. Edges
are exact2L-map returns q_T->S[q_U]. Acyclicity with longest path H
gives depth<=H+1+floor(n/(2L-4)), with the sharper implication
n>=2L+(2L-4)(depth-H-2) when depth>=H+2. The graph need not decide
infinite trajectories that avoid S. It is not applied to base224691.
In base147, all73 vertices were checked:25 become undefined before
horizon84,48 survive, and zero have final S. A complete raw four-row
control has8800 stack occurrences and dies at absolute boundary17;
literal and integer Q arithmetic agree over418106 addition columns.
Base3507 has an empty graph by its frozen minimum entry width1391.
A128-map scout leaves1689 of1753 kernels still defined, preserving
the failed quick-termination shortcut explicitly.

The [two-critical encounter theorem](odd-valuation-three-two-critical-encounter.md)
proves Pre^2(P_(1,ell2))=empty for ell2=0,1,2,3 under
N>=2^36 and L>772sqrt(N)(1+ln N). The exact memory window is
I=[ceil((25N+111)/144),floor((103N+57)/576)]. Unit inclusion-exclusion
gives density>1/193. The principal interval character is retained;
antipodal folding gives an exact usable count after all four late
phases are shown to miss I union(-I). The sufficient simpler cutoff
N>=2^38,L>=N/16 covers N=6661^k,k=7 modulo8. The independent review
checks all32 terminal residue cases,36 small folding controls, exact
rational margins, and the all-exponent prime-power arithmetic. No
second-site reset or unrestricted two-critical growth theorem follows.

The [integration audit](odd-valuation-three-five-row-integration-audit.md)
records review roles and the new checkpoint. All2300 frozen direct
bindings across2292 distinct paths are preserved; only README.md and
this log change among inherited files. Historical tests remain1254 plus
[28,21,14,7], without rerunning them. Important rejected arguments and
scope limits are included in the paper and topic notes. No new ordinary
Lychrel construction follows from this continuation; the goal remains active.

## Exceptional finite-center completion and actual sharp five-map entry

The [new standalone continuation](odd-valuation-three-center-completion-research-continuation.md)
completes the finite-center boundary for base 224691. At the frozen
five-row checkpoint the only possible first-entry horizons from retained
width 148307 were four and five. Both are now excluded, using complete
containing products and actual center carries.

The [fourth-entry obstruction](odd-valuation-three-exceptional-fourth-entry.md)
reconstructs 25 three-row layers with 2688 stack records and 928 final
edges. Among 320 terminal stacks, 96 close the middle empty center.
All force center 168506 and inner first carries (1,0). The first central
sum is 337013=224691+112322, so its actual outgoing carry is one,
contrary to the required zero. A separate-equation checker and a
[separate researcher review](odd-valuation-three-exceptional-fourth-entry-review.md)
reconstruct the complete new product. This uses the fixed horizon-four
center equations without assuming the false global D4 theorem.

The [fifth-entry obstruction](odd-valuation-three-exceptional-horizon-five-centers.md)
uses all 448 frozen four-row terminal stacks. The actual center filters
retain 64, then 16, then zero. The last 16 require a two-digit center
[224252,168506] with first carries (1,0); its pair sum 392758 necessarily
propagates carry one. The [separate review](odd-valuation-three-exceptional-horizon-five-centers-review.md)
reconstructs all 1152 final edges, compares all terminal diagnostics,
checks 48768 center arithmetic cases, and rejects seven mutations.
The contradiction holds before outer reflection and final P1-to-S
closure, so no full-root reachability assumption is needed for exclusion.

Conversely, an [actual width-148308 source](odd-valuation-three-actual-fifth-entry.md)
first enters S at exactly time five. The old frozen witness's terminal
high second carries in rows one and three are changed from zero to one,
with matching pending-digit increments; all source radial inputs remain
unchanged. The exact source is S with 25 listed radial changes, split
by floor-half on the low side. Its leading digit 112344 is nonzero.
All five maps are defined, and the complete S flags are
false,false,false,false,false,true. The source and all later words are
specified by reproducible recurrences and complete hashes.

The author's distinct checker and a [separate researcher review](odd-valuation-three-actual-fifth-entry-review.md)
verify 1483100 digit-addition columns. The separate review additionally
compares all 296620 raw boundary states of the four modified witness
paths and confirms mismatch counts 25,23,23,21,2,0. This upgrades the
frozen necessary-prefix sharpness to actual finite-trajectory sharpness.
It does not infer infinite persistence from the five successful maps.

The [combined theorem](odd-valuation-three-exceptional-growth-completion.md)
uses both short-horizon exclusions to prove the exact minimum initial
entry width B=148308. A legal S source attains it at time zero, and
the constructed example attains positive-time entry at that width.
The sharp actual conditional bound is D=5. No recovery and exact
padding give c=2L-D=148303 and the all-width implication

    outside S-depth>=d>=1 => n>=148308+148303(d-1).

Its induction includes initial S blocks and the fact that inner domain
failure destroys the outer S block. Compatible positive S-block growth
cycles are excluded at every width in this base. The inequality is
not asserted attained at every depth, and arbitrary Q termination is
not proved. The exact composition audit binds the underlying reports
and rejects seven scope or premise mutations.

The [general D5 center calculation](odd-valuation-three-five-step-center-graph.md)
adds the local width-four residual family

    K4(W)=2W(b+1)^2+(2-delta)b^2+3+delta,
    W odd in 1..2m-3, delta=[W>m], odd m>=3.

Together with the m width-three kernels there are 2m-1 retained-width
vertices. The first-entry edge from width d to width e takes 2L+e-d
maps, and cycle times telescope to 2L times edge count. Exact local
arithmetic covers 40 unbounded affine cases and 1040 inequalities;
224632 literal finite controls agree. The new base-147 width-four
control has 72 vertices and no edges. In base 224691 the separate
short-boundary exclusions already make all 224689 graph vertices
entry-free, so a large graph search is unnecessary.

The [integration audit](odd-valuation-three-center-completion-integration-audit.md)
records component and composition review roles and the new checkpoint.
All 2346 frozen direct non-overview bindings over 2331 distinct paths
are preserved; only README.md and this log change among inherited files.
Historical tests remain 1254 plus [28,21,14,7] and are not rerun.
No new ordinary Lychrel construction follows from this continuation;
the research goal remains active.

## Arithmetic center-return pruning and complete small-base graphs

The [arithmetic continuation](odd-center-arithmetic-research-continuation.md)
derives a uniform necessary permutation for the D4 center graph:
`U=aT+(a-1)/3 mod m`, with `a=4^(2L) mod m`. A critical stationary
root forces `gcd(3,m)=1`; exact padding forces the stationary radial
sum to vanish modulo m. The graph is consequently a partial permutation.
One absent outgoing edge per arithmetic orbit excludes cycles. The D5
extension has two vertices over most residue classes and requires whole-
fiber cuts; deleting only one actual vertex per quotient orbit is invalid.

The [complete census](valthree-mixed-center-census.md) covers all seven
qualifying stationary-positive single-critical bases at most 3507:
147, 515, 2211, 2291, 2691, 2963, 3507. Every one of the 14311 mixed-width
vertices is evaluated through the appropriate entry horizons or its first
undefined map; no graph edge occurs. The 15600866886 addition columns
have complete per-vertex records, with 69 separate integer reconstructions.
The D4 classification gives `n>=2L+(2L-4)(d-2)` for outside depth d>=2
in these bases. The finite census is not a universal acyclicity proof.

The smaller arithmetic certificate independently reconstructs 115 selected
nonedges in bases 147, 2291, and 3507, checking 1776044 addition columns.
There are 105 early failures and ten surviving nonentry witnesses.
In base2291, 65 trajectories cut all1145 candidate vertices' arithmetic
orbits; in base3507, 25 cut all1753. This proves acyclicity; only the
full census proves every edge absent. Selection used the complete census,
and this reduction is explicitly a certificate-checking reduction.

The [six-map classification](odd-valuation-three-six-map-kernel-filter.md)
also records a limitation: for every m=1 modulo8 with m>=153, only
T=2m-1 fails within the first six maps. All other early failures are
nineteen sixth-map pairs with m<=145. Exact affine carry enumeration
covers the unbounded two-parameter domain, supplemented by 66176 complete
small-kernel controls and 1158 selected large-kernel controls.

The new arithmetic implementation passes six targeted tests. Separate
review checks 2672 parameter pairs, 669328 labels, 81244 arithmetic
orbits, and 8832 exhaustive edge-deletion subsets. Integration preserves
2384 predecessor direct non-overview bindings and records the new reports;
historical suites are not rerun. A promising next problem is controlling
the short exterior mismatch observed at the candidate entry horizons.
Its observed five-pair bound is not generalized beyond the finite census.
No ordinary Lychrel construction or arbitrary Q termination follows;
the broader research goal remains active.

## Carry provenance and guarded exterior evolution

The [exterior continuation](odd-exterior-provenance-research-continuation.md)
replaces freely guessed boundary carries by actual nearest-nonneutral
carry scans. In a reversal addition, a pair sum below b-1 resets the
carry to zero, a sum above b-1 resets it to one, and b-1 propagates it.
The exact head formula includes an exceptional subtraction at A=m with
both high incoming carries zero. A concrete K3 family shows that the
free-carry model can falsely permit a stationary head at the first map.

The [guarded theorem](guarded-radial-dynamics.md) is valid for every
integer b>=2. Given k+1 disjoint source pairs, no neutral source or
first-sum pairs, and outer sum at most b-2, it determines k output pairs
for every center completion. Each certified temporal step consumes one
lookahead pair. The implementation never treats failed guards as proved
overflow. Six new tests and a separate review pass; the latter checks
151896 full words and 48148 temporal cones by whole-integer arithmetic.

The [startup classification](odd-kernel-head-provenance.md) proves that
no K3 has the stationary head after one map. At time two, precisely
T=(m-5)/4 does so for m=1 modulo8, m>=17, while m9 has none.
Its second pair still disagrees. In K4, only W=2m-3 has the stationary
head at time zero or one, again without the correct second pair.
These statements do not extend the exclusion to the graph horizon.

The [prefix exploration](valthree-prefix-dynamics-exploration.md) falsifies
a time-uniform four-pair bound: in base515, K4(225)=120345653 has five
matching pairs at times154 through159, then none at horizons239 and240.
K4(147)=78809717 independently reaches five at162. Both complete240-map
traces are reconstructed separately by the root through the older Q
engine. The114 targeted extensions and1280 uniform selected vertices
do not find a horizon counterexample, but they are not complete graphs.

The [modulus and window obstructions](odd-center-return-higher-modulus-obstructions.md)
give the exact scalar quotient modulo b^2-1 and the shell identity
`sum(S_j*b^j)+b^L=1 mod(b^2-1)`. It supplies exactly the old D4 target
permutation. For every higher modulus b^k plus or minus1, k>=3, explicit
same-residue/same-width defined inputs have different next residues.
For every finite outer window there are also defined inputs with the
same window, width, and full mod(b^2-1) residue but different next heads.
These are generic obstructions, not a proof against all restricted-orbit
invariants or the original horizon conjecture.

Root review checks the mathematical composition,8480 small startup
states,48 higher-modulus pairs,32 equal-window/equal-residue pairs, seven
frozen actual stationary-shell congruences, and both temporal examples.
The integration checkpoint preserves2398 prior direct non-overview
bindings and records the new reports without rerunning inherited suites.
No universal return exclusion, Q termination, or ordinary Lychrel
construction follows. Actual neutral-run carry history at the specific
entry horizons remains the next target; the broader goal stays active.

## Exact center carry interfaces and stationary boundary retention

The [center-interface continuation](odd-center-interface-research-continuation.md)
defines the coupled six-bit response of an arbitrary finite center to
both incoming first carries and both incoming second carries. Its exact
radial wrapping law holds in every integer base>=2, including empty
centers and arbitrarily long neutral runs. The new API combines p
source pairs and the actual remaining-center table to compute p output
pairs without guards. It does not return an inferred next center table.

The [odd-base classification](inner-carry-summary-monoid.md) proves
eleven attainable tables over positive even widths and eleven or
thirteen over odd widths, according to b modulo4. The unions including
the empty word contain twelve or sixteen. Nine symbolic actions generate
exactly twenty spatial transformations, each representable by at most
three actual radial pairs. The narrower definedness/final-carry
observation has a distinct minimal three-state, six-transformation
quotient. Neither construction is an autonomous temporal Q model.

The [stationary boundary theorem](center-carry-summary.md) refines the
older one-pair buffer bound. At a cut with stationary carry state
(a,c,d,e,h), all prescribed pairs persist precisely when epsilon_a=c
and, only at a neutral second-sum phase, eta_a,d=e. The proof retains
actual carry dependence before and after forcing the first-carry
equality. All phases and attainable tables in95 bases pass101380
comparisons, including356 critical cases;500 actual whole words are
also checked through the older integer Q engine. A separate written
review audits the universal argument and its inherited lemma.

The [review](center-carry-summary-review.md) gives an unbounded
counterexample for every outside radius p in every b=16t+3,t>=1.
Equal width, equal outside digits, and equal current center tables can
produce different next center tables while preserving the common output
exterior. Thus enlarging a fixed window cannot by itself make the
spatial interface into a deterministic temporal state.

The [base-515 trace study](valthree-carry-summary-collisions.md) finds
an actual collision immediately before the fifth-pair births at times
153 and161 in the K4(225) and K4(147) traces. Both local source states
agree completely, including the current and inner-tail tables, but
expose new defect sums621 and441. All482 maps and30246 radial-cut
tables are independently reconstructed. A canonical equal-width
constructed pair strengthens the generic nonclosure result, without
claiming short-kernel reachability for that pair.

Six new unit tests pass. The independent spatial review checks21400
complete words at63640 cuts,500 additional cases, and527 pairs of
counterexample parameters. The classifier has separate unbounded
derivations, finite algebra audits, and integer controls. Integration
preserves2421 prior direct non-overview bindings, without rerunning
historical suites. The return-horizon exclusion, arbitrary Q termination,
and ordinary Lychrel existence remain unresolved; the goal stays active.

## Summary successor languages, defect repair, and sparse early events

The [temporal-constraints continuation](odd-kernel-temporal-constraints-continuation.md)
adds an exact set-valued successor relation to the spatial interface.
In every b=16t+3,t>=1, Q outputs have exactly six summaries across odd
widths and seven across even widths. The arbitrary-source relation has
20 even-source edges and 24 odd-source edges, all with uniform affine
witnesses. Exact carry inequalities establish attainment for every t,
while image parity and congruences prove the upper bounds. The induced
13-vertex, 39-edge image graph remains a necessary graph rather than
a realized trajectory language. Infinite abstract paths remain.

The [successor proof](odd-summary-successor-language.md) includes exact
collapses and terminal successors; a separate
[review](odd-summary-successor-language-review.md) audits its universal
argument and independently checks 2,128 radial profiles plus 220 witnesses.
The author's 91,375 profile controls and 44 universal certificates are
recorded separately from that review.

The [repair gate](stationary-defect-repair-gate.md) identifies precisely
when the first defective pair x can be repaired without losing the
matching prefix. At phase p with stationary high first carry d, it
requires x=S_p+(2d-1)(b-1)/2 and the specified actual tail first carry.
The preceding stationary second-sum phase must be noncritical. Both
neutral cases are handled in the proof. A frozen base-515 long-center
construction supplies an actual 12-to-120 jump, showing why a one-pair
growth assumption cannot turn this phase gate into full exclusion.
That construction is not claimed reachable from a short kernel.

The [early-label theorem](odd-kernel-early-labels-review.md) applies to
every odd m>=3 in b=2m+1, independently of root existence. By time H,
all failures lie in at most 3*2^(H-3) candidate labels for H>=3; all
head-b-3 acquisitions lie in at most 3*2^(H-2) labels for H>=2, with
counts capped by m. Their union has size min(m,3*2^(H-2)+1). Literal
evaluation of these necessary candidates settles the stated early events
for every legal K3 label in that one base, not just for a sample.

The new iterator passes five tests. Independent review checks 3,168
candidate sets and 16,641 complete small kernels. Fourteen complete
twelve-map screens evaluate 22,550 distinct candidates. For
m=8*10^30+1,+9,+17, only 3073 labels per base are needed; the respective
exact early failure counts are 26, 5, 12 and head-acquisition counts 90, 5, 4.
An initial list-versus-tuple head comparison was corrected before
integration, and a positive head sentinel plus an independent integer
oracle prevent a vacuous head check.

The fixed arithmetic label 3T+1=0 has every first H map defined when
m>7*2^(H-2)-3, and no head acquisition through H when m>7*2^(H-1).
Thus a fixed early-failure horizon cannot uniformly eliminate that
label. This is a rigorous limitation of a proposed proof route, not
an infinite orbit or a return edge.

The new checkpoint preserves 2,437 prior direct non-overview bindings.
Historical suites are not rerun. Universal short-kernel return exclusion,
arbitrary Q termination, and ordinary Lychrel existence remain open;
the broad research goal continues.

## Actual image provenance, block repair, and short-kernel jumps

The [new continuation](odd-kernel-jump-provenance-continuation.md) closes two
unjustified shortcuts. Actual short kernels can gain more than one pair
per map: base 147 K4(105) jumps from one to three at time 287, and base
515 K3(105) does the same at time 264. Both source words have first three
pairs [b-3,b+4+m,b-11] and tail summary 100100. Thus the modular-matching
prefix can exceed the exact prefix by two even on a genuine kernel orbit.
Both examples occur after the prescribed entry horizons; neither crosses
its critical cut. The horizon-qualified question remains open.

The bounded birth study checks all 727 local kernels across five small
bases through stated caps or failure, with 92,460 observed states and
1,330 births. Ten complete trajectories have independent whole-integer
reconstructions. This is a bounded experiment, not an all-base theorem.

The [block gate](stationary-block-repair-gate.md) gives an exact finite-tail
compatibility test for every stationary output prefix with genuine source
pairs. A two-choice alphabet and critical neighbor rules reduce the
remaining center dependence to one first carry and, at a final unchanged
critical column, one second carry. It generalizes the first-defect gate
to simultaneous repairs without assuming unit growth.

The [image-provenance theorem](odd-summary-image-provenance.md) eliminates
eight edges from the previous 39-edge containing relation. An actual
image with summary 000011 can only map to 000000 or 111100, and a second
Q image cannot have the power-collapse summary 001011. Uniform two-step
witnesses attain all 31 remaining edges for b=16t+3, t>=1. Edge attainment
still does not establish arbitrary path attainment.

The [eventual early-event theorem](eventual-early-kernel-events.md) writes
the sparse candidate labels as affine functions on power-of-two residue
classes of m. Exact digit inequalities prove eventual carry patterns;
nonconstant event equalities have their isolated roots excluded. For H=8,
12,352 symbolic trajectories and 2,696,128 inequalities give an unbounded
classification for every m=1 modulo eight with m>=41473. Counts depend
only on m modulo 64. Besides the known map-two endpoint failure, two to
four labels first fail at map seven, and no label acquires both first
reference pairs through eight. There are 37,056 separate integer controls.
The threshold is sufficient, and the bounded exceptional region is not
classified by this report.
A separate reviewer reconstructs all 12,352 symbolic traces and thresholds
without importing the producer, and checks every one of 332,008 labels
in eight boundary bases. A distinct mathematical audit verifies the
general eventual-periodicity proof and the displayed map-seven families.

Historical artifacts remain frozen except the two overview documents.
The broad research goal remains active; the full return-horizon exclusion
and a new ordinary Lychrel construction are not claimed.

## Summary dwell, a terminal head, and critical-prefix entry languages

The [head-drift continuation](odd-kernel-dwell-provenance-continuation.md)
adds necessary conditions on whole trajectories. For b=2m+1 and width
at least two, r consecutive 000000 summaries require
2^(r-1)(A_0+1)<=m, where A_0 is the initial outside pair. A consecutive
011011 run starting below b-3 obeys an analogous distance bound.
Actual-image adjacency also proves that head b-2 terminates within at
most three further defined Q maps, for every odd b>=11. Base 11 attains
three. Literal width-two and width-three cases are included.

In b=16t+3, any hypothetical infinite orbit of a finite seed therefore
either visits 000000 infinitely often, or eventually has head b-3 and
summary 011011 forever. Surviving actual-image 000011-to-000000 edges
reset the head to zero. These are universal necessary conditions, not
arbitrary-Q termination or an ordinary Lychrel construction. The proof
has separate mathematical and implementation reviews; complete controls
check 102,984 radial profiles and 2,568 actual-image head traps.

The [two-predecessor witnesses](odd-summary-two-predecessor-witnesses.md)
resolve two missing edges as a width limitation. Three unbounded affine
certificates and ten finite cases realize both edges in every b=16t+3.
All thirty edges of the containing relation occur after two predecessors
at b=19. Thus no additional edge can be deleted uniformly across this
base family at that ancestry depth. This is exact union-over-bases
attainment, not a claim of completeness in each individual base or
arbitrary path realization.

The [critical-prefix study](critical-prefix-entry-languages.md) proves
that four constant-summary tails close every individual raw prefix edge
in odd b>=5. The complete base-five three-pair graph has 729 vertices,
850 edges, and a 50-vertex non-target cycle core leading to the target.
A five-cycle and seven-edge exit yield unbounded necessary entry delays,
with twelve full finite-word edge witnesses. Their tails cannot be
freely concatenated through time. Independent integer arithmetic checks
all 2,916 constant-tail cases in the complete tiny graph.

The first twelve avoiding inverse layers at bases 147 and 515 are
pairwise disjoint. Their unions contain respectively 69,918,335 and
469,089,279 necessary prefixes, with empty cycle cores after twelve
pruning passes. The full unbounded inverse languages and actual
short-kernel entry at the prescribed horizons remain unresolved.

The [exact intermediate projection](critical-prefix-two-predecessor-projection.md)
then gives a uniform finite list at the first critical prefix. In every
stationary-positive odd b>5 with a critical site, any necessary chain
W -> C -> T has exactly 3(ell+1) possible intermediate prefixes C,
where ell counts the preceding consecutive B/C reference classes.
The list is proved necessary by the exact height lift and sufficient
by an explicit constant-second-carry construction. Independent raw
two-row controls cover 22 bases and all 147 predicted words. This
reduces the penultimate branches, without bounding how far back they
can be reached or asserting compatible consecutive finite-word maps.

The new checkpoint preserves 2,477 prior direct non-overview bindings;
historical suites and large inverse-language products are not rerun
during integration. The broad research goal remains active.

## Compatible two-map centers and compact unbounded critical jumps

The [compatible-center continuation](odd-kernel-compatible-center-continuation.md)
closes the temporal gap in the preceding 3(ell+1) intermediate-prefix
projection. Every listed word is attained by one actual X -> Q(X) ->
Q^2(X) history with initial width 2p+1, p=first critical index+2.
The exact evolving center is O+k*b^w, including the pending high digit.
Eight affine cases give a uniform one-digit input center. For the
2ell+1 mode-N endpoints, width 2p is impossible, so 2p+1 is sharp
within the class of initial widths at least 2p. No claim covers minimum
width below that guard or arbitrary longer compatible paths.

Independent controls at bases 51, 65, 75, 147 and 515 check all 42
selected intermediate words, 84 literal maps and 3,828 addition
columns. There are 37 fresh target entries and five retentions; every
fresh entry crosses the first critical cut. The all-base result follows
from the symbolic center identities, not the finite controls.

For nu=24r+9 and b=5*2^nu-5, the compact explicit family has initial
width 2nu+5 and exact prefix lengths 0 -> 0 -> nu+2. This proves
unbounded actual-image jumps across bases with logarithmic width and
no full-cycle enumeration. The inherited full-period interval theorem
already supplied unbounded interval lengths; the new feature is the
compact realization and exact jump. The digit producer checks five
parameters through nu=249; a separate integer reviewer checks four
through nu=105. Their twelve overlapping complete words agree.

The persistent-head branch also narrows: for every odd b>=19, a
hypothetical infinite Q orbit with eventual head b-3 must eventually
have second sum in [b+4,(3b-3)/2] union [(3b+7)/2,2b-6]. Image
adjacency excludes b+3 by a finite head-exit bound of seven maps
(six for b>=25). This is loss of the prescribed head, not termination.
Complete controls cover 59,839 source radial profiles and 29,913
persistent-head images. A genuine base-19 history traverses the
second-sum cycle 25,27,32,24 twice before later leaving the head.
It neither forces eventual stationarity nor supplies infinite survival.

The new checkpoint preserves 2,494 prior direct non-overview bindings.
All new uniform arguments have separate mathematical reviews, and
saved concrete histories have independent arithmetic checks. No
inherited broad suite or large inverse-language product is rerun.
Short-kernel return exclusion and ordinary Lychrel existence remain
open, and the broad research goal remains active.

## Ancestry ceilings and base-nineteen head stability

The [new continuation](odd-kernel-ancestry-and-head-stability-continuation.md)
proves that the three earliest-defect compact intermediate prefixes have
exact maximum ancestry depth one. For nu=24r+9 and b=5*2^nu-5,
each has an actual predecessor, while no matching word can be the
output of two defined Q maps. Their common nu-pair prefix has an empty
unrestricted two-row inverse product. A four-phase invariant and three
initial layers are certified over infinite affine domains, with all
4,064 raw carry choices checked and no ambiguous branches. Independent
affine-basis reconstruction agrees on all 160 product transitions and
391 sign certificates. The genuine-pair width guard follows automatically
from the full prefix length; short-center pair creation gives no escape.

The accompanying image inequality applies in every integer base b>=5:
if an image has 2<=A0<=b-2 and 1<=Delta=A1-A0<=b-4, then
Delta<=A2<=b+Delta+1. This already excludes the canonical compact
constructor's source, whatever its center or digit splitting. The full
two-row argument also excludes the alternative local pattern that
survives this three-pair filter. Other entry intermediates remain open.

For base 19, the complete radius-five persistent-head survivor graph
has 2,060 states and 4,168 edges, every one targeting prefix (16,23,9).
An independent raw-column implementation reproduces every edge and
pruning layer at radii two through five. Thus an infinite orbit with
eventual head 16 must eventually carry that full stationary block.
The all-width inverse theorem propagates the block backwards and
allows exact stripping from time two. Repeated stripping leaves a
center with infinitely many summary000000 visits, after removing at
most floor(initial_width/6) blocks.

An additional head-16 graph avoiding (16,23,9) has successive strict
pruning budgets 5,7,8,7, ending with an empty radius-five survivor set.
It proves an actual-image head-exit bound of 33 maps, or 27 at width
at least ten. Combined with the summary dwell bounds, consecutive
000000 visits on an infinite orbit after its first late such visit
are at most 38 maps apart, eventually at most 32. These are safe
nonoptimal bounds, and head exit does not imply Q termination.

The particular second-pair four-cycle 24,25,27,32 has a sharp maximum
of three consecutive complete traversals. The complete 202,612-vertex
graph has 210,826 edges and phase path bounds 13,12,11,10 maps; an
independent raw implementation checks every output set. All 112,560
radial profiles at widths four through nine close the center boundary.
A nine-digit word follows twelve actual maps around the cycle, and
four witnesses have 54 independent integer/column map comparisons.
The exact optimum in maps from phase 24 remains open.

The checkpoint preserves 2,507 inherited direct non-overview bindings.
New proofs, finite certificates and independent reviews are kept
separate from their finite orbit controls. No inherited broad suite is
rerun. Ordinary Lychrel existence, arbitrary auxiliary termination and
the prescribed short-kernel return horizons remain unresolved; the
research goal remains active.

## Ordinary trajectories and carry graphs on 19 December 2026

The older unresolved existence statements refer to the constructions
and evidence then available. The following direct return proofs now
give ordinary examples in several odd bases. The auxiliary termination
problems in the earlier log remain separate.

### One growing run

The [base-13 search](base13-one-run.md) and [base-197 search](base197-one-run.md)
use complete radial cut graphs for their specified schedules. The
important distinction is between an exterior closed walk and a return
that actually closes at a stable middle. For base 13 the schedule
`0010000101` and middle digit 8 pass both tests. Replay of the saved
13 and 197 graph data with the native column engine matched 32 cases.
The [shorter odd entrances](../results/odd_short_entries.json) were
also checked by forward addition. The [one-run catalogue](ordinary-one-run-families.md)
pools 200 bases. Each listed seed passed two-point interpolation and
a fixed mismatch test in every phase, independently of the search.

The [short-period search](short-period-minima.md) and the
[period-seven argument](period-seven.md) give least bases 3921, 2076,
1634662, 4 and 5348360272 at periods three through seven. In the
single-overflow case the [lifted search](lifted-one-overflow.md)
recovered 148 period-three bases through one billion. The two
congruences in [one-run transport](one-run-transport.md) also explain
why assuming equal outgoing carries discards examples. The base-44426
control has a nonzero correction from two events at depth 6208.
The [active-prime density argument](active-prime-density.md) removes
gap assumptions when $`p>2g`$ and $\gcd(g,2^{p-g}-1)=1$. The independent
check includes 24,840 finite edges and 152 further controls. A common
factor outside that hypothesis and equality $p=2g$ need other ideas.

The [frontier search](one-run-frontiers.md) uses one more layer of
lookahead and rotation only when the schedule is preserved. The 131
complete cases have 64,830,438 schedules. The audit solves temporal
segments backwards and applies the pruning rule by inverse images.
After making the final zero return explicit in the audit executable,
a 61-minute rerun with three workers reproduced all 8,721,406,784
audit visits. The only change to the report was the source hash.
The decimal period-34 example cost more than nine billion entries
in the forward implementation. At period 48 the decimal growth-12
case and the base-six growth-20 case exceeded resource limits in
the original search. Resource limits and large depths give no
exclusion. The frontier table concerns one growing run.

### Two growing blocks, finite entrances and arbitrary windings

The [paired census](paired-periods.md) allows nonconstant words of
equal block length. It uses a radial walk at the outside, followed by
a parity-dependent alignment at the center. C++ and Python agreed on
341 parameter rows. An additional C++ program omitted the symmetry
quotient. The combined case counts are 14,218 schedules, 28,547,881
exterior states and 5,451,284 center states. The 26 positive witnesses
gave 292 exact polynomial equalities. In base three and base six the
minimum periods in this model are 20 and 12. The decimal rows end at
23. Unequal rates and additional growing regions are outside the model.

A finite [reverse-tree calculation](ordinary-ancestry.md) starting at
$W(5)$ found 12,333,350,320,579,436,910,640,357 nonpalindromic ancestors
including the target. The least has 63 trits and distance 55.
Two C++ solvers and checks on 3,305 small targets support the inverse
counts. The [direct ternary argument](ternary-lychrel.md) needs only
the forward entrance, twenty quadratic identities and twenty unequal
pairs. A shorter entrance to some later target remains possible.
The [coded constructions](base6-orbits.md) in both bases supply
infinitely many disjoint trajectories. The comparison with earlier
base-six work and the exact scope of the Lean proof are recorded
in the [evidence review](release-evidence.md).

A single unsuccessful traversal of a schedule does not exclude
multiples. For example a base-six center appears at radius 50 on
the third traversal of a four-step pattern. An early approximation
identified equal labels without recording their different parents.
This admitted apparent terminal cycles at radius 9 in base five
and 11 in base fourteen. Retaining the parent, then looking for a
label-preserving homomorphism of all cyclic child edges, resolved
these artifacts. The [temporal report](../results/temporal_center.json)
has 16 certificates. The Python verifier re-read the raw graphs
and independently generated all child moves. It also checked the
unique six-layer radial cycle for strict alternation in base seven.
The [temporal theorem](temporal-center.md) covers every winding for
the specified patterns. Attempts on other groups including a
base-five period-16 case and a base-seven `110110` pattern reached
limits. No inference follows from those attempts.

### Counts and arithmetic tensor geometry

[Closed-walk insertion](paired-orbits.md) preserves separation by
the phase-zero word and improves several elementary codes. Inverse
sets instead permit merging. The [power-of-two construction](power-of-two-preimages.md)
led to the signed-prefix description on $4^m$ states. Checking
1,398,100 states through $m=10$, 69,904 matrix units through $m=4$
and 201,339 literal words supported the [exact rank calculation](atg-carry-cuts.md).
The proof distinguishes saturation at $3m$ per side from generation
of all matrix units at length $4m$.

The [weighted entropy study](atg-entropy.md) covers both sum labels
and ordered digit pairs. The [second estimate](atg-digit-entropy.md)
controls the effect of the nonuniform digit weights. The numerical
report has 20 rows and 18 exact block checks. On ten literal orbit
graphs the [exact cut calculation](orbit-tensor.md) preceded the
[singular spectrum calculation](orbit-entropy.md). The C++ Jacobi
solver was compared to a Python tridiagonal reduction and Sturm
counts. The spectra are numerical checks. The approximation proofs
separately state their hypotheses, including the two-error result
from the cited ATG preprint. The general two-error gap for small
moduli on nonrectangular support is open.

### Length bounds and failures of local extrapolation

A recurrent graph on sums of reflected pairs gives [certified bounds](growth-means.md)
by nonincreasing ranks, two integer potentials and attaining local
cycles. Whole-block integer addition checked 34,413,968 candidate
edges. The binary width-24 upper bound is 7/10. The lower bounds
for bases five and six are 3/8. Larger exploratory graphs at widths
26, 13, 9, 8 and 6 in bases 2, 3, 5, 6 and 10 respectively did not
improve those rows. The base-nine width-seven trial hit its allocation
limit. Tightness on a local graph does not ensure realization in a
full integer trajectory.

The [infinite-base improvement](two-pair-growth.md) followed from
splitting the second sum into low and high carry cases after an
overflow. Its finite-time bound applies to every positive starting
integer, with no assumption about a return. The [Lean proof](../formal/EndpointGrowth.lean)
connects these sums to actual digit extraction by division. The
asymptotic estimate is obtained by division by elapsed time.

### Native migration and verification boundary

The [build and replay guide](native-search.md) gives the commands,
timings, compiler requirements and group scopes. The parallel scan,
pattern fitting, inverse graphs and tensor computations run in C++.
Independent Python checks include malformed output, worker ordering
and the zero-step palindrome. The combined [finite index](../results/ordinary_catalog.json)
rechecks 231 witnesses in 209 distinct bases, with the power-of-two
theorem counted separately. Its historical examples are explicitly
identified. The selected seed in a base need not be the least one.

Some exploratory Python processes on this machine exited by signal,
including runs unrelated to the graph engines. Failed attempts were
discarded. The later checks use a separate CPython 3.12.13 installation
and fresh processes. The first attempted external Lean replay with
Lean4Lean encountered incompatible headers. The pinned Lean 4.35.0
release supplies Lean's export checker and the independent Nanoda
0.4.19 checker. Both accepted the two dependency closures, and both
rejected the wrong proof controls. Removing an axiom permission
also caused rejection. This checks the named Lean statements, with
no certification of the separate graph searches by Lean.

See [local verification and provenance](submission-status.md) for the
two compact packages, isolated replay, the earlier Software Heritage
receipt and the distinction between archival and review. The focused
checkpoint tests and default replay avoid rerunning every historical
computation. Nothing in these checks decides decimal 196.

### Alternation in arithmetic progressions of bases

The [alternating groups calculation](alternating-groups.md) treats
neutral returns with alternating overflows and alternating carries.
For a group of four steps, solving for the unknown low digit leaves
a congruence modulo four. This made it possible to replace the
earlier tests at individual bases by interval checks on affine
labels. Taking the union of possible children before looking for
cycles can lose precision. Every required cyclic arc must still be
covered, including the exceptional small bases. Extrapolating from
the first two members failed in some cases as the sorted order of
labels changed. In particular 33 cannot just use the template at
161. Separate initial graphs and a split into finer progressions
resolve these failures.

C++ proposed 79 graphs. The independent Python check solved the
equations in the opposite direction and repeated successfully from
the saved data alone. There were 12,223 vertices, 34,870 arcs,
198 subprogressions and 650,160 candidate child arcs. The two
small-base graphs retaining parent labels were rechecked separately.
The result excludes 199 classes modulo 256. Of the odd classes,
only 9 modulo 256 survives, and base nine itself fails the growth
test. This does not establish existence in any surviving class.
The same search on more odd bases did not give a uniform proof.
Some candidate graphs exceeded the exploratory size limit.
In particular the class containing 265 is still unresolved by
this argument.

Separate depth-first trials with overflow `001001` and neutral
carry `110110` in base seven found no terminal center at four,
five, six or seven repetitions. The sixfold trial examined over
a billion stack entries with possible revisits under bounded
caching. These trials were exploratory only. They are outside
the certified period census and the all-winding result for
alternating overflows.

### Wider growth bands and ordinary arithmetic

The early growth argument used only bases near $8N^3$. Separating
the two exponents in the reset argument gave the [dyadic estimate](dyadic-growth.md).
Write $D=i+j+2$. If $`2^j+2^m\le 2^D-b<2^{j+1}`$ and
$1\le m\le2i$, the rate is at least $2/(2D-m)$. For the explicit
choice in that note this improves the one-pair estimate for
$2^{D-2}-2D+4$ bases of bit length $D\ge5$. The finite inequalities
are checked in Lean. Counting the parameter ranges and taking densities
are separate elementary deductions.

Added the division-based arithmetic interface with an accumulator,
including equality with the word reversal on inputs ending in zeros.
The list proofs give certified lower bounds on disjoint ordinary
trajectories at specified lengths in bases three and six. The first
joint export included 44 named results with 4,103 declarations.
It became the smaller snapshot underlying the expanded
[joint report](../results/formal_suite.json).

### Formal seed catalogue

The [batch generator](../scripts/catalogue_terms.py) translates each
selected seed into fixed words and two variable runs. Odd growth of
a single run requires two laps. The short ternary seed reaches
the phase-zero template $W(5)$ at step 55. The original word proof
starts the family argument earlier at a phase-four word reached
after 39 steps. The six-step binary prefix belongs to the previously
published example. The new power-of-two proof needs only two steps
to its earlier target.

Naive parsing of very large literals took excessive elaboration time.
Balanced hexadecimal parsing and a raised exponentiation threshold
of 262,144 let the largest rows reduce in the kernel. Their resulting
statements are checked as natural numbers read from the exported
syntax tree, outside the parser. Fixed-width reversal by recursive
halving avoids linear recursion depth. Splitting by estimated
digit work gave twelve batches. Generated terms matched the report
after independent recompilation from the saved Lean files. Every
batch passed both kernel checks and the damaged proof tests.
An earlier scratch invocation of the external checker without
the statement output file produced a diagnostic. The verifier
requires all expected statements in its output and a success message.
The [catalogue report](../results/catalogue_lean.json) covers 209
explicit integers, 72 in odd bases, with 502,329 digits in total.

### Five-digit power-of-two starts

Extending the old phase identities down to empty runs yields the
seven-digit target $A_1$. The seed $b^4+b^3-2$ reaches it in two
steps, including in binary. Splitting a lap at the two half-base
phases fixes the width at every step by monotonicity. Tracing
predecessors column by column eliminates seven- and four-digit
parents and leaves one six-digit class and a doubling chain of
five-digit classes. The [proof](power-entrance.md) gives the exact
minimum, arrival times and cubic count. The formal result constructs
a list of distinct integers and proves its membership equivalence.

C++ independently followed all 228,692,986 possible vectors of
reflected sums for lengths one through six and power-of-two bases
through 256. Each vector stands for all splittings with positive
leading digit. No time cutoff is needed before the seven-digit
threshold. Python recomputed the literal inverse sets up to the
target in bases two, four and eight, with 5, 51 and 463 members.
The first three modules dedicated to this family and the general
template checker increased the joint export to 70 named theorems
with 5,060 declarations. Lean and Nanoda rejected one damaged proof
per module, including the inverse-orbit minimum and exact count.

### Inconclusive repeated-schedule trials

A base-five trial repeated the overflow word `0010010100100101`
three times with three repetitions of `0010101100101011` or its
complement for the neutral carries. Both center parities were
tested. All four depth-first trials reached the limit of 500 million
entries each. The period-48 decimal trial with growth 12 and
twelve repetitions of `OOOH` reached 1.5 billion entries. Its
maximum observed depth was 2,669 and its stack reached 207,048
entries. These limits give no existence or exclusion result.

### Odd factors and a finite power-of-two criterion

Extending the vector scanner to general even bases suggested that
all the arrivals are still determined by repeated halving. The
parameter can now end in an odd value greater than one. Checking
that case required changing the inverse proof. The output center
$b-1$ forces a carry into the middle column, which forces a high
carry into the first digit. Thus a five-digit parent of another
five-digit row is possible only for even parameter. The terminal
odd parameter, when greater than one, has exactly one palindromic
splitting. The same splitting works as a witness in odd bases,
where a complete classification would be different. For example,
in base three even a three-digit input, 13 in decimal, reaches the
target in six steps.

These observations gave the [criterion](even-entrance.md), the
full count for every even base and the first-hit times in decimal.
Here continuation through a palindrome and stopping on first
detection are different experiments. The decimal input 27972
exemplifies the distinction. The independent C++ replay covers
39 even bases. The Python scan of every positive integer up to
the target through base ten in even bases agrees exactly. Earlier
tests for powers of two were retained. A separate exploratory
scan to step 300 of seeds below the five-digit formula left
zero unresolved in binary, one in base four (290), 48 in base
eight and 3,336 in base sixteen. This illustrates the gap between
a target-specific minimum and a global one.

### Arithmetic tensor geometry of a complete inverse set

For the exact five-digit inverse set, complementing the last two
digits puts an identity on the natural cut. The remaining shifts
are at least half a base, giving square zero for the off-diagonal
part. The block itself is the half-base matrix. Permuting the two
column ranges identifies copies of the same binomial trees as in
the neutral carry calculation. The [resulting rank separation](entrance-tensor.md)
survives a relative Frobenius error of one half. Pairing reciprocal
squared singular values gives the lower bound $b^2/2$ uniformly.
An earlier bound using only the largest singular value loses
a logarithmic factor along powers of two.

Checked 43 spectrum calculations, including literal incidence
graphs in the selected bases through 512. Removing private leaves
of each component independently recovers the multiplicities.
C++ used 96-bit fixed-point intervals for the Gram eigenvalues,
with the smaller root obtained by reciprocation. Python used
112-bit intervals with direct subtraction and an analytical tail
bound after level 19. The limiting half-error rank divided by
$b^2$ in power-of-two bases lies between 0.512792 and 0.512794.
At $b=16$ the threshold before rounding is only about 0.00046
below 128, one reason to check the exact ceiling carefully.

The combined Lean export now has 87 named results in eleven
modules, checked in a dependency closure of 5,271 declarations.
It covers the connection between the integer ancestors and the
tensor entries, the two cut structures and the row-independence
certificate. Real spectral arguments and the asymptotic interval
are outside Lean. This joint export and the 209 separate concrete
seed theorems are included in the [local proof package](submission-status.md).

### Which palindrome test is being certified?

The [definition used by Wade VanLandingham](https://p196.org/html/definitions.html)
allows an initially palindromic input. The previous run counted it
as an immediate hit. Kept that interface and added a positive-time
test to the C++ scanner. A pattern fitted to the first iterate has
its own origin and seed. Fitting to the original input and just
suppressing the initial palindrome flag would leave an invalid
entrance for a strict certificate. The [two conventions](positive-steps.md)
agree on all 209 previously certified inputs.

The [minimum proof](../formal/FirstMinimum.lean) and integer controls
exclude all smaller starts than 22 in binary and 255 in base four for
positive-time testing. The bounds of five and sixteen additions on
the smaller inputs are attained. The second seed is itself a palindrome.
Its sixth iterate agrees with the eighth iterate from 318.
The older examples in the [archived account](https://p196.org/html/papers3.html)
precede these calculations. For strict testing the only unresolved
smaller base-four candidate than 318 is 290. No palindrome was found
in 100,000 additions from 290, ending at 46,096 base-four digits.
A separate Python integer computation reversed bytes and reversed
the four base-four positions within each byte, compensating for
partial leading bytes. No infinite conclusion follows. The affine
inspection covered just the first 4,096 additions, periods through
64 and candidate starts through 4,000, requiring five cycles.

Classifying maximal repdigits in power-of-two bases needed separate
treatment of binary and lengths one through three. For example every
positive binary repdigit reaches a palindrome in two additions.
The [full result](positive-steps.md#maximal-repdigits) uses a common
meeting with the earlier power-of-two orbit in the remaining cases.
The [replay](../results/positive_steps.json) also checks 224 repdigits,
132 suffix controls and decimal first-hit times. At the decimal
seven-digit target there are 921 inputs. Under positive-time testing
all have first hits ten steps after arrival. Counting the initial
state moves one first hit from 13 to zero.

### Closing the inverse search in odd bases

Starting at the unique direct predecessor class of the seven-digit
target, the [C++ inverse search](six-ancestors.md#inverse-search)
tries internal column carries and solves for the sums. This gave
23,066,610 classes below width seven over bases 2 through 1,048,576.
There were just 38 three-digit and 57 four-digit classes. They all
occurred in bases one below a power of two. The [short proof](mersenne-ancestors.md)
needs more than the alternating-sum residue modulo $b+1$. The
base-five triple $(6,2,2)$ passes that test but cannot occur after
a shorter input. An additional parity condition closes the proof.
The six-digit rows are controlled by halving the outer sum and
separate valuations of $b-1$ and $b+1$.

The [incoming positive times](entrance-times.md) have a one-step
test for widths three and four and a two-step test for width six.
At width five, a delayed hit was present even with a valid target
entrance. The only class with first hit 12 in the above interval
was in base 516159. The proof family containing it gives arbitrarily
large first times, with two exact hits before arrival. The
logarithmic upper bound applies only through the target.

A naive backward uniqueness claim on arbitrary five-digit triples
fails already in base five. Two different triples lead to $(3,4,1)$.
On incoming paths an invariant rules out the unequal carries.
Solving for a linear expression that doubles under equal carries
gives $(2b^2-1)x+by+z$ with the actual center $z$. The spare
middle slot in this mixed-radix representation might have
interrupted halving. A further inequality on triples near the
top of the middle range excludes the gap, giving an exact inverse
depth by divisibility and the first sum. [The proof](five-chains.md)
also puts all last-five codes into an interval of ratio two.
This permits a single scale selection for a membership query.
When implementing the independent root formula the shape
$(X,2X,3X)$ alone also matched A at $X=d$. Enforcing the
D-row scale bound $2X\le d$ removed the duplicate.

The [GMP implementation](../scripts/five_chains.cpp) uses this
coordinate and compares 120,823 rows by width, sums, arrival and
first positive hits with the carry engine in 4,137 bases. It
also handles 18 larger bases through $2^{521}-1$. The
[point-query check](../results/five_chains.json) includes positive
and negative cases, with all integers from zero to one above the
target in bases two through nine. Counting splittings gives
[closed forms](ancestor-counts.md) for both neighbors of powers
of two, and a uniform asymptotic formula for all bases. The
different orders of the number of classes on the two sides
do not extend to the order of magnitude of their five-digit
masses.

The [full interval comparison](../results/inverse_interval.json)
then matched every one of the 23,066,610 nonterminal classes,
including both times. The two engines emit different orders.
The verifier matches on base, width, both times and all sums,
consumes each key exactly once and checks every multiplicity.
The last first-hit class at time 12 accounts for 255 inputs.
Across this interval 4,325,269 extra inputs pass through the
target when counting positive times only. Looking first at
the valuation of $b+1$ missed exceptions such as 11, 43 and
171. The terminal quotient of a halving chain accounts for
these exceptions exactly when a shifted sum is a power of two.
The [formula and its aggregate](ancestor-counts.md#exactly-how-much-does-counting-the-input-change)
are checked against every base in the interval. The mean change
along dyadic intervals tends to $33/8$ inputs per base.

### Six-digit tensor cuts and expanded replay

Reordering the six digits gives ten balanced matrix cuts.
The [rank calculation](six-cuts.md) required keeping the leading
digit restriction. Swapping the outer pair can change the answer.
Coincidences between distinct classes affect the formulas, including
bases five and nine and a family with the terminal C parameter
equal to one. The [C++ check](../scripts/six_cuts.cpp) constructed
the matrices by forward arithmetic and completed unit elimination
for all 550 cases in 55 bases. Python independently checked literal
integer inputs and binary ranks through base nine. A lower bound
from the leading square minor alone does not imply robustness to
error. Using the two disjoint diagonal submatrices and an independent
bound on total mass gives the half-error separation.

The [joint proof](formal-suite.md) now includes 179 results in 24
modules and 6,915 declarations. It includes the exact description of
all incoming positive integers for every integer base, both time
conventions, and the rank witnesses. The polynomial sums, density
limits, exact ten-cut formulas and real error estimates are
supplementary arguments. All packages in this continuation are
for [local verification](submission-status.md).
