# Reproducing the experiments

**English** · [简体中文](commands.zh-CN.md)

[Project](../README.md) · [Documentation](README.md) · [Verification](verified/README.md)

Run the examples from a checkout. For build requirements and the current
scanner options see [native searches](native-search.md). The longer
commands below reproduce individual studies and historical runs. Some
write to `results/`. Use a separate copy to preserve archived reports.

## Checking the new results

From the repository root run the following commands to check saved
seeds, search coverage, coded examples and a small decimal certificate.

```sh
xmake -j4
xmake test
python3 -B -I scripts/return_seeds.py
python3 -B -I scripts/single_census.py
python3 -B -I scripts/return_nine.py
python3 -B -I scripts/return_minima.py
python3 -B -I scripts/return_ranges.py
python3 -B -I scripts/return_codes.py
python3 -B -I scripts/intersection.py
python3 -B -I scripts/decimal_bounds.py
python3 -B -I scripts/quinary.py
python3 -B -I scripts/quinary_short.py
python3 -B -I scripts/quinary_fibers.py
python3 -B -I scripts/root_blocks.py
python3 -B -I scripts/power_roots.py
python3 -B -I scripts/quinary_entrance.py
python3 -B -I scripts/quinary_codes.py --count 3000
python3 -B -I scripts/quinary_search.py --count 3000
python3 -B -I scripts/quinary_palindromes.py
python3 -B -I scripts/quinary_sets.py
python3 -B -I scripts/seven.py
python3 -B -I scripts/middle.py
```

See the [native guide](native-search.md) for larger runs. Details of
graph searches, kernel replay and larger certificates appear in
[minimum returns](return-minima.md), [return codes](return-codes.md),
[set intersection](lychrel-intersection.md) and [decimal bounds](decimal-window.md).
The on-demand compilation options below apply to the earlier programs.

### Recheck the decimal results

Build the two C++ programs below, then retrieve examples with seven prescribed outer sums. The last two commands check the price vectors for the random waiting time and the preimage counts for two copies of 7436. These checks leave `results/` unchanged.

```sh
xmake -b decimal_seven_pairs
xmake -b decimal_pell
python3 -I -B scripts/decimal_seven_pairs.py --lookup F5926II
python3 -I -B scripts/decimal_separated.py --lookup F5926II 61
python3 -I -B scripts/decimal_samples.py
python3 -I -B scripts/decimal_pell.py
```

To check the two checkpoint summaries and their shared endpoint on a CPU, run these commands. Only the full procedures linked below repeat the long additions and audit every carry.

```sh
python3 -I -B scripts/decimal_bridge.py
python3 -I -B scripts/decimal_checkpoint.py
```

For a new search or dual-kernel replay, use the commands in the corresponding proof note. These procedures differ substantially in time and storage.

| Claim | How to reproduce it |
|---|---|
| The first 200 million steps from 196 | [First 100 million](decimal-100m.md) · [Next 100 million](decimal-checkpoint.md) · [Transfer at 62 million](decimal-bridge.md) |
| First palindrome times | [Seven pairs](decimal-seven-pairs.md) · [Larger widths](decimal-separated.md) · [Zero padding for 196](decimal-padded.md) · [Random inputs](decimal-samples.md) |
| Merging with a prescribed orbit | [Three additions](decimal-pell.md) · [Nine additions](decimal-nine.md) · [Free middles](decimal-nine-open.md) |
| Roots and their proportions | [Middle blocks](decimal-obstruction.md) · [Checkpoint counts](decimal-middle-roots.md) · [Fibonacci bound](decimal-proportion.md) · [Cubic bound](decimal-moment.md) · [Threshold](decimal-threshold.md) |

### Reproduce the search and the proof separately

The [base-five proof](quinary.md) includes a short integer-only check.
For a new search followed by dual-kernel replay, run these as separate jobs.
The backward search with a limit on retained branches can miss solutions.
Each returned start is checked without assuming search completeness.

```sh
python3 -B -I scripts/quinary_short.py --search
python3 -B -I scripts/quinary_short.py --lean
python3 -B -I scripts/quinary_fibers.py --lean
python3 -B -I scripts/root_blocks.py --lean
python3 -B -I scripts/power_roots.py --lean
python3 -B -I scripts/quinary_codes.py --lean
python3 -B -I scripts/quinary_palindromes.py --search
python3 -B -I scripts/quinary_palindromes.py --lean
python3 -B -I scripts/quinary_sets.py --lean
```

These checks cover the [six-step classification](six-returns.md) and
[base-197 triples](triple-197.md). The classification page gives the full
native commands and memory use.

```sh
python3 -B -I scripts/six_returns.py
python3 -B -I scripts/six_examples.py --lean
python3 -B -I scripts/triple197.py --lean
python3 -B -I scripts/triple_paths.py
```

The [four-step survey](four-survey.md) gives the native build commands.
Check the digits first, then optionally replay all [127 packed proofs](packed-digits.md).

```sh
python3 -B -I scripts/four_survey.py
python3 -B -I scripts/four_survey.py --lean
```

The [extension through base 500,001](four-extension.md) adds 130 examples. Recover the bases of the 123 two-digit returns from the carry totals with the second command.

```sh
python3 -B -I scripts/four_survey.py --extension
python3 -B -I scripts/rim_radix.py --extension
python3 -B -I scripts/four_survey.py --extension --lean --workers 1
```

For the [eight six- and eight-step seeds](short-cycles.md), first check
the digit lines. The last command reconstructs their search paths and
checks their proofs.

```sh
python3 -B -I scripts/short_cycles.py
xmake build paired_short
python3 -B -I scripts/short_cycles.py --search --lean
```

For the [other paired bases](paired-short.md), replay the saved digits with
`python3 -B -I scripts/paired_seeds.py`. The full proof jobs below can
take hours. Use a separate folder for each job. See the [block proof](results.md#a-long-proof-in-base-4073906)
for the largest example.

```sh
python3 -B -I scripts/paired_seeds.py --lean --keep build/paired-lean
python3 -B -I scripts/block_seed.py --keep build/block-lean
```

For the [repeated ends](end-recurrence.md) and the [base-seven threshold](seven-matches.md), use the following checks. The [42-step exclusion](seven-returns.md) gives the native build and full search commands.

```sh
python3 -B -I scripts/return_frames.py --lean
python3 -B -I scripts/seven_record.py --lean
python3 -B -I scripts/seven_exterior.py
python3 -B -I scripts/seven_gaps.py
```

The [28-pair test](decimal-palindrome.md) gives the marked search and center enumeration. The [width classification](decimal-spacing.md) gives the 67 fills, infinite family, counts and Lean replay.

See the [21,145-pair threshold](decimal-depth.md) for the full decimal search through step 47 and the independent replay of the 34-step witness.

For [end matches](decimal-ends.md), [all nines](maximal-repdigits.md)
and [the 176-step comparison](guarded-comparison.md) use the commands in
the individual proofs. The first two require large finite calculations.

The [nine-base graph bounds](root-images.md) require separate integer checks for the number of inputs and the number of first images. For a single [power-of-two target](power-roots.md), the final command selects a predecessor by its zero-based rank.

```sh
python3 -B -I scripts/verify_paired_preimages.py --bin-dir build/native
python3 -B -I scripts/root_images.py --bin-dir build/native
python3 -B -I scripts/power_roots.py --base 4 --digits 23 --index 0
```

### Running historical checks

The historical integrity checks compare exact source hashes, including
the old documentation and build files. To run the full original Python
test suite use a checkout of [the matching source package](submission-status.md#historical-packages).
For current arithmetic and document regression tests, use

```sh
python3 -B -m unittest discover -s tests -p test_quinary.py
python3 -B -m unittest discover -s tests -p test_roots.py
python3 -B -m unittest discover -s tests -p test_word_growth.py
python3 -B -m unittest discover -s tests -p test_new_returns.py
python3 -B -m unittest discover -s tests -p test_lychrel_intersection.py
python3 -B -m unittest discover -s tests -p test_decimal_bounds.py
python3 -B -m unittest discover -s tests -p test_decimal_growth.py
python3 -B -m unittest discover -s tests -p test_public_docs.py
```

## Run from the repository root

Use Python 3.11 or later. The reference library needs only the standard
library. The primary searches use [C++20, GMP and OpenMP](native-search.md).
The commands below compile their native engine on demand. Add
`--bin-dir build/native` to a native subcommand to reuse the binaries from
`xmake -j4`. All seed arguments are integers written in decimal, even when
the selected base differs.

```bash
# Exact digits and carry chains.
python3 -m lychrelf trace 196 --base 10 --steps 10

# Discover an affine run family and certify every parameter.
python3 -B scripts/native_scan.py patterns 318 --base 4 --steps 120

# Search repeated words, with an exact root-bound palindrome check.
python3 -B scripts/native_scan.py block-patterns 22 --base 2 --steps 200 --max-block-width 4

# Generate a certified family in a chosen power-of-two base.
python3 -m lychrelf power-family --base 8

# Recover and certify published examples in bases 2, 4, 11, 17, and 26.
python3 -B scripts/native_scan.py examples --output build/known_examples.json

# Re-certify saved seeds and classify their eventual affine families.
python3 -m lychrelf classify results/multibase_1_1024_steps300.json \
  --output results/family_catalogue_1_1024.json

# Bounded parallel multibase search; --stop is exclusive.
python3 -B scripts/native_scan.py study --bases 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 \
  --start 1 --stop 1025 --steps 300 --pattern-steps 300 --workers 2 \
  --output build/multibase_1_1024_steps300.json

# Revisit saved unresolved seeds with the repeated-word search.
python3 -B scripts/native_scan.py followup --all-survivors \
  --output build/block_followup_all.json

# Reproducible finite checks of the independently proved carry criteria.
python3 scripts/check_carry_criteria.py

# Compare one structured template in bases 2..36 and 64,128,256.
python3 scripts/probe_template.py

# Enumerate short cores directly inside growing shells, with exact edges.
python3 scripts/explore_shells.py

# Check the binary finite-core criterion and certify every accepted family.
python3 scripts/check_binary_cores.py

# Solve necessary column equations for transferring reference families.
python3 scripts/analyze_carry_skeletons.py

# Compare compatible outer shells with exact core recurrences.
python3 scripts/search_shell_core_map.py

# Classify the outer equations at every word length, for bases 2..36.
python3 scripts/outer_carry_automaton.py

# Use the all-base arithmetic criterion and check an infinite shell family.
python3 scripts/probe_outer_bases.py --max-base 20000 \
  --output results/outer_base_arithmetic_bases2_20000.json

# Decide the specified four-step core return without a width cutoff.
python3 scripts/core_return_automaton.py
python3 scripts/base26_core_loops.py
python3 scripts/base26_complete_core_language.py
python3 scripts/probe_core_base_arithmetic.py
python3 scripts/certify_extended_base_shells.py
python3 scripts/parametric_core_bases.py --max-width 11
python3 scripts/certify_base1286_shell.py
python3 scripts/certify_universal_core_lifts.py
python3 scripts/certify_run_core_lifts.py
python3 scripts/validate_run_core_lifts.py
python3 scripts/classify_shared_core_languages.py
python3 scripts/validate_shared_core_languages.py
python3 scripts/certify_shared_core_grammar.py
python3 scripts/validate_shared_core_grammar.py
python3 scripts/certify_universal_core_insertions.py
python3 scripts/validate_universal_core_insertions.py
python3 scripts/certify_core_wrappers.py
python3 scripts/validate_core_wrappers.py
python3 scripts/certify_shared_core_codec.py
python3 scripts/validate_shared_core_codec.py
python3 scripts/audit_unary_core_closure.py
python3 scripts/certify_core_constructor_obstructions.py
python3 scripts/validate_core_constructor_obstructions.py
python3 scripts/certify_core_contexts.py
python3 scripts/validate_core_contexts.py
python3 scripts/certify_base146_context_shells.py
python3 scripts/validate_base146_context_shells.py
python3 scripts/certify_base146_core_codec.py
python3 scripts/validate_base146_core_codec.py
python3 scripts/certify_core_base_bounds.py
python3 scripts/validate_core_base_bounds.py
python3 scripts/certify_binary_single_extra_overflow.py
python3 scripts/review_binary_single_extra_overflow.py
python3 scripts/core_lift_normal_form.py
python3 scripts/classify_palindromic_core_bases.py
python3 scripts/validate_palindromic_core_bases.py
python3 scripts/check_base1286_tail_separation.py
python3 scripts/probe_core_carry_pumping.py
python3 scripts/validate_core_carry_pumping.py
python3 scripts/check_outer_quadratic_obstructions.py
python3 scripts/search_core_return_bases.py --min-base 2 --max-base 2000 --state-cap 100000
python3 scripts/validate_extended_core_search.py
python3 scripts/certify_discovered_shell_families.py
python3 scripts/scan_palindromic_core_bases.py
python3 scripts/validate_palindromic_core_positive_search.py
python3 scripts/probe_palindromic_forest_invariants.py
python3 scripts/probe_modular_carry_centering.py
python3 scripts/probe_short_absorption_cores.py
python3 scripts/validate_short_absorption_cores.py
python3 scripts/probe_one_digit_plateaus.py
python3 scripts/validate_one_digit_plateaus.py
python3 scripts/probe_reachable_plateau_carries.py
python3 scripts/validate_reachable_plateau_carries.py
python3 scripts/probe_raw_plateau_carry_depth.py
python3 scripts/validate_raw_plateau_carry_depth.py
python3 scripts/review_raw_plateau_images.py
python3 scripts/probe_raw_plateau_acceptance.py
python3 scripts/validate_raw_plateau_acceptance.py
python3 scripts/validate_raw_plateau_completion.py
python3 scripts/review_raw_plateau_completions.py
python3 scripts/certify_periodic_local_obstructions.py
python3 scripts/validate_periodic_local_obstructions.py
python3 scripts/certify_binary_minimum_growth.py
python3 scripts/validate_binary_minimum_growth.py
python3 scripts/certify_binary_temporal_boundaries.py
python3 scripts/validate_binary_temporal_boundaries.py
python3 scripts/certify_binary_overflow_schedules.py
python3 scripts/validate_binary_overflow_schedules.py
python3 scripts/certify_binary_two_copy_boundaries.py
python3 scripts/validate_binary_two_copy_boundaries.py

# Exhaust the eight-step return graphs and compare their full languages.
python3 scripts/long_core_return_automaton.py --radius 2 --max-seconds 180 \
  --max-states 200000 --output results/long_core_return_automata_radius2.json
python3 scripts/validate_long_core_returns.py
python3 scripts/probe_core_period_congruences.py
python3 scripts/validate_core_endpoint_dynamics.py
python3 scripts/search_normalized_core_termination.py
python3 scripts/validate_normalized_core_termination.py
python3 scripts/endpoint_pruned_core_returns.py --radius 3 \
  --output results/endpoint_pruned_radius3_reduced_graphs.json.gz
python3 scripts/validate_endpoint_pruned_graphs.py
python3 scripts/image_filtered_core_returns.py --bases 14 20 24 36 \
  --radius 4 --max-states 10000 --max-seconds 10 \
  --output results/image_filtered_radius4_graphs.json.gz
python3 scripts/validate_core_image_language.py
python3 scripts/validate_core_exact_image.py
python3 scripts/exact_image_filtered_core_returns.py --bases 14 20 24 36 \
  --radius 5 --max-states 10000 --max-seconds 10 \
  --max-short-candidates 1000000 --max-short-seconds 10 \
  --output results/exact_image_filtered_radius5_graphs.json.gz
python3 scripts/validate_exact_image_core_graphs.py

# Derive one-run boundaries and arbitrary-degree polynomial reversals.
python3 scripts/analyze_one_run_boundaries.py
python3 scripts/probe_one_run_periods.py
python3 scripts/validate_one_run_periods.py
python3 scripts/close_one_run_period_twelve.py
python3 scripts/validate_one_run_period_twelve.py
python3 scripts/certify_exterior_growth_bounds.py
python3 scripts/validate_exterior_growth_bounds.py
python3 scripts/classify_exterior_equality.py
python3 scripts/validate_exterior_equality.py
python3 scripts/certify_exterior_block_twenty.py
python3 scripts/validate_exterior_block_twenty.py
python3 scripts/review_exterior_block_twenty.py
python3 scripts/certify_exterior_block_twenty_four.py
python3 scripts/validate_exterior_block_twenty_four.py
python3 scripts/probe_multifront_polynomials.py
python3 scripts/classify_polynomial_results.py
python3 scripts/followup_multifront_polynomials.py
python3 scripts/probe_periodic_polynomials.py
python3 scripts/validate_periodic_polynomials.py
python3 scripts/review_periodic_supported_denominators.py
python3 scripts/analyze_periodic_bulk.py
python3 scripts/probe_three_digit_interiors.py
python3 scripts/validate_periodic_bulk.py
python3 scripts/review_periodic_bulk.py

# Vary all internal carries while retaining the base-26 phase layout.
python3 scripts/search_layout_carries.py
python3 scripts/classify_carry_results.py

# Recover known cycles directly from their initial quadratic polynomials.
python3 scripts/recover_coefficient_controls.py

python3 -m unittest discover -s tests -v
```

Commands emit JSON. `--output` writes it to a file. The exact arithmetic
core stores digits least significant first; displayed numerals, repeated
words, and template signatures are most significant first.

The affine detector uses three fitting cycles and at least three additional
validation cycles by default. Its default bounds are period 12 and entry
step 64. These bounds limit discovery, not the scope of a successful
symbolic certificate. The repeated-word detector uses aligned chunks with
fixed boundary words; it is not a complete parser for every possible block
decomposition.

## Evidence levels

| Status | Meaning |
| --- | --- |
| `palindrome_found` | Exact calculation reached a palindrome. |
| `unresolved_within_limit` | No palindrome within the finite limit; no proof follows. |
| `empirical_pattern` / `empirical_block_pattern` | Finite samples fit a proposed family. |
| `verified_symbolic_family` / `verified_symbolic_block_family` | Exact identities and non-palindromicity hold for every nonnegative parameter; a seed entry is still required. |
| `verified_symbolic_orbit` | Universal edges and a positive parameter-shift recurrence prove every member of the starting template, including its symbolic preperiod. |
| `verified_binary_core` | A finite core satisfies the documented theorem, proving its four-phase shell family for every k >= 2. |
| `verified_coefficient_family` | Exact quadratic reversals, positive scaled closure, and nonpalindrome bounds prove the family on one explicit common parameter domain. |
| `verified_polynomial_family` | The same obligations hold for every coefficient of an arbitrary supported polynomial degree, including any symbolic prefix. |
| `verified_one_run_boundary_family` | Exact canonical boundary recurrence with positive growth and nonpalindromicity proves a one-run family on one common domain. |
| `verified_constant_drift_obstruction` | An invariant sign region forbids any future finite scaled polynomial return; it does not decide a seed's Lychrel status. |
| `finite_columns_feasible` | A carry assignment solves the sampled layout; the separate all-parameter certificate must be checked. |
| `no_assignment_for_sampled_layout` | An exact complete search excludes the specified finite column system, hence that all-parameter layout. |
| `node_limit_reached` | Carry feasibility remains unresolved within the computational budget. |
| `proved_by_symbolic_family` / `proved_by_symbolic_block_family` | The infinite family and the specific seed's complete entry path are verified. |
| `finite_checks_passed` | Regression checks passed; this status alone is not an infinite proof. |
| `not_verified` / `rejected_seed_prefix` | An obligation failed; eventual palindrome formation is not implied. |

The proofs use explicit algebra and exact integer/rational arithmetic.
The implementation is not a formally verified theorem-prover kernel.
Rediscovered published constructions are not claimed as new results.
