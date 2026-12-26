# C++ searches and independent replay

**English** · [简体中文](native-search.zh-CN.md)

## Build once

The new ordinary searches use C++20 for batched trajectories, pattern
discovery, graph exploration, large integer counts and numerical linear
algebra. Python schedules jobs and checks the results. The original
Python modules remain available for comparison and for reproducing
the earlier checkpoints. The older exploratory scripts in this archive
include Python searches outside the current pipeline.

Use Python 3.11 or later, GCC with OpenMP, the GMP C++ development
headers and libraries, and [xmake](https://xmake.io/) 3.0 or later.
The [build file](../xmake.lua) uses system libraries directly. On the reference
64-bit Linux build each scanner digit fits in an unsigned long. Python uses
the standard library. Run from the repository root.

~~~sh
xmake f -m release
xmake -j4
xmake test
python3 -B scripts/replay_ordinary.py --bin-dir build/native
~~~

The default release build puts 63 engines and three C++ tests in
`build/native`. For one engine use `xmake build native_scan`. To use
a different output root, run `xmake f -o build/other`, rebuild and
pass `--bin-dir build/other/native` to Python. With Clang installed the
separate `wide_cuts` target builds the two extra-width variants needed
for the largest single-run frontiers. They use Clang's unsigned
`_BitInt` extension and run without OpenMP. They are optional for the
default replay. For the original `replay_ordinary.py` commands only,
omitting `--bin-dir` builds
each needed binary separately in a temporary folder with g++. An
explicit directory must already contain the requested programs. Rebuild
after editing a native source or header.

If you extract the source ZIP inside another xmake project, pin the
build to the extracted directory with `xmake f -P . -m release`,
`xmake -P . -j4` and `xmake test -P .`. The archive's replay script
does this automatically.

## Additional searches and checks

These programs use binaries built with xmake, by default in `build/native`.
Try the [saved checks](commands.md) first. Run large searches and decimal
proof generation separately to limit peak memory.

| Topic | C++ programs | Check |
|---|---|---|
| [Least bases and censuses](return-minima.md) | `return_search`, `return_orbits` | Two carry solvers. Every deferred case must be resolved. Python recounts bases and middle digits and checks the integer identities step by step. |
| [Return codes](return-codes.md) | `return_codes` | Rebuild useful states and extract loops. Python checks the meeting conditions using individual columns. |
| [Decimal bounds](decimal-window.md) | `decimal_window`, `decimal_density`, `reduce_decimal_density`, `audit_decimal_window` | The last program uses integer arithmetic on prefixes to check every local inequality separately. |
| [Base five](quinary.md) | `quinary_search`, `quinary_entrance`, `quinary_palindromes` | Enumerate exterior paths, solve for earlier centers and find palindromic predecessors. Python adds the witnesses forward and verifies every edge used in the palindrome count. |
| [Paired growth](paired-short.md) | `paired_short`, `audit_paired_short`, `neutral_sieve`, `audit_neutral_sieve` | Compare two enumerations, check the full digits and [bound the density](neutral-sieve.md). |
| [Several growing words](word-returns.md) | `word_returns`, `word_exterior`, `alternating_strips`, `temporal_center` | Check [minimum periods](word-exterior.md), [alternation](alternating-strips.md) and [joint carry patterns](neutral-windows.md). |
| [Decimal end matches](decimal-ends.md) | `decimal_ends`, `audit_decimal_ends`, `decimal_ring`, `audit_decimal_ring`, `decimal_layers` | Check the 435-pair threshold, including the separate alternating period 32 and the 434-pair counterexample. |
| [Decimal nines](maximal-repdigits.md) | `nines` | Compare the native digit stream with a packed-decimal Python calculation at each finite width. |
| [Constant middle in base seven](seven-window.md) | `seven_layers` | Check the carry transitions used in the width bound. |

```sh
python3 -B -I scripts/return_seeds.py --search
python3 -B -I scripts/return_minima.py --scan
python3 -B -I scripts/return_ranges.py --scan
python3 -B -I scripts/single_census.py --scan
python3 -B -I scripts/return_nine.py --scan
python3 -B -I scripts/return_codes.py --scan --jobs 1
python3 -B -I scripts/decimal_bounds.py --density
```

Use `--lean` on each of the three seed batches and the [intersection construction](lychrel-intersection.md)
to regenerate proofs and check them with two kernels. The codes have
a separate `return_proofs.py`. For decimal work, `--density` checks the
stored certificate. The larger `--rebuild` and `--window` runs regenerate
the frequency and window certificates respectively. These checks are
independent of the original default replay groups.

## Search

~~~sh
python3 -B scripts/native_scan.py scan --bin-dir build/native \
  --base 10 --start 1 --stop 1000 --steps 200 --workers 2 --output build/decimal.json
python3 -B scripts/native_scan.py study --bin-dir build/native \
  --bases 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 --start 1 --stop 1025 \
  --steps 300 --pattern-steps 300 --workers 2 --output build/study.json
python3 -B scripts/native_scan.py patterns 318 --bin-dir build/native --base 4 --steps 120
python3 -B scripts/native_scan.py patterns 255 --bin-dir build/native --base 4 --steps 90 --from-step 1
python3 -B scripts/native_scan.py block-patterns 22 --bin-dir build/native \
  --base 2 --steps 200 --max-block-width 4
python3 -B scripts/native_scan.py examples --bin-dir build/native --output build/examples.json
python3 -B scripts/native_scan.py followup --bin-dir build/native \
  --input build/study.json --all-survivors --output build/blocks.json
~~~

All seed arguments are decimal. Start is inclusive and stop exclusive.
GMP handles multiword seed values. Native jobs use machine-sized bounds
and the platform's unsigned long radix limit. Python's own conversion
limit for very long decimal strings can also apply. Step zero is
included by default. For `patterns`, `block-patterns`, `scan` and
`study` the option `--from-step 1` selects
[VanLandingham's convention](positive-steps.md). A follow-up study
inherits that setting. Budgets and first-hit times are absolute.
A fit under this option starts from the first iterate and reports
its relative times and the origin separately. Pattern inspection
covers at most the requested prefix.
The scanner expands seed ranges in batches, parallelizes independent
seeds with OpenMP, and emits results in input order.

The [scanner](../scripts/native_scan.cpp) does the digit additions,
palindrome tests, run and repeated-block decompositions, and affine
fits. The [driver](../scripts/native_scan.py) checks the protocol and
passes each candidate through [exact certification](../lychrelf/proofs.py)
including its finite entrance. A family claim needs both polynomial
identities and a proof preventing every future palindrome. The bounded
failure to find a family leaves the seed unresolved. The switch to
native code is explicit so that the same example can also be compared
against `python3 -m lychrelf`.

[Independent controls](../results/native_scan_replay.json) compare
313 jobs, including a radix of $2^{64}-1$, against the Python reference.
Four original JSON reports are reproduced byte for byte. The study
above contains 15,360 pairs of seed and base, with 14,826 palindrome
hits, 375 symbolic certificates and 159 unresolved pairs. Use the
original relative input name for an exact follow-up report comparison,
since its path is recorded in the JSON.

For this two-worker study, three local wall times in seconds were
1.750, 1.789, 1.721 for the Python reference and 0.260, 0.285,
0.270 for the prebuilt native program plus Python checks and output.
The ratio of medians is about 6.48. Compilation was excluded. These
are measurements under variable load on one machine.

## Incoming paths to the seven-digit target

~~~sh
printf '2 1048576 3\n' | build/native/short_ancestors
printf '10 0\n7 1\n10 2 27972\n' | build/native/five_chains
printf '31\n' | build/native/six_cuts
~~~

The [inverse search](six-ancestors.md#inverse-search) accepts
inclusive base intervals through $2^{60}$ and four modes. Use
0 for the short rows and totals, 1 for all rows, 2 for all
rows with [positive times](entrance-times.md) or 3 for timing
records and histograms. The [GMP program](five-chains.md)
uses integer coordinates with arbitrary-precision bases. Its
mode 2 returns the exact arrival depth or $-1$ for nonmembership.
A negative response says nothing about Lychrel status. The
[rank program](six-cuts.md) treats all ten balanced cuts, in
lexicographic order of the three row indices containing zero.
It accepts bases 2 through 80 and builds the literal nonzero
entries, so its memory cost grows rapidly.

For the [full interval comparison](ancestor-counts.md#aggregating-the-convention-change),
use `python3 -B scripts/verify_inverse_interval.py --bin-dir build/native --workers 4`.
The C++ engines produce the rows in batches of 2,048 bases. The
Python verifier compares them, weights classes by digit splittings
and checks independent formulas for every base. The `power` replay
group includes this comparison with the default two workers.

## Replay groups

The [replay driver](../scripts/replay_ordinary.py) compares fresh data
against checked-in reports without overwriting them. To run a subset,
append for example `--groups catalog scan coded temporal`. The first
nine rows are the default. The final two rows require additional tools.

| Group | Computation and independent check |
| --- | --- |
| `catalog` | [209-base index](../results/ordinary_catalog.json), interpolation, exact polynomial identities and seed entrances |
| `scan` | Seed and pattern controls, [both time conventions and maximal repdigits](positive-steps.md) |
| `coded` | [Ternary](ternary-lychrel.md) and [base-six](base6-orbits.md) arithmetic, including literal block insertions |
| `pairs` | [Exterior and center graphs](paired-periods.md) with independent unquotiented graph enumeration and [preimage counts](paired-preimages.md) |
| `temporal` | [All-winding exclusions](temporal-center.md) and [unbounded base progressions](alternating-groups.md) checked directly from graphs and digit rules |
| `growth` | [Cycle means](growth-means.md) checked by block addition, integer potentials and tight cycles |
| `ancestry` | [Reverse trees](ordinary-ancestry.md) with two native solvers, brute-force controls and direct forward replay |
| `walks` | [Disjoint orbit codes](paired-orbits.md), [cut ranks](orbit-tensor.md) and [entropy](orbit-entropy.md) |
| `power` | [Neutral preimages](power-of-two-preimages.md), [rank formula](atg-carry-cuts.md), [weighted entropy](atg-entropy.md), [even bases](even-entrance.md), [five-digit ranks](entrance-tensor.md), [inverse search](six-ancestors.md), [arrival and hit times](entrance-times.md), [GMP queries](five-chains.md) and [six-digit ranks](six-cuts.md) |
| `lean` | The earlier exports and [joint proof](formal-suite.md) of 179 named results, with replay and negative controls |
| `catalogue_lean` | Regenerate and check [209 theorems](catalogue-lean.md) in 12 batches |

~~~sh
python3 -B scripts/replay_ordinary.py --groups lean
python3 -B scripts/replay_ordinary.py --groups catalogue_lean
~~~

Use the installed elan toolchain `leanprover/lean4:v4.35.0` including
`leanchecker`, `leanexport` and `nanoda_bin`. No Mathlib is used.
The [proof bundle record](submission-status.md) details the source
and export checks. For the catalogue use one worker by default to
limit memory. With sufficient memory add `--workers 3` to check
batches concurrently. A local three-worker regeneration took about
seven minutes. The graph and census results have separate verifiers.
Numerical estimates of entropy are diagnostic.

## Large computations outside default replay

For the [single-run frontiers](one-run-frontiers.md), build the
wide variants as well. The two full commands below write the primary
and independent reports. Use a separate working copy to preserve
an existing checkpoint.

~~~sh
xmake build -j2 wide_cuts
python3 -B scripts/certify_one_run_frontiers.py --threads 3 --bin-dir build/native
python3 -B scripts/verify_one_run_frontiers.py --threads 3 --bin-dir build/native
~~~

The 131 complete cases cover 64,830,438 cyclic schedules and billions
of expanded entries. Allow several gigabytes of memory and substantial
CPU time. Other large searches including the [billion-base census](lifted-one-overflow.md)
and [period-seven minimum](period-seven.md) have their own reproduction
instructions. An exhausted resource budget gives no verdict. The
full Python reference for the paired-period calculation is available
in [verify_paired_python.py](../scripts/verify_paired_python.py).

For focused regression tests use
`python3 -B scripts/check_one_run_checkpoint.py --run-tests`. It writes
a new test record with timings, so use a scratch copy if preserving
the archived hashes. Checking the historical manifest with no options
requires the [original checkout](submission-status.md#historical-packages).
For a read-only subset in the current tree, run
`python3 -B -m unittest tests.test_native_scan tests.test_local_replay`.
For a ZIP extraction use its own `SHA256SUMS` and `LOCAL-REPLAY.md`.
