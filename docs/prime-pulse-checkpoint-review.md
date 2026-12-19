# Review of the prime-power, pulse-memory, and period-ten checkpoint

## Mathematical scope

The [paper supplement](carry-structures-research-supplement.md) was checked
against the three topic proofs. The prime-power family has two critical
sites for every positive exponent and an explicit infinite exponent class
for each positive dyadic valuation. Its actual two-map finite-center
consequences import the existing center theorem. The pulse package proves
an eight-state seed and exact one-row reduction, leaving uniform extinction
open. The period-ten package completes one finite graph and combines it
with earlier results to exclude eventual exterior periods 1 through 12.

The base-122 finite return bounds retain their image-language, padding-rank,
and width hypotheses. The eventual-periodicity argument uses a fixed
finite radius after the finite seed's first image, with no common
stabilization time assumed for all coordinates. The 101-edge graph witness
is explicitly an exterior witness; finite-center acceptance is not inferred.
None of the packages or the supplement asserts a new ordinary Lychrel seed.

Independent detailed reviews of the odd proofs are preserved in
[the family review](odd-prime-power-families-review.md) and
[the pulse review](odd-pulse-memory-review.md). The base-122 package has
independent complete raw-column graph reconstruction and separate Python
checks of every phase column, graph rank, temporal rotation, and witness.

## Baseline and inventory

The predecessor is `results/spatial_reset_checkpoint_verification.json`,
SHA-256 `eab7582a57cd3d67a8d9478443d307d19bf8fb244c279df3481cc3f0eaa849ac`.
Its 3650 non-overview bindings refer to 1954 unique frozen paths. All are
included in the inherited inventory; none is mistakenly treated as a new
file. The two overview documents are the only inherited paths permitted
to change. New paths and both overviews are bound by the delta manifest.
Exact inventory comparison rejects later additions and deletions as well
as changed bytes.

The predecessor's 1254 passing tests are inherited by unchanged source and
input bytes. The added packages have their own focused execution and input
snapshot. Neither the paper nor the integration script describes this as
a new run of the old complete suite. The test log and report are separately
bound by the assembled manifest.

The combined focused run passed all 28 tests in 17.595 unittest seconds
(17.694 wrapper seconds). Its snapshot covers the three packages' declared
new prerequisites, certificates, and complete graph artifact. Other
exploratory scripts are inventoried separately; inclusion in the repository
does not mean they were executed by these three test suites.

## A review finding and its correction

An initial version of the delta script checked report status, theorem-scope
flags, certificate bindings, and selected artifact hashes. A read-only
mutation review found that this did not constrain every report claim.
It accepted a new ordinary-Lychrel claim in the family report, inflated
family and pulse counts, and a false independent graph-equality flag in
the period-ten report. A graph-artifact hash mutation was already rejected.
No real repository report was altered in these fixtures.

The corrected script pins the entire reviewed immutable validation report
for each of the three packages. It hashes the same bytes that it parses,
so the field set, every count, independence flag, negative scope claim,
certificate binding, and provenance are fixed together. It also verifies
the certificate's complete source set, current source hashes, checkpoint,
scope, and graph-artifact binding. The three pins match the completed
independent reports. This byte-identity check avoids maintaining a second
partial copy of each report schema.

All five mutations were repeated with coherent mocked byte and text reads
and rejected. These are integration mechanics fixtures, not additional
mathematical experiments or a substitute for running the package tests.

## Reproduction

After the final new sources and artifacts are present:

```sh
python3 -B scripts/check_prime_pulse_checkpoint.py --run-tests
python3 -B scripts/check_prime_pulse_checkpoint.py --write
python3 -B scripts/check_prime_pulse_checkpoint.py
```

The last command rechecks all baseline bindings, new file bytes, exact
inventory, fixed independent reports, certificate prerequisites, focused
test inputs, English text, Python syntax, local document links, and
whitespace. The [manifest](../results/prime_pulse_checkpoint_verification.json)
and [focused test report](../results/prime_pulse_checkpoint_test_summary.json)
record the final execution. The broader research goal remains active.
