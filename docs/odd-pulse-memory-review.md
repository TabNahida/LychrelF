# Independent review of the one-row pulse reduction

Review date: 2026-10-20. Result: **pass**. This review examines the mathematical
reduction and the exact arithmetic implementation in
[the pulse-memory package](odd-pulse-memory.md). No correction is requested.

The three-history reduction is valid for the processed prefix ending at J.
The second-row height is zero at this equal, noncritical, nonendpoint
boundary. Each completed nonzero excursion must pass through a critical
site, and only the first site precedes J. Its valuation-two backward run
allows precisely the length-one and length-two choices. An unfinished N
excursion or endpoint T continuation cannot reach J. The stationary sector
inherits the frozen two-row reset; the length-two sector is already empty
by `i1+5<=J`. A failed third reset must therefore come from the first
length-one pulse. The proof correctly avoids the converse: a nonempty
pulse sector need not contain a failed reset.

The four-column seed calculation starts from the frozen eight-state
incoming superset. Its final formula has eight legal stacks with the full
unbounded parameter domain. The checker reconstructs reference values by
recurrence, uses independent sum/difference columns and rational interval
arithmetic, and compares every saved state and domain with the producer.
The 16 residue cases contain `16*(8+16+4+8+8)=704` state-domain occurrences.
Equality of the final set is claimed for the incoming superset; arbitrary
root histories are only asserted to be contained in it.

Deleting the inner row on the tail is exact from that seed. Every reference
normalized value between `i1+2` and J is strictly interior, so the normalized
column law forces the inner row to retain the reference value and forbids
both carry switches. The single first-carry discrepancy swaps positions at
each column. For either source second high bit, all first digits, second
digits, pending digits, and input sums are legal. Each target high bit can
be chosen to match the next selected source high bit. Thus every independent
choice from `{C_j,C_j+m}` lifts to an inner path; the proposed alphabet is
an equality, not just an overapproximation.

The remaining normalized inverse machine retains the whole legal source
fiber and every legal target fiber. The endpoint involution includes the
exceptional second-carry columns. Full target fibers prove composition of
projected edges, even when a projected inverse edge has several source
representatives. No unsupported uniqueness claim is made. This proof would
not justify projecting a previously fixed hidden high bit while forgetting
that restriction; the actual initial set contains the complete fibers.

The two-step discrepancy identity is correct for the stated even/odd pair
of relative phases. Modulo m, the first column contributes `1-2d_j` and the
next contributes `d_j+d_(j+2)-1`. Subtracting their normalized equations and
then subtracting `d_(j+2)-d_j` gives `4d_j-2`, together with
`2*(z_(j+1)-z_j)` from the endpoint switches. The scalar identity remains
necessary only; it does not replace the outer row's digit legality.

The half-period proof also holds for composite N with repeated prime
factors. Jacobi symbols force the half-period d to be even. If four divided
d, every prime divisor p of N would have `v2(ord_p(2))>=3`, hence p would be
one modulo eight. That contradicts `N=5 mod 8`. Therefore `d=2 mod 4`, as
claimed. This congruence does not prove tail extinction.

The independent report matches the current certificate and records 19 raw
controls, 11046 root-to-seed layers, 313 tail layers, and 178426 raw-state
occurrences. The ten focused tests include complete normalized-edge and
target-fiber comparisons in small bases, symbolic-domain and state mutations,
both critical-site orientations, and every two-edge discrepancy check in
the base-887 tail. This review inspected those tests and their scope without
repeating the completed run. Finite extinction in 12 through 33 phases is
explicitly separated from the unproved uniform extinction and third-row
reset. No finite-center existence or ordinary Lychrel claim is added.

The report and all certificate source hashes were checked against the
examined files. The package binds the predecessor
`results/spatial_reset_checkpoint_verification.json`, SHA-256
`eab7582a57cd3d67a8d9478443d307d19bf8fb244c279df3481cc3f0eaa849ac`,
and checks its 3650 non-overview bindings. This review changes no frozen
file and adds only this document.

| Examined file | SHA-256 |
| --- | --- |
| [Proof](odd-pulse-memory.md) | `3d0f25dae4b42c0760672de0a9bb828a8198b4f1e7a710c0f151f0935ee934dc` |
| [Producer arithmetic](../lychrelf/odd_pulse_memory.py) | `1636f2c648926fa4f879662970e016271d89e66284ea156be10cb0d52823bb66` |
| [Certificate producer](../scripts/certify_odd_pulse_memory.py) | `f326680ab0aeece198a24731f36057e692dfffa1cb2d8575df6b6851d6067347` |
| [Independent checker](../scripts/validate_odd_pulse_memory.py) | `ae0d05f313977d58ffbcd4ef2cbb3374063499a4085471923e05f48ad3147d06` |
| [Focused tests](../tests/test_odd_pulse_memory.py) | `c0066c10608f19162fe36027524aeb945344df08c6a6a7d5555d16ffea0e88a4` |
| [Certificate](../results/odd_pulse_memory_certificate.json.gz) | `812b2f22dfa20839de28a1a4a8fc80b2c8c82a71ae8543d6a9bcf78e37f7e617` |
| [Validation report](../results/odd_pulse_memory_validation.json) | `8b7e1a5522212efd5afd52a45879f51b6212976fb0525c9ebaf9eb23a6cdebab` |
