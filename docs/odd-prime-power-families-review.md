# Independent review of the two-critical prime-power family

Review date: 2026-10-20. Result: **pass**. This review examined the written
proof, producer, independent checker, nine focused tests, certificate, and
validation report listed below. No package correction is requested.

## Mathematical checks

The positivity obstruction modulo 137 applies to every exponent k: signed
powers of two have 68th power one, whereas 5 has 68th power minus one.
The order checks at 13 and 137 and their nonzero first lifting coefficients
prove the exact orders `12*13^(k-1)` and `68*137^(k-1)`. Their gcd is four,
and their lcm is `204*1781^(k-1)`. The root coordinate is a unit, so this
is the root-return length required by the imported carry classification.

Each local subgroup contains all principal units. Thus the local logarithms
of 3/5 lift, remain one modulo four, and satisfy the compatibility condition
for generalized CRT. The global half-order gives minus one at both prime
powers because the ratios of global to local orders are odd. This proves
both critical coordinates occur. The critical-A phase is the global
logarithm minus one; it need not be the earlier critical phase. An independent
lift calculation at k=4 gave length 1152449558364 and critical-A phase
666765353472, which exceeds half the length. The proof and test correctly
retain this ordering distinction.

For `a=1781`, the identity `v2(a^n-1)=2+v2(n)` proves that a generates all
units congruent to one modulo four at every power-of-two modulus. To obtain
`v2(b_k+5)=nu`, the exponent must make `a^k+3` congruent to `2^(nu+1)` modulo
`2^(nu+2)`. There is exactly one such exponent class modulo `2^nu`. The
proof's indices and lifting algorithm agree with this condition, including
nu=1: the exact class is even k, and its first admissible positive member
is k=2. The two lifts are distinguished at the next modulus, so selecting
the higher-valuation lift would be an error; the checker and mutation test
reject that error.

The finite-center consequences correctly import the existing
[interval-center theorem](odd-interval-centers.md). For nu=1, m is even and
all four interval selections have minimum source width 2L. For nu>=2, m is
odd, and the minimum-width counts are `E^2+O^2` and `2EO`, where E and O
count even and odd lengths. Every nonstationary selection first enters S at
time two. These finite realizations do not prove a third-row reset, an
arbitrary entry-time bound, an infinite finite-center orbit, or an ordinary
Lychrel seed; the proof and certificate explicitly leave those claims open.

## Implementation and evidence checks

The producer lifts each logarithm by solving its principal-unit equation.
The checker imports no new producer arithmetic: it tries all p possible
digits at each lift and requires a unique success. It also checks exact
orders using complete prime-factor lists, both critical-coordinate
identities, the global half-order, the phase congruences, and minimum-width
parity by direct counting. The valuation checker verifies the distinguishing
congruence and exact exponent period; for nu<=10 it additionally enumerates
every exponent residue. The nine tests cover positive controls, critical
ordering, false orders and logarithms, swapped labels, the wrong valuation
lift, wrong width counts, unsupported scope extensions, and invalid inputs.

The saved independent report passes 19 member controls and 66 valuation
classes, with the sole literal stationary-word control at base 887. Its
certificate hash and source hashes agree with the examined files. Large
root words and finite trajectories are not claimed to have been materialized.
The all-k and all-nu conclusions rest on the written proofs, not on these
finite controls. The review did not repeat the already completed focused
test run or repository regression.

The bound predecessor is
`results/spatial_reset_checkpoint_verification.json`, SHA-256
`eab7582a57cd3d67a8d9478443d307d19bf8fb244c279df3481cc3f0eaa849ac`.
The package checker verifies preservation of its 3650 non-overview bindings.
This review adds only this new document and changes no frozen file.

## Examined file hashes

| File | SHA-256 |
| --- | --- |
| [Proof](odd-prime-power-families.md) | `ad7189dcba7366fb410da60f7d917da221a546f7cc526b0425df4c2c8ac1cda2` |
| [Producer arithmetic](../lychrelf/odd_prime_power_families.py) | `6ecc7109aca425c81416120c74c117a6edfa52217c1c7a3de5c69c515af3ca50` |
| [Certificate producer](../scripts/certify_odd_prime_power_families.py) | `83830d8951cb946df833e8465c5052848c30c81e3583d18c2316194d3d66bafc` |
| [Independent checker](../scripts/validate_odd_prime_power_families.py) | `1e431ab4bcf2e289b3181254972ca976f7cac0d1c8f9137bb6ae19dec43455a7` |
| [Focused tests](../tests/test_odd_prime_power_families.py) | `baa3b9112683cbcb1b647660b860b9702d1ee467276cf362766c7a04474f8d36` |
| [Certificate](../results/odd_prime_power_families_certificate.json) | `a8b7f975f82edf37bb7289a8a0b7148ffa67aa3e338e0655094a1431648b7250` |
| [Validation report](../results/odd_prime_power_families_validation.json) | `b61796315ec2b9a09c7970a493c8be2d862fe16f53a452bb8c432b5b553136c4` |
