# Independent review of the complete 6661-power extinction family

## Verdict

The [refined family proof](odd-pulse-refined-family-extinction.md) proves
pulse extinction by J-1 for every positive k=1 modulo four in
N=6661^k. The analytic part covers k>=5; the remaining k=1 is supplied
by an existing independently validated complete seed-superset computation.
The two parts cover all stated exponents without extrapolating a finite
experiment. No blocking mathematical or implementation issue was found.

This review is by the integrating parent, separate from the author of
the family package. It read the complete proof, producer and report,
checked all nineteen source hashes, independently recomputed its small
arithmetic and rational comparisons, and inspected the archived k=1
control and validation directly. It did not rerun the producer's main
function or repeat the historical raw replay.

## 1. Arithmetic and analytical range

Trial division through 81 proves primality of 6661. The complete prime
factorization 2220=4*3*5*37 and proper quotient powers certify the exact
order of two. The residue 1+1751*6661 modulo 6661 squared is nontrivial,
so the existing binomial lifting proof gives the full prime-power order.
The logarithm 1560 of 3/5 is even, yielding an odd relative root visit;
5^2220 differs from one and supplies the positivity obstruction.
The residue 6661=5 modulo 16 gives precisely k=1 modulo four for the
valuation-two subclass.

Since ord_6661(2)=2220, every gcd(2^j-1,6661^k) is one for
2<=j<=64, at every k. Consequently the exact gap mass is 59535.
The proof does not infer its all-exponent value from sampled powers.

Keeping omega(N)=1 in the already reviewed character proof legitimately
gives formal bound 16sqrt(N)(1+ln N)(2+ln N)+3 and interval discrepancy
4sqrt(N)(1+ln N)(2+ln N). The normalized subgroup average and its
principal term are unchanged. The newer conductor-absorption refinement
is not needed as a premise for this independent proof route.

For N>=2^60, monotonicity of N^(-1/2)(1+ln N)(2+ln N) and
ln2<1 give the exact coefficient 1891/33554432<1/1024. The actual
memory comparison retains the complete exceptional correction and has
positive coefficient 877/199680, against constant 15241417/64.
The inequality already holds at 2^60 and becomes stronger thereafter.
The interval's unit-density estimate exceeds 1/512 at the same cutoff.
Its time-counting margin is 2205/134217728, with the finite subtraction
3/512. These comparisons were checked independently with rational numbers.

The sampled even phases 2 through P-6 leave three columns before J-1.
The raw three-column lemma applies simultaneously to every surviving
history since all memories have magnitude below m/16. Root-visit parity
does not enter this interval argument. Because 6661>2^12, k>=5 places
N above 2^60, and L/N=2220/6661 exceeds 1/16.

## 2. The archived finite bridge

The gzip certificate has one base-3327 control with critical phases
449 and 1559, complemented first-site orientation, seed phase 451,
target phase 1557, and first empty phase 462. Its twelve layers start
with the full two-state normalized seed

    (1,0,0,831), (1,0,1,831),

and end with the empty set. The seed is at relative phase two, the
empty frontier at thirteen, and the target at J=1108. Thus the exact
archive gives extinction strictly before J-1, as required by the
composition theorem. The separate historical validation explicitly
certifies the exact tail from the reset superset and binds this same
certificate. Its frozen proof review confirms that this is a complete
incoming-superset calculation, not merely an observed subset of paths.

The current review imports that previously verified finite evidence by
its exact source hash. It does not claim a new raw replay. This use of
a single finite base case is logically different from inferring the
unbounded analytic range from the earlier finite controls.

## 3. Composition and limitations

The existing three-history reduction has exactly one remaining sector,
the first-site length-one pulse. Emptying its complete incoming superset
therefore supplies the third normalized reset. The frozen all-carry local
exclusion then gives Pre^3(P_(0,1)) empty and excludes fourth avoiding
chains in the same complete necessary L-pair relation.

The note correctly preserves the temporal limitation: extinction by J-1
does not prove every earlier odd-root window unreachable. Nor does this
necessary-prefix result imply an unrestricted all-width entry theorem,
auxiliary-map termination, or an ordinary Lychrel seed. These distinctions
remain explicit in the report flags.

## 4. Reviewed source snapshot

The following exact hashes bind the review to the inspected sources.

| Source | SHA-256 |
| --- | --- |
| `docs/odd-pulse-refined-family-extinction.md` | `9b39b3c87bc14f27526185d1f13aa5aff5a7ccadd78834c9109cdf248a353cd9` |
| `scripts/validate_odd_pulse_refined_family_extinction.py` | `b4a29e3d7b80f4c8e5f0e091edb62fdda4dc25dd48cfba2d84ff1a243697f0f0` |
| `results/odd_pulse_refined_family_extinction.json` | `7ca32b33008c46fbfc8a84552caa73e6f57295e11a9b00108476d2ae0e2ac21c` |
| `results/odd_pulse_memory_certificate.json.gz` | `812b2f22dfa20839de28a1a4a8fc80b2c8c82a71ae8543d6a9bcf78e37f7e617` |
| `results/odd_pulse_memory_validation.json` | `8b7e1a5522212efd5afd52a45879f51b6212976fb0525c9ebaf9eb23a6cdebab` |
