"""Independent exact controls for half-character and weighted-gap memory.

Reuse only the preceding independent review's integer polynomial helper.
No author implementation or historical validation entry point is run.
"""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import runpy

ROOT = Path(__file__).resolve().parents[1]
PRIOR_SCRIPT = 'scripts/odd-pulse-budget-memory-review.py'
helpers = runpy.run_path(str(ROOT / PRIOR_SCRIPT))
ring_reduce = helpers['ring_reduce']
BASELINE = helpers['BASELINE']
BASELINE_SHA = helpers['BASELINE_SHA']
NOTE = 'docs/odd-pulse-budget-memory-review-half.md'
SCRIPT = 'scripts/odd-pulse-budget-memory-review-half.py'
REPORT = 'results/odd-pulse-budget-memory-review-half.json'


def half_factorization_controls():
    rows = []
    q, generator, order = 13, 2, 12
    logarithms = {pow(generator, j, q): j for j in range(order)}
    for N, exponent, missing in ((169, 1, ()), (221, 1, (17,)),
                                  (221, 3, (17,)), (689, 1, (53,)),
                                  (3757, 1, (17,)), (6409, 1, (17, 29))):
        primitive_half = [(exponent * logarithms[a], 1) for a in range(1, (q + 1) // 2)]
        induced_half = [(exponent * logarithms[a % q], 1)
                        for a in range(1, (N + 1) // 2) if gcd(a, N) == 1]
        right_side = []
        prefixes = []
        for count in range(len(missing) + 1):
            for selected in combinations(missing, count):
                d = 1
                for prime in selected:
                    d *= prime
                assert N % (q * d) == 0 and (N // (q * d)) % 2 == 1
                length = (N - 1) // (2 * d)
                assert length == q * ((N // (q * d) - 1) // 2) + (q - 1) // 2
                direct = [(exponent * logarithms[a % q], 1)
                          for a in range(1, length + 1) if a % q]
                assert ring_reduce(direct + [(e, -c) for e, c in primitive_half], order) == [0]
                right_side.extend((e + exponent * logarithms[d % q], c * (-1) ** count)
                                  for e, c in primitive_half)
                prefixes.append({'d': d, 'length': length})
        assert ring_reduce(induced_half + [(e, -c) for e, c in right_side], order) == [0]
        annihilated = any(exponent * logarithms[p % q] % order == 0 for p in missing)
        if annihilated:
            assert ring_reduce(induced_half, order) == [0]
        rows.append({'N': N, 'primitive_conductor': q, 'character_exponent': exponent,
                     'missing_primes': missing, 'exact_prefix_reductions': prefixes,
                     'half_sum_annihilated_by_missing_prime': annihilated})
    return rows


def paired_kernel_controls():
    rows = []
    for q in (13, 17, 25):
        half = (q - 1) // 2
        for h in range(1, half + 1):
            # In the 2q-th root ring, multiply the paired sine sum by
            # e^(pi*i*h/q)-e^(-pi*i*h/q), avoiding division or floats.
            terms = []
            for a in range(1, half + 1):
                terms.extend(((2 * h * a + h, 1), (2 * h * a - h, -1),
                              (-2 * h * a + h, -1), (-2 * h * a - h, 1)))
            terms.extend(((0, -2 * (-1) ** h), (h, 1), (-h, 1)))
            assert ring_reduce(terms, 2 * q) == [0]
        a = (q - 1) // 4
        assert half == 2 * a
        assert sum(range(2, half + 1, 2)) == a * (a + 1)
        assert F(2 * a * (a + 1), q * q) == F(1, 8) + F(1, 4 * q) - F(3, 8 * q * q)
        rows.append({'q': q, 'paired_frequency_identities': half,
                     'exact_even_frequency_weight': a * (a + 1)})
    assert F(8, 25) * F(2, 3) + F(3, 20) == F(109, 300)
    assert F(1, 8) + F(1, 4 * 13) == F(15, 104) < F(3, 20)
    return rows


def weighted_gap_controls():
    rows = []
    for K in (1, 2, 10, 166, 167):
        V = sum(28 * k + 20 for k in range(2, K + 1))
        T = sum(k * (28 * k + 20) for k in range(2, K + 1))
        W = sum((1 - F(k, K + 1)) * (28 * k + 20) for k in range(2, K + 1))
        assert T == F(28, 3) * K ** 3 + 24 * K ** 2 + F(44, 3) * K - 48
        assert W == V - F(T, K + 1)
        assert W == F(14, 3) * K ** 2 + F(58, 3) * K - 48 + F(48, K + 1)
        rows.append({'K': K, 'V': V, 'T': T, 'W': str(W)})
    # Maximize the number of gaps in the relaxed capacity model by
    # filling shorter gaps first; this is not a raw trajectory claim.
    relaxed = []
    for n in (0, 1, 2, 152, 1000, 10000):
        remaining, count, k = n, 0, 2
        while remaining >= k:
            used = min(28 * k + 20, remaining // k)
            remaining -= k * used
            count += used
            k += 1
        for K in (1, 2, 10, 167):
            W = F(14, 3) * K ** 2 + F(58, 3) * K - 48 + F(48, K + 1)
            assert count <= W + F(n, K + 1)
        relaxed.append({'length': n, 'max_relaxed_gap_count': count})
    return {'polynomial_controls': rows, 'relaxed_length_capacity_controls': relaxed}


def cutoff_controls():
    N, K = 2 ** 28, 167
    logarithm = 28 * F(347, 500)
    assert logarithm == F(2429, 125)
    assert -F(1, 2) + F(1, 18) + F(1, 17) < 0
    formal = F(128, 25) * (F(8, 25) * logarithm + F(109, 300)) * (1 + (logarithm - F(49, 20)) / 2) / 2 ** 14
    assert formal == F(2342464219, 120000000000)
    W = F(14, 3) * K ** 2 + F(58, 3) * K - 48 + F(48, K + 1)
    assert W == F(2799922, 21)
    coefficient = F(1, 36) - formal - F(2, 3 * (K + 1))
    constant = 7 + 4 * W + F(105, 36)
    margin = coefficient * N - constant
    assert coefficient == F(3602750467, 840000000000) > 0
    assert constant == F(14933195, 28)
    assert margin == F(506943471155623, 820312500) > 0
    differences = [F(28 * k + 72, 3) - F(N + 288, 6 * (k + 1) * (k + 2))
                   for k in (166, 167)]
    assert differences == [-F(224194, 10521), F(73418, 10647)]
    assert F(N - 25, 4) - F(N - 105, 36) == F(2 * N - 30, 9) > 0
    return {'cutoff': N, 'K': K, 'weighted_mass': str(W),
            'formal_coefficient': str(formal), 'budget_difference_coefficient': str(coefficient),
            'budget_difference_constant': str(constant), 'strict_cutoff_margin': str(margin),
            'integer_minimizer_adjacent_differences': list(map(str, differences))}


def main():
    assert sha256((ROOT / BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    half = half_factorization_controls()
    kernels = paired_kernel_controls()
    gaps = weighted_gap_controls()
    cutoff = cutoff_controls()
    sources = (NOTE, SCRIPT, BASELINE, PRIOR_SCRIPT,
               'docs/odd-pulse-budget-memory-review.md',
               'results/odd-pulse-budget-memory-review.json',
               'docs/odd-pulse-adaptive-memory-half-character.md',
               'scripts/validate_odd_pulse_adaptive_memory_half_character.py',
               'results/odd_pulse_adaptive_memory_half_character.json',
               'docs/odd-pulse-adaptive-memory-bound.md',
               'docs/odd-pulse-centered-root-criterion.md',
               'docs/odd-pulse-critical-root-cocycle.md')
    checked = []
    for report_path in (sources[5], sources[8]):
        data = json.loads((ROOT / report_path).read_text())
        for path, expected in data['source_sha256'].items():
            assert sha256((ROOT / path).read_bytes()).hexdigest() == expected, path
        checked.append({'path': report_path, 'bindings_checked': len(data['source_sha256'])})
    report = {'status': 'independent_half_character_weighted_memory_review_passed',
              'blocking_findings': [], 'exact_half_factorization_controls': half,
              'paired_frequency_kernel_controls': kernels, 'weighted_gap_controls': gaps,
              'rational_cutoff_controls': cutoff, 'reviewed_report_bindings': checked,
              'summary': {'imprimitive_half_sum_identities': len(half),
                          'exact_prefix_reductions': sum(len(r['exact_prefix_reductions']) for r in half),
                          'paired_frequency_identities': sum(r['paired_frequency_identities'] for r in kernels),
                          'weighted_gap_polynomial_controls': len(gaps['polynomial_controls']),
                          'relaxed_length_capacity_controls': len(gaps['relaxed_length_capacity_controls'])},
              'uniform_cutoff': 2 ** 28,
              'half_character_conductor_assumptions_reviewed': True,
              'weighted_gap_all_history_quantifiers_reviewed': True,
              'either_root_temporal_composition_reviewed': True,
              'historical_suites_broad_scans_or_raw_replays_run': False,
              'baseline_sha256': BASELINE_SHA,
              'source_sha256': {p: sha256((ROOT / p).read_bytes()).hexdigest() for p in sources}}
    (ROOT / REPORT).write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'status': report['status'], **report['summary']}))


if __name__ == '__main__':
    main()
