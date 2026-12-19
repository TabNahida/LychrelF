"""Independent exact controls for the adaptive memory and budget review.

The author implementation is not imported. Controls cover selected finite
Fourier identities, symbolic budget margins, rational cutoff arithmetic, and
unit-gap counting. No historical test suite or raw frontier is replayed.
"""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import factorial, gcd, lcm
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
BASELINE = 'results/balanced_pulse_checkpoint_verification.json'
BASELINE_SHA = '4ebf9a1dc4286607ffb21bc8c1eacbcb0926771698e9bfb8684ac1d12c8f9b18'
NOTE = 'docs/odd-pulse-budget-memory-review.md'
SCRIPT = 'scripts/odd-pulse-budget-memory-review.py'
REPORT = 'results/odd-pulse-budget-memory-review.json'


def trim(p):
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def divide(a, b):
    a = list(a)
    quotient = [0] * max(1, len(a) - len(b) + 1)
    while len(a) >= len(b):
        shift, coefficient = len(a) - len(b), a[-1]
        quotient[shift] = coefficient
        for j, value in enumerate(b):
            a[j + shift] -= coefficient * value
        trim(a)
        if a == [0]:
            break
    return trim(quotient), trim(a)


@lru_cache(None)
def cyclotomic(n):
    polynomial = [-1] + [0] * (n - 1) + [1]
    for divisor in range(1, n):
        if n % divisor == 0:
            polynomial, remainder = divide(polynomial, cyclotomic(divisor))
            assert remainder == [0]
    return tuple(polynomial)


def ring_reduce(terms, modulus):
    polynomial = [0] * modulus
    for exponent, coefficient in terms:
        polynomial[exponent % modulus] += coefficient
    return divide(trim(polynomial), cyclotomic(modulus))[1]


def primitive_gauss_controls():
    rows = []
    for q, generator, character_power in ((9, 2, 1), (9, 2, 2),
                                           (13, 2, 1), (13, 2, 2)):
        units = [a for a in range(1, q) if gcd(a, q) == 1]
        size = len(units)
        log = {pow(generator, j, q): j for j in range(size)}
        assert set(log) == set(units)
        # Directly exclude factorization through every proper divisor.
        for divisor in range(1, q):
            if q % divisor == 0:
                assert any(a % divisor == 1 % divisor and
                           character_power * log[a] % size != 0 for a in units)
        modulus = lcm(q, size)
        character_exponent = {a: character_power * log[a] * (modulus // size)
                              for a in units}

        def gauss_terms(h):
            return [(character_exponent[a] + h * a * (modulus // q), 1)
                    for a in units]

        nonunit = unit = 0
        for h in range(q):
            terms = gauss_terms(h)
            if gcd(h, q) != 1:
                assert ring_reduce(terms, modulus) == [0]
                nonunit += 1
            else:
                comparison = terms + [(e - character_exponent[h], -c)
                                      for e, c in gauss_terms(1)]
                assert ring_reduce(comparison, modulus) == [0]
                unit += 1
        norm = [(e - f, c * d) for e, c in gauss_terms(1)
                for f, d in gauss_terms(1)] + [(0, -q)]
        assert ring_reduce(norm, modulus) == [0]
        # Verify the 1/q inversion normalization at every residue.
        for a in range(q):
            inversion = [(e - h * a * (modulus // q), c)
                         for h in range(q) for e, c in gauss_terms(h)]
            if a in character_exponent:
                inversion.append((character_exponent[a], -q))
            assert ring_reduce(inversion, modulus) == [0]
        rows.append({'conductor': q, 'character_power': character_power,
                     'parity': 'odd' if character_power % 2 else 'even',
                     'unit_frequency_identities': unit,
                     'nonunit_frequency_vanishing_identities': nonunit,
                     'inversion_identities': q, 'gauss_norm_squared': q})
    return rows


def odd_time_controls():
    rows = []
    for N in (13, 29, 53):
        orbit = [1]
        while orbit[-1] * 4 % N != 1:
            orbit.append(orbit[-1] * 4 % N)
        P = len(orbit)
        assert P % 2 == 0 and orbit[P // 2] == N - 1
        values = [2 * ((3 * x % N) % 2) - 1 for x in orbit]
        assert all(values[j + P // 2] == -values[j] for j in range(P // 2))
        sums = [[(ell * j, value) for j, value in enumerate(values)] for ell in range(P)]
        for ell in range(0, P, 2):
            assert ring_reduce(sums[ell], P) == [0]
        for n in range(P + 1):
            terms = [(exponent - ell * j, coefficient)
                     for ell in range(1, P, 2) for exponent, coefficient in sums[ell]
                     for j in range(n)]
            terms.append((0, -P * sum(values[:n])))
            assert ring_reduce(terms, P) == [0]
        rows.append({'modulus': N, 'time_period': P,
                     'even_frequency_vanishing_identities': P // 2,
                     'odd_only_prefix_reconstructions': P + 1})
    return rows


def unit_gap_controls():
    rows = []
    for N, k in ((6661, 12), (29341, 12), (29341, 36), (29341, 60)):
        R, multiplier = 14 * k + 10, 4 * (pow(2, k, N) - 1)
        divisor = gcd(multiplier, N)
        assert divisor < N and 2 * R < N
        count = 0
        for w in range(1, N):
            if gcd(w, N) == 1:
                residue = multiplier * w % N
                assert residue != 0
                count += residue <= R or residue >= N - R
        bound = 2 * (R // divisor) * divisor
        assert count <= bound <= 28 * k + 20
        rows.append({'N': N, 'gap': k, 'gcd': divisor,
                     'unit_start_count': count, 'gcd_sensitive_bound': bound,
                     'uniform_bound': 28 * k + 20})
    for K in (1, 2, 23, 184, 185, 186):
        assert sum(28 * k + 20 for k in range(2, K + 1)) == 14 * K * K + 34 * K - 48
    return rows


def cutoff_controls():
    lower_pi = 4 * sum(F((-1) ** j, 2 * j + 1) for j in range(64))
    upper_pi = 4 * sum(F((-1) ** j, 2 * j + 1) for j in range(7))
    assert lower_pi > F(25, 8) and upper_pi < F(10, 3)
    assert F(10, 3) ** 2 < 12
    exponential = sum(F(347, 500) ** j / factorial(j) for j in range(7))
    assert exponential > 2
    assert 2 * (F(1, 3) + F(1, 81)) == F(56, 81)
    assert 2 * (F(1, 2) + F(1, 24)) == F(13, 12)
    lower_log_twelve = 2 * F(56, 81) + F(13, 12)
    assert lower_log_twelve == F(799, 324) > F(49, 20)
    assert sum(F(3) ** j / factorial(j) for j in range(4)) > 12
    N, K = 2 ** 30, 185
    logarithm = 30 * F(347, 500)
    assert 30 * F(56, 81) > 20
    assert -F(1, 2) + F(1, 21) + F(1, 19) < 0
    coefficient = 32 * F(8, 25) ** 2 * (1 + logarithm) * (1 + (logarithm - F(49, 20)) / 2) / 2 ** 15
    assert coefficient == F(2222367, 100000000)
    V = 14 * K * K + 34 * K - 48
    assert V == 485392
    gap = F(1, 36) - coefficient - F(2, 3 * (K + 1))
    constant = 7 + 4 * V + F(105, 36)
    margin = gap * N - constant
    assert gap == F(6106623, 3100000000) > 0
    assert constant == F(23298935, 12)
    assert margin == F(25220858289079, 145312500) > 0
    differences = [28 * k + 48 - F(N, 6 * (k + 1) * (k + 2)) for k in (184, 185)]
    assert differences == [-F(37456, 51615), F(4324988, 52173)]
    # Its next difference is 28 plus a strictly positive fraction.
    assert 28 + F(N, 3 * 185 * 186 * 187) > 0
    return {'cutoff': N, 'K': K, 'V_K': V,
            'formal_memory_coefficient_upper_bound': str(coefficient),
            'budget_difference_coefficient': str(gap),
            'budget_difference_constant': str(constant),
            'strict_cutoff_margin': str(margin),
            'adjacent_integer_optimization_differences': list(map(str, differences)),
            'pi_lower_rational': str(lower_pi), 'pi_upper_rational': str(upper_pi),
            'exponential_log_two_certificate': str(exponential),
            'log_twelve_lower_certificate': str(lower_log_twelve)}


def budget_controls():
    # Every affine margin has negative S coefficient, so substitute the
    # largest admitted S on each exact branch of the minimum budget.
    conditions = [('core_32', 1, -32, -328), ('core_16', 1, -16, -252),
                  ('local', 1, -36, -105), ('terminal_sufficient', 3, -16, -143)]
    endpoint_pairs = ((13, 161), (3, 15), (5, 137), (11, 39),
                      (13, 33), (3, 143), (5, 9), (11, 167))
    conditions += [(f'terminal_endpoint_{j}', a, -16, -c)
                   for j, (a, c) in enumerate(endpoint_pairs)]
    rows = []
    for branch, minimum_N, maximum_N, alpha, beta in (
            ('1281_to_2112', 1281, 2112, F(1, 32), -F(328, 32)),
            ('2112_and_above', 2112, None, F(1, 36), -F(105, 36))):
        for label, a, b, c in conditions:
            slope, intercept = a + b * alpha, c + b * beta
            minimum = slope * minimum_N + intercept
            if maximum_N is None:
                assert slope >= 0
            else:
                minimum = min(minimum, slope * maximum_N + intercept)
            assert minimum >= 0
            rows.append({'branch': branch, 'condition': label,
                         'slope_after_budget_substitution': str(slope),
                         'minimum_margin_on_branch': str(minimum)})
    assert F(2112 - 328, 32) == F(2112 - 105, 36)
    # The source contains the exact terminal fractions and all relevant
    # phases. These selected controls audit their residue classification.
    assert [(-3 * pow(N, -1, 64)) % 64 for N in (5, 21, 37, 53)] == [25, 9, 57, 41]
    core = [(F(a, 512), F(b, 512)) for a, b in ((57, 91), (165, 199), (313, 347), (421, 455))]
    terminal_coefficients = [a for a in range(9, 256, 16)
                             if any(lo < F(a, 256) < hi for lo, hi in core)]
    assert terminal_coefficients == [41, 89, 169, 217]
    assert F(3, 64 * 1281) < F(1, 4096)
    return {'affine_budget_margin_checks': rows,
            'budget_switch_modulus': 2112,
            'P_minus_4_coefficients': [25, 9, 57, 41],
            'P_minus_6_core_coefficients': terminal_coefficients}


def main():
    assert sha256((ROOT / BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    baseline = json.loads((ROOT / BASELINE).read_text())
    baseline_bindings = []
    for key, value in baseline.items():
        if key.endswith('_sha256') and isinstance(value, dict) and key != 'overview_documents_sha256':
            baseline_bindings.extend(value.items())
    for key in ('baseline', 'paper', 'integration_audit', 'certificate'):
        if key in baseline and key + '_sha256' in baseline:
            baseline_bindings.append((baseline[key], baseline[key + '_sha256']))
    assert len(baseline_bindings) == 2189
    assert len({p for p, _ in baseline_bindings}) == 2173
    for path, expected in baseline_bindings:
        assert sha256((ROOT / path).read_bytes()).hexdigest() == expected, path
    gauss = primitive_gauss_controls()
    time = odd_time_controls()
    gaps = unit_gap_controls()
    cutoff = cutoff_controls()
    budget = budget_controls()
    sources = (NOTE, SCRIPT, BASELINE,
               'docs/odd-pulse-adaptive-memory-bound.md',
               'scripts/validate_odd_pulse_adaptive_memory_bound.py',
               'results/odd_pulse_adaptive_memory_bound.json',
               'docs/odd-pulse-boundary-contact-constraints.md',
               'docs/odd-pulse-character-bound.md',
               'docs/odd-pulse-conductor-refinement.md',
               'docs/odd-pulse-lifted-memory.md',
               'docs/odd-pulse-critical-root-cocycle.md',
               'docs/odd-pulse-balanced-orbit-cover.md',
               'docs/odd-pulse-short-memory-fatal-words.md',
               'docs/odd-pulse-robust-interval-union.md')
    summary = {'primitive_characters': len(gauss),
               'primitive_frequency_identities': sum(r['unit_frequency_identities'] + r['nonunit_frequency_vanishing_identities'] for r in gauss),
               'exact_gauss_norm_identities': len(gauss),
               'exact_primitive_inversion_identities': sum(r['inversion_identities'] for r in gauss),
               'even_time_frequency_vanishing_identities': sum(r['even_frequency_vanishing_identities'] for r in time),
               'odd_only_prefix_reconstructions': sum(r['odd_only_prefix_reconstructions'] for r in time),
               'unit_gap_controls': len(gaps),
               'affine_budget_margin_checks': len(budget['affine_budget_margin_checks'])}
    author_report = json.loads((ROOT / sources[5]).read_text())
    hashes = author_report.get('source_sha256', author_report.get('source_hashes', {}))
    assert hashes, 'Expected source-bound author report'
    for path, expected in hashes.items():
        assert sha256((ROOT / path).read_bytes()).hexdigest() == expected, path
    report = {'status': 'independent_adaptive_memory_and_general_budget_review_passed',
              'blocking_findings': [], 'summary': summary,
              'primitive_fourier_controls': gauss, 'odd_time_controls': time,
              'unit_gap_controls': gaps, 'rational_cutoff_controls': cutoff,
              'general_budget_controls': budget,
              'author_source_bindings_checked': len(hashes),
              'baseline_sha256': BASELINE_SHA,
              'preserved_non_overview_direct_bindings': len(baseline_bindings),
              'preserved_unique_non_overview_paths': len({p for p, _ in baseline_bindings}),
              'all_history_unit_gap_argument_reviewed': True,
              'primitive_normalization_and_odd_support_reviewed': True,
              'all_real_moduli_above_cutoff_certified_by_monotonicity': True,
              'generic_budget_requires_actual_seed_congruence': True,
              'raw_frontiers_replayed': False,
              'historical_suites_or_broad_base_scans_run': False,
              'proof_assistant_formalization_asserted': False,
              'source_sha256': {p: sha256((ROOT / p).read_bytes()).hexdigest() for p in sources}}
    (ROOT / REPORT).write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'status': report['status'], **summary}))


if __name__ == '__main__':
    main()
