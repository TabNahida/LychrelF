"""Bounded controls and exact constants for the analytic pulse-memory proof.

Complex-arithmetic checks guard Fourier normalizations; their tolerances
are not used as an all-parameter character-sum proof.
"""
from cmath import exp
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt, log, pi, sqrt
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
REPORT = 'results/odd_pulse_character_bound.json'


def prime_factors(value):
    result = []
    for candidate in range(2, isqrt(value)+1):
        if value % candidate == 0:
            result.append(candidate)
            while value % candidate == 0:
                value //= candidate
    if value > 1:
        result.append(value)
    return result


def cyclic_character(prime, exponent, index):
    modulus = prime**exponent
    order = (prime-1)*prime**(exponent-1)
    factors = prime_factors(order)
    generator = next(a for a in range(2, modulus)
                     if gcd(a, modulus) == 1
                     and all(pow(a, order//q, modulus) != 1 for q in factors))
    logs = {pow(generator, j, modulus): j for j in range(order)}
    assert len(logs) == order
    values = [exp(2j*pi*index*logs[x]/order) if x in logs else 0j
              for x in range(modulus)]
    return values, logs, generator


def gauss_controls():
    records = []
    for prime, exponent in ((13, 1), (29, 1), (5, 2), (7, 2)):
        modulus = prime**exponent
        order = (prime-1)*prime**(exponent-1)
        for index in range(1, order, 2):
            if exponent > 1 and index % prime == 0:
                continue
            values, _, generator = cyclic_character(prime, exponent, index)
            fourier = [sum(values[a]*exp(2j*pi*h*a/modulus) for a in range(modulus))
                       for h in range(modulus)]
            error = max(abs(fourier[h]-(values[h].conjugate()*fourier[1]
                                        if gcd(h, modulus) == 1 else 0))
                        for h in range(modulus))
            norm_error = abs(abs(fourier[1])**2-modulus)
            assert error < 1e-9 and norm_error < 1e-9
            partial, maximum = 0j, 0.0
            for value in values[1:]:
                partial += value
                maximum = max(maximum, abs(partial))
            assert maximum <= sqrt(modulus)*(1+log(modulus))
            records.append({'modulus': modulus, 'generator': generator, 'character_index': index,
                            'fourier_identity_maximum_error': error,
                            'gauss_squared_norm_error': norm_error,
                            'maximum_prefix_magnitude': maximum})
    return records


def imprimitive_controls():
    records = []
    for prime, exponent, extra, index in (
        (13, 1, (29,), 1), (13, 1, (29, 37), 3),
        (13, 2, (29,), 1), (5, 2, (7,), 3)
    ):
        values, _, _ = cyclic_character(prime, exponent, index)
        conductor = prime**exponent
        modulus = conductor
        for p in extra:
            modulus *= p
        half = (modulus-1)//2
        direct = sum(values[a % conductor] for a in range(1, half+1)
                     if gcd(a, modulus) == 1)
        inclusion = 0j
        for mask in range(1 << len(extra)):
            divisor, sign = 1, 1
            for bit, p in enumerate(extra):
                if mask & (1 << bit):
                    divisor *= p
                    sign = -sign
            inclusion += sign*values[divisor % conductor]*sum(
                values[v % conductor] for v in range(1, half//divisor+1))
        parity = sum((2*(x % 2)-1)*values[x % conductor]
                     for x in range(1, modulus) if gcd(x, modulus) == 1)
        parity_expected = -2*values[2]*direct
        error = max(abs(direct-inclusion), abs(parity-parity_expected))
        assert error < 1e-8
        records.append({'modulus': modulus, 'conductor': conductor, 'character_index': index,
                        'extra_distinct_primes': list(extra), 'maximum_identity_error': error})
    return records


def subgroup_controls():
    modulus = 13*29
    _, logs13, _ = cyclic_character(13, 1, 1)
    _, logs29, _ = cyclic_character(29, 1, 1)
    subgroup, current = [], 1
    while not subgroup or current != 1:
        subgroup.append(current)
        current = 4*current % modulus
    period = len(subgroup)
    assert period == 42
    by_frequency = [[] for _ in range(period)]
    for j13 in range(12):
        for j29 in range(28):
            numerator = Fraction(j13*logs13[4], 12)+Fraction(j29*logs29[4], 28)
            frequency = numerator*period
            assert frequency.denominator == 1
            frequency = int(frequency) % period
            def character(x):
                if gcd(x, modulus) != 1:
                    return 0j
                return exp(2j*pi*(j13*logs13[x % 13]/12+j29*logs29[x % 29]/28))
            complete = sum((2*(x % 2)-1)*character(x) for x in range(modulus))
            by_frequency[frequency].append((complete, character(3), character(5)))
    assert all(len(fiber) == 8 for fiber in by_frequency)
    error = 0.0
    for c, position in ((3, 1), (5, 2)):
        for frequency, extensions in enumerate(by_frequency):
            direct = sum((2*((c*h % modulus) % 2)-1)*exp(2j*pi*frequency*j/period)
                         for j, h in enumerate(subgroup))
            average = sum(item[0]/item[position] for item in extensions)/8
            error = max(error, abs(direct-average))
    assert error < 1e-8
    l1_maximum = 0.0
    for length in range(period+1):
        coeffs = [sum(exp(-2j*pi*frequency*j/period) for j in range(length))/period
                  for frequency in range(period)]
        l1 = sum(abs(value) for value in coeffs)
        assert l1 <= 2+log(period)
        l1_maximum = max(l1_maximum, l1)
    return {'modulus': modulus, 'subgroup_order': period, 'extension_count': 8,
            'cosets_checked': [3, 5], 'twisted_sums_checked': 2*period,
            'maximum_averaging_error': error, 'interval_lengths_checked': period+1,
            'maximum_normalized_interval_fourier_l1': l1_maximum}


def exact_constants():
    threshold = 2**96
    assert Fraction(1, 49)+Fraction(1, 50) < Fraction(1, 4)
    cutoff_coefficient = Fraction(16*97*98, 2**24)
    assert cutoff_coefficient < Fraction(1, 72)
    assert Fraction(1, 72)+Fraction(2, 9) == Fraction(17, 72)
    assert Fraction(1, 4)-Fraction(17, 72) == Fraction(1, 72)
    assert Fraction(threshold, 72)-Fraction(5, 4) > 0
    # Coefficients in N, W, constant for the exact-centering clearance.
    clearance = (Fraction(1, 16)-Fraction(1, 144), Fraction(-1),
                 Fraction(-9, 16)-Fraction(9, 2)-2)
    assert clearance == (Fraction(1, 18), Fraction(-1), Fraction(-113, 16))
    assert tuple(144*x for x in clearance) == (8, -144, -1017)
    return {'threshold_modulus_decimal': str(threshold), 'threshold_power_of_two': 96,
            'cutoff_comparison_numerator': 72*16*97*98,
            'cutoff_comparison_denominator': 2**24,
            'formal_memory_large_modulus_bound': 'N/72+3',
            'actual_memory_even_root_bound': '17N/72-5',
            'even_root_survival_threshold': '(N-25)/4',
            'survival_threshold_minus_upper_bound': 'N/72-5/4',
            'odd_exact_center_clearance_numerator': '8N-144W-1017',
            'odd_exact_center_clearance_denominator': 144}


def main():
    gauss = gauss_controls()
    imprimitive = imprimitive_controls()
    subgroup = subgroup_controls()
    constants = exact_constants()
    sources = ('scripts/validate_odd_pulse_character_bound.py', 'docs/odd-pulse-character-bound.md',
               'docs/odd-pulse-critical-root-cocycle.md', 'docs/odd-pulse-centered-root-criterion.md',
               'docs/odd-pulse-root-window.md', 'docs/odd-root-centered-compatibility.md',
               'docs/odd-pulse-memory.md', 'docs/odd-two-critical-reset.md')
    result = {'status': 'analytic_memory_constants_and_bounded_fourier_controls_passed',
              'exact_constants': constants, 'primitive_character_controls': gauss,
              'imprimitive_character_controls': imprimitive, 'subgroup_controls': subgroup,
              'summary': {'primitive_characters': len(gauss), 'imprimitive_characters': len(imprimitive),
                          'subgroup_twisted_sums': subgroup['twisted_sums_checked'],
                          'interval_lengths': subgroup['interval_lengths_checked']},
              'numerical_checks_used_as_unbounded_proof': False,
              'floating_point_tolerance_used_to_certify_theorem_inequalities': False,
              'mathematical_proof_written': True,
              'independent_mathematical_review_complete': True,
              'independent_review_documents': ['docs/odd-pulse-character-bound-review.md',
                                               'docs/odd-root-exact-memory-review.md'],
              'claim_scope': 'Qualifying even-root moduli N>=2^96; separately exact-formal-memory local odd-root windows of every finite radius on an infinite family.',
              'all_smaller_even_root_moduli_checked': False,
              'all_odd_root_extinction_asserted': False,
              'odd_local_seed_reachability_asserted': False,
              'ordinary_lychrel_existence_asserted': False,
              'new_raw_scan_performed': False,
              'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources}}
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], **result['summary']}))


if __name__ == '__main__':
    main()
