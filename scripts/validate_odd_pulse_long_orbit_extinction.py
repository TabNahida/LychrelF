"""Exact constants and finite algebra controls for long-orbit extinction.

Integer cyclotomic arithmetic checks the Fourier normalizations. The
unbounded inequalities are proved in the companion document, not sampled.
No floating-point arithmetic, raw-tail replay, or large orbit is used.
"""
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import gcd
from pathlib import Path
import argparse
import json


ROOT = Path(__file__).resolve().parents[1]
REPORT = 'results/odd_pulse_long_orbit_extinction.json'


def trimmed(poly):
    poly = list(poly)
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def monic_quotient(numerator, denominator):
    remainder = trimmed(numerator)
    assert denominator and denominator[-1] == 1
    quotient = [0]*max(0, len(remainder)-len(denominator)+1)
    while len(remainder) >= len(denominator):
        offset = len(remainder)-len(denominator)
        coefficient = remainder[-1]
        quotient[offset] = coefficient
        for j, value in enumerate(denominator):
            remainder[offset+j] -= coefficient*value
        remainder = trimmed(remainder)
    assert not remainder
    return tuple(trimmed(quotient))


@lru_cache(None)
def cyclotomic(order):
    poly = (-1,)+(0,)*(order-1)+(1,)
    for divisor in range(1, order):
        if order % divisor == 0:
            poly = monic_quotient(poly, cyclotomic(divisor))
    assert poly[-1] == 1
    return poly


def reduced(poly, order):
    remainder = trimmed(poly)
    divisor = cyclotomic(order)
    while len(remainder) >= len(divisor):
        offset = len(remainder)-len(divisor)
        coefficient = remainder[-1]
        for j, value in enumerate(divisor):
            remainder[offset+j] -= coefficient*value
        remainder = trimmed(remainder)
    return tuple(remainder)


def difference(left, right):
    size = max(len(left), len(right))
    return [(left[i] if i < len(left) else 0)-(right[i] if i < len(right) else 0)
            for i in range(size)]


def shifted(poly, shift):
    size = len(poly)
    target = [0]*size
    for i, value in enumerate(poly):
        target[(i+shift) % size] += value
    return target


def cyclic_product(left, right):
    assert len(left) == len(right)
    size = len(left)
    result = [0]*size
    first = [(i, x) for i, x in enumerate(left) if x]
    second = [(j, y) for j, y in enumerate(right) if y]
    for i, x in first:
        for j, y in second:
            result[(i+j) % size] += x*y
    return result


def even_primitive_gauss_controls():
    p, order = 13, 156
    logs = {pow(2, j, p): j for j in range(12)}
    assert len(logs) == 12 and len(cyclotomic(order))-1 == 48
    records = []
    for index in (2, 4, 6, 8, 10):
        sums = []
        for h in range(p):
            poly = [0]*order
            for a in range(1, p):
                poly[(13*index*logs[a]+12*h*a) % order] += 1
            sums.append(poly)
        assert not reduced(sums[0], order)
        for h in range(1, p):
            expected = shifted(sums[1], -13*index*logs[h])
            assert not reduced(difference(sums[h], expected), order)
        conjugate = [sums[1][-j % order] for j in range(order)]
        norm = cyclic_product(sums[1], conjugate)
        norm[0] -= p
        assert not reduced(norm, order)
        records.append({'prime': p, 'nonprincipal_even_character_index': index,
                        'cyclotomic_order': order, 'exact_fourier_identities': p,
                        'exact_gauss_squared_norm': p})
    return records


def interval_subgroup_controls():
    modulus, period, order, index = 377, 42, 84, 8
    logs13 = {pow(2, j, 13): j for j in range(12)}
    logs29 = {pow(2, j, 29): j for j in range(28)}
    assert len(logs13) == 12 and len(logs29) == 28
    subgroup = [pow(4, j, modulus) for j in range(period)]
    assert len(set(subgroup)) == period and pow(4, period, modulus) == 1
    assert len(cyclotomic(order))-1 == 24
    extensions = [[] for _ in range(period)]
    for j13 in range(12):
        for j29 in range(28):
            frequency = (7*j13+3*j29) % period
            extensions[frequency].append((j13, j29))
    assert all(len(group) == index for group in extensions)
    assert all(((0, 0) in group) == (frequency == 0)
               for frequency, group in enumerate(extensions))

    # Exact time Fourier orthogonality, with zeta_84^2 of order 42.
    for delta in range(period):
        orthogonality = [0]*order
        for frequency in range(period):
            orthogonality[2*frequency*delta % order] += 1
        if delta == 0:
            orthogonality[0] -= period
        assert not reduced(orthogonality, order)

    interval_records, averaging_checks, prefix_checks = [], 0, 0
    for low, high in ((1, 80), (97, 211), (280, 376)):
        units = [x for x in range(low, high+1) if gcd(x, modulus) == 1]
        unit_count = len(units)
        assert abs(Fraction(unit_count)-Fraction((high-low+1)*336, modulus)) <= 4
        for c in (3, 5):
            inverse_c = pow(c, -1, modulus)
            selected = [j for j, h in enumerate(subgroup) if low <= c*h % modulus <= high]
            twisted = []
            for frequency, group in enumerate(extensions):
                average_numerator = [0]*order
                for j13, j29 in group:
                    for x in units:
                        relative = x*inverse_c % modulus
                        power = (7*j13*logs13[relative % 13]
                                 +3*j29*logs29[relative % 29]) % order
                        average_numerator[power] += 1
                direct = [0]*order
                for j in selected:
                    direct[2*frequency*j % order] += 1
                assert not reduced(difference(average_numerator, [index*x for x in direct]), order)
                if frequency == 0:
                    # Remove the unique principal whole-group character exactly.
                    average_numerator[0] -= unit_count
                    expected = [index*len(selected)-unit_count]
                    assert not reduced(difference(average_numerator, expected), order)
                twisted.append(direct)
                averaging_checks += 1
            for length in (0, 1, 13, period):
                Fourier_numerator = [0]*order
                for frequency in range(period):
                    indicator = [0]*order
                    for j in range(length):
                        indicator[-2*frequency*j % order] += 1
                    term = cyclic_product(indicator, twisted[frequency])
                    Fourier_numerator = [a+b for a, b in zip(Fourier_numerator, term)]
                count = sum(j < length for j in selected)
                Fourier_numerator[0] -= period*count
                assert not reduced(Fourier_numerator, order)
                prefix_checks += 1
        interval_records.append({'interval': [low, high], 'unit_count': unit_count,
                                 'principal_subgroup_term_numerator': unit_count,
                                 'principal_subgroup_term_denominator': index})
    return {'modulus': modulus, 'unit_group_order': 336, 'subgroup_order': period,
            'extension_count': index, 'cosets_checked': [3, 5],
            'exact_extension_average_checks': averaging_checks,
            'exact_time_orthogonality_checks': period,
            'exact_prefix_fourier_checks': prefix_checks,
            'intervals': interval_records}


def exact_constants():
    cutoff = 2**128
    formal_coefficient = Fraction(16*129*130, 2**32)
    assert Fraction(1, 65)+Fraction(1, 66) < Fraction(1, 4)
    assert formal_coefficient < Fraction(1, 1024)
    memory_coefficient = Fraction(1, 64)-Fraction(1, 1024)-Fraction(2, 195)
    memory_constant = 7+Fraction(9, 64)+7252*2**65
    assert memory_coefficient == Fraction(877, 199680) > Fraction(1, 256)
    assert memory_constant < 2**79
    assert cutoff*memory_coefficient > memory_constant
    density_lower = Fraction(1, 256)-Fraction(265, 256*cutoff)-Fraction(2, 2**32)
    assert density_lower > Fraction(1, 512)
    counting_coefficient = Fraction(1, 32768)-Fraction(4*129*130, 2**32)
    assert counting_coefficient == Fraction(63992, 2**32) > 0
    assert cutoff*counting_coefficient > Fraction(3, 512)
    assert 6661 > 2**12 and 12*13 > 128
    assert 16*2220 > 6661
    assert 6661 % 16 == 5 and pow(6661, 13, 16) == 5
    return {'threshold_power_of_two': 128, 'threshold_modulus_decimal': str(cutoff),
            'formal_memory_cutoff_coefficient': str(formal_coefficient),
            'formal_memory_upper_bound': 'N/1024+3',
            'fixed_gap_cutoff_K': 64, 'gap_mass_upper_bound': '1813*2^65',
            'actual_memory_upper_bound': 'N/1024+7+7252*2^65+2N/195',
            'memory_coefficient_margin': str(memory_coefficient),
            'memory_constant_decimal_fraction': str(memory_constant),
            'unit_density_lower_at_cutoff': str(density_lower),
            'unit_density_bound': 'U/phi(N)>1/512',
            'interval_discrepancy_bound': '4*N^(3/4)*(1+log N)*(2+log N)',
            'counting_coefficient_margin': str(counting_coefficient),
            'general_sufficient_length': 'L>8192*N^(3/4)*(1+log N)*(2+log N)+12',
            'simple_sufficient_length': 'L>=N/16',
            'last_tested_reference_phase': 'P-6',
            'latest_extinction_boundary': 'P-3=J-1'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=ROOT/REPORT)
    args = parser.parse_args()
    gauss = even_primitive_gauss_controls()
    subgroup = interval_subgroup_controls()
    constants = exact_constants()
    sources = ('scripts/validate_odd_pulse_long_orbit_extinction.py',
               'docs/odd-pulse-long-orbit-extinction.md',
               'docs/odd-pulse-character-bound.md', 'results/odd_pulse_character_bound.json',
               'docs/odd-pulse-boundary-contact-constraints.md',
               'results/odd_pulse_boundary_contact_constraints_validation.json',
               'docs/odd-pulse-boundary-contact-review.md',
               'docs/odd-pulse-lifted-memory.md', 'docs/odd-pulse-critical-root-cocycle.md',
               'docs/odd-pulse-root-window.md', 'docs/odd-pulse-family-extinction.md',
               'docs/odd-pulse-memory.md', 'docs/odd-two-critical-reset.md')
    # Bind the current finalized reports without rerunning their producers.
    for name in ('results/odd_pulse_character_bound.json',
                 'results/odd_pulse_boundary_contact_constraints_validation.json'):
        prerequisite = json.loads((ROOT/name).read_text())
        for path, digest in prerequisite['source_sha256'].items():
            assert sha256((ROOT/path).read_bytes()).hexdigest() == digest, path
    result = {
        'status': 'long_orbit_extinction_exact_controls_passed',
        'theorem': {'qualifying_modulus_cutoff': 'N>=2^128',
                    'simple_length_condition': 'L>=N/16',
                    'root_visit_parity': 'either even or odd',
                    'extinction_boundary': 'at most J-1',
                    'odd_root_family_application': 'N=6661^k; k=1 modulo 4; k>=13'},
        'exact_constants': constants, 'primitive_even_character_controls': gauss,
        'interval_subgroup_controls': subgroup,
        'summary': {'primitive_even_characters': len(gauss),
                    'exact_gauss_identities': sum(r['exact_fourier_identities'] for r in gauss),
                    'exact_extension_averages': subgroup['exact_extension_average_checks'],
                    'exact_time_orthogonality_checks': subgroup['exact_time_orthogonality_checks'],
                    'exact_prefix_fourier_checks': subgroup['exact_prefix_fourier_checks']},
        'mathematical_proof_written': True,
        'finite_controls_used_as_unbounded_proof': False,
        'floating_point_arithmetic_used': False,
        'arbitrary_prior_boundary_histories_allowed': True,
        'third_normalized_reset_under_hypotheses_proved': True,
        'fourth_avoiding_prefix_chain_excluded_under_hypotheses': True,
        'all_qualifying_odd_bases_extinction_asserted': False,
        'odd_local_window_unreachability_asserted': False,
        'small_6661_exponents_1_5_9_replayed': False,
        'new_raw_tail_replay_performed': False,
        'large_reference_orbit_enumerated': False,
        'inherited_test_suites_rerun': False,
        'unrestricted_auxiliary_termination_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
    }
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], **result['summary']}))


if __name__ == '__main__':
    main()
