"""Independent arithmetic and domain audit of quadratic coefficient orbits.

The audit uses ordinary integer digit reversal, exact Fraction evaluation,
and a separate triangle-inequality certificate for nonpalindromicity. It
never calls the orbit module's private reversal or root-bound helpers.
Random cases are deterministic and use only supported base-power divisors.
"""

import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.coefficient_orbits import explore_coefficient_orbit, reverse_coefficients


SEED = 20261019
BASES = (2, 3, 4, 6, 10, 11, 12, 17, 26, 36)


def polynomial(values):
    return tuple(Fraction(value) for value in values)


def evaluate(values, q):
    a, middle, constant = polynomial(values)
    result = a * q * q + middle * q + constant
    assert result.denominator == 1
    return result.numerator


def reversal(number, base):
    assert isinstance(number, int) and number >= 0
    result = 0
    while number:
        number, digit = divmod(number, base)
        result = base * result + digit
    return result


def scale(values, base, shift):
    a, middle, constant = polynomial(values)
    return (a * base ** (2 * shift), middle * base ** shift, constant)


def assert_least_strict_bound(base, minimum, bound):
    assert base ** minimum > bound
    if minimum:
        assert base ** (minimum - 1) <= bound


def audit_reversal(report):
    base = report['base']
    shift = report['parameter_origin_shift']
    minimum = report['minimum_parameter']
    assert polynomial(report['normalized_coefficients']) == scale(report['input_coefficients'], base, shift)
    assert report['minimum_original_parameter'] == shift + minimum
    assert_least_strict_bound(base, minimum, Fraction(report['derivation']['strict_q_lower_bound']))
    for offset in (0, 1, 3):
        q = base ** (minimum + offset)
        source = evaluate(report['input_coefficients'], base ** shift * q)
        normalized = evaluate(report['normalized_coefficients'], q)
        assert source == normalized and source > 0
        assert reversal(source, base) == evaluate(report['reverse_coefficients'], q)
    return {'exact_integer_reversal_cases': 3}


def audit_root_exclusion(phase, base):
    a = polynomial(phase['coefficients'])
    r = polynomial(phase['reverse_coefficients'])
    difference = tuple(x - y for x, y in zip(a, r))
    exclusion = phase['nonpalindrome']
    assert polynomial(exclusion['difference_coefficients']) == difference
    if not exclusion['verified']:
        assert difference == (0, 0, 0)
        return
    first = next(i for i, value in enumerate(difference) if value)
    degree = 2 - first
    q = base ** exclusion['minimum_parameter']
    # For every Q >= q, divide by Q^degree. The absolute contribution
    # of each lower term decreases, so this strict inequality proves
    # no positive root on the entire reported exclusion domain.
    leading = abs(difference[first]) * q ** degree
    lower = sum(abs(value) * q ** (2 - i)
                for i, value in enumerate(difference) if i > first)
    assert leading > lower
    assert_least_strict_bound(base, exclusion['minimum_parameter'],
                             Fraction(exclusion['root_modulus_upper_bound']))


def audit_orbit(report):
    base = report['base']
    origin = report['parameter_origin_shift']
    minimum = report['minimum_parameter']
    assert report['minimum_original_parameter'] == origin + minimum
    assert report['minimum_original_parameter'] >= report['input_minimum_parameter']
    assert not report['specific_seed_verified'] and not report['seed_prefix_verified']
    events = report['origin_shift_events']
    total = 0
    for event in events:
        assert event['additional_shift'] > 0
        total += event['additional_shift']
        assert event['cumulative_shift'] == total
    assert total == origin
    assert polynomial(report['phases'][0]['coefficients']) == scale(report['input_coefficients'], base, origin)
    required = max(0, report['input_minimum_parameter'] - origin)
    local_cases = 0
    for phase in report['phases']:
        derivation = phase['derivation']
        extra = origin - derivation['parameter_origin_shift']
        assert extra == phase['additional_shift_since_derivation'] >= 0
        assert polynomial(phase['coefficients']) == scale(derivation['input_coefficients'], base, extra)
        assert polynomial(phase['reverse_coefficients']) == scale(derivation['reverse_coefficients'], base, extra)
        source_min = derivation['minimum_parameter']
        raw_bound = Fraction(derivation['strict_q_lower_bound'])
        assert_least_strict_bound(base, source_min, raw_bound)
        translated = max(0, source_min - extra)
        assert translated == phase['reversal_minimum_parameter']
        assert base ** (translated + extra) > raw_bound
        if translated:
            assert base ** (translated - 1 + extra) <= raw_bound
        for offset in (0, 1):
            q = base ** (translated + offset)
            value = evaluate(phase['coefficients'], q)
            assert value > 0
            assert reversal(value, base) == evaluate(phase['reverse_coefficients'], q)
            local_cases += 1
        audit_root_exclusion(phase, base)
        own_min = max(translated, phase['nonpalindrome'].get('minimum_parameter', 0))
        assert own_min == phase['minimum_parameter']
        required = max(required, own_min)
        assert tuple(x + y for x, y in zip(polynomial(phase['coefficients']),
                                          polynomial(phase['reverse_coefficients']))) == polynomial(phase['successor_coefficients'])
    assert required == minimum
    trajectory_edges = 0
    for offset in (0, 1, 3):
        q = base ** (minimum + offset)
        actual = evaluate(report['input_coefficients'], q * base ** origin)
        for phase in report['phases']:
            assert actual == evaluate(phase['coefficients'], q) and actual > 0
            reversed_value = reversal(actual, base)
            assert reversed_value == evaluate(phase['reverse_coefficients'], q)
            if phase['nonpalindrome']['verified']:
                assert actual != reversed_value
            actual += reversed_value
            assert actual == evaluate(phase['successor_coefficients'], q)
            trajectory_edges += 1
        assert actual == evaluate(report['final_coefficients'], q)
        if report['status'] == 'verified_coefficient_family':
            cycle = report['cycle']
            start, finish, growth = cycle['start_step'], cycle['return_step'], cycle['parameter_growth']
            assert growth > 0 and finish == len(report['phases'])
            assert finish - start == cycle['period'] == report['period']
            assert polynomial(report['final_coefficients']) == scale(report['phases'][start]['coefficients'], base, growth)
            shifted_q = q * base ** growth
            assert actual == evaluate(report['phases'][start]['coefficients'], shifted_q)
            # Follow one further complete cycle through ordinary integer
            # reverse-and-add, after traversing the symbolic preperiod.
            for phase in report['phases'][start:finish]:
                assert actual == evaluate(phase['coefficients'], shifted_q)
                reversed_value = reversal(actual, base)
                assert actual != reversed_value
                actual += reversed_value
                assert actual == evaluate(phase['successor_coefficients'], shifted_q)
                trajectory_edges += 1
            assert actual == evaluate(report['phases'][start]['coefficients'], q * base ** (2 * growth))
    if report['status'] != 'verified_coefficient_family':
        assert report['cycle'] is None
    return {'exact_local_reversal_cases': local_cases,
            'exact_trajectory_edges': trajectory_edges,
            'universal_positive_root_exclusions_audited': sum(p['nonpalindrome']['verified'] for p in report['phases']),
            'symbolic_prefix_length': report['cycle']['start_step'] if report['cycle'] else None}


def stored_triple(entries):
    powers = {item['power']: Fraction(item['coefficient']) for item in entries}
    assert set(powers) <= {0, 1, 2}
    return tuple(powers.get(i, Fraction(0)) for i in (2, 1, 0))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path,
                        default=Path('results/coefficient_orbit_independent_validation.json'))
    args = parser.parse_args()
    randomizer = random.Random(SEED)
    one_step = []
    orbit_cases = []
    for index in range(60):
        base = BASES[index % len(BASES)]
        a = Fraction(randomizer.randint(1, 3 * base), base ** randomizer.randrange(4))
        middle = Fraction(randomizer.randint(-base ** 2, base ** 2), base ** randomizer.randrange(4))
        constant = randomizer.randint(-base ** 2, base ** 2)
        coefficients = (a, middle, constant)
        report = reverse_coefficients(base, coefficients)
        one_step.append({'case': index, 'report': report, 'audit': audit_reversal(report)})
        if index < 40:
            min_k = randomizer.randrange(13)
            report = explore_coefficient_orbit(base, coefficients, max_steps=8, min_k=min_k)
            orbit_cases.append({'case': f'random-{index}', 'report': report, 'audit': audit_orbit(report)})
    controls = [
        ('two-origin-shifts-and-prefix', 2, (1, -5, 1), 12, 0),
        ('caller-bound-after-shifts', 2, (1, -5, 1), 12, 17),
        ('fractional-closed-family', 4, (Fraction(5, 4), Fraction(-5, 4), 0), 8, 0),
        ('future-identical-palindrome', 10, (1, 0, 12345), 6, 0),
        ('finite-prefix-not-certificate', 2, (24, -6, 0), 1, 0),
        ('composite-base-denominators', 6, (Fraction(1, 8), Fraction(1, 18), -1), 5, 4),
    ]
    for exponent in range(1, 7):
        base = 2 ** exponent
        controls.append((f'power-of-two-{base}', base,
                         ((base + 1) * base ** 3, -(base + 1) * base, 0), 20, 2))
    for name, base, coefficients, steps, min_k in controls:
        report = explore_coefficient_orbit(base, coefficients, max_steps=steps, min_k=min_k)
        orbit_cases.append({'case': name, 'report': report, 'audit': audit_orbit(report)})
    reference = json.loads((Path(__file__).resolve().parents[1] / 'results/known_examples.json').read_text())
    stored_identity_checks = 0
    for example in reference['known_examples']:
        base = example['base']
        if base not in (11, 17, 26):
            continue
        expected = example['certificate']['phase_checks']
        report = explore_coefficient_orbit(base, stored_triple(expected[0]['polynomial']), max_steps=8)
        assert report['status'] == 'verified_coefficient_family'
        assert report['cycle']['start_step'] == 0 and report['period'] == len(expected)
        for actual, wanted in zip(report['phases'], expected):
            assert polynomial(actual['coefficients']) == scale(stored_triple(wanted['polynomial']), base, report['parameter_origin_shift'])
            assert polynomial(actual['reverse_coefficients']) == scale(stored_triple(wanted['reverse_polynomial']), base, report['parameter_origin_shift'])
            stored_identity_checks += 2
        orbit_cases.append({'case': f'stored-reference-{base}', 'report': report, 'audit': audit_orbit(report)})
    summary = {
        'status': 'independent_exact_arithmetic_and_domain_audit_passed',
        'deterministic_random_seed': SEED,
        'random_one_step_inputs': len(one_step),
        'orbit_reports_audited': len(orbit_cases),
        'random_orbit_inputs': 40,
        'orbit_status_counts': dict(Counter(row['report']['status'] for row in orbit_cases)),
        'stored_reference_coefficient_identities_checked': stored_identity_checks,
        'one_step_integer_cases': sum(row['audit']['exact_integer_reversal_cases'] for row in one_step),
        'local_reversal_boundary_cases': sum(row['audit']['exact_local_reversal_cases'] for row in orbit_cases),
        'integer_trajectory_edges_checked': sum(row['audit']['exact_trajectory_edges'] for row in orbit_cases),
        'universal_positive_root_exclusions_audited': sum(row['audit']['universal_positive_root_exclusions_audited'] for row in orbit_cases),
        'mathematical_issues_found': [],
        'scope': 'independent audit of documented bounds, shifts, coefficient identities and finite arithmetic; no new Lychrel construction claimed',
        'proof_documents': ['docs/coefficient-orbit-method.md', 'docs/two-front-dynamics.md'],
    }
    result = {**summary, 'one_step_cases': one_step, 'orbit_cases': orbit_cases}
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(summary))


if __name__ == '__main__':
    main()
