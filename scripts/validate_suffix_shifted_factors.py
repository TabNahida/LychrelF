"""Independent binomial and formal-identity replay of shifted scalar factors."""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import comb, gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INPUT = 'results/suffix_shifted_factors.json'
CHECKPOINT = 'results/language_checkpoint_verification.json'
CHECKPOINT_SHA = '3187e9591786828b3adb47214accf26c649b581271426515879b8c96f607a444'


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def frozen_bindings(checkpoint):
    pairs = []
    for key in ('current_implementation_sha256', 'auxiliary_sources_sha256',
                'configuration_sha256', 'proof_documents_sha256', 'artifacts_sha256'):
        pairs.extend(checkpoint[key].items())
    for key in ('test_summary', 'repository_audit', 'verification_script', 'previous_checkpoint'):
        pairs.append((checkpoint[key], checkpoint[key+'_sha256']))
    pairs.append((checkpoint['full_test_suite']['log'], checkpoint['full_test_suite']['log_sha256']))
    prior = checkpoint['previous_checkpoint_preservation']
    pairs.append((prior['manifest'], prior['manifest_sha256']))
    assert len(pairs) == 901
    for path, expected in pairs:
        assert digest(path) == expected, path
    return len(pairs)


def read_rat(record):
    assert len(record) == 2 and all(type(x) is int for x in record)
    assert record[1] > 0 and gcd(*record) == 1
    return F(*record)


def trim(p):
    p = list(map(F, p))
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def add(a, b):
    result = [F(0)]*max(len(a), len(b))
    for p in (a, b):
        for i, x in enumerate(p):
            result[i] += x
    return trim(result)


def times(a, b):
    result = [F(0)]*(len(a)+len(b)-1)
    for degree in range(len(result)):
        result[degree] = sum(a[i]*b[degree-i] for i in range(len(a)) if 0 <= degree-i < len(b))
    return trim(result)


def scale(a, c):
    return trim([x*c for x in a])


def power(a, n):
    result = [F(1)]
    for _ in range(n):
        result = times(result, a)
    return result


def monomial_shift(a, n):
    return trim([F(0)]*n+list(a))


def value(a, x):
    return sum(F(c)*x**i for i, c in enumerate(a))


def binomial_polynomials(ell):
    # Expand (x+sqrt(x^2-4))^ell; even/odd powers give trace and
    # divided sine directly, without the producer's Lucas recurrence.
    c, d = [F(0)], [F(0)]
    for i in range(ell+1):
        term = scale(monomial_shift(power([-4, 0, 1], i//2), ell-i),
                     F(comb(ell, i), 2**(ell-1)))
        if i % 2:
            d = add(d, term)
        else:
            c = add(c, term)
    assert times(c, c) == add([4], scale(times([4, 0, -1], times(d, d)), -1))
    a, b = [F(0)], [F(0)]
    for i in range(ell+1):
        # Parity removes the single unused factor of v when present.
        term = scale(monomial_shift(power([4, 0, -15], (ell-i)//2), i),
                     F(comb(ell, i)*(-15)**(i//2), 2**(ell-1)))
        if i % 2:
            b = add(b, term)
        else:
            a = add(a, term)
    result = {'multiplier': ell, 'trace_coordinate_C': c, 'divided_sine_D': d}
    if ell % 2:
        assert add(times([4, 0, -15], times(a, a)), scale(times(b, b), 15)) == [4]
        result.update(sine_polynomial_P=b, trace_over_v_polynomial_Q=a)
    else:
        assert add(times(a, a), scale(times([4, 0, -15], times(b, b)), 15)) == [4]
        result.update(trace_polynomial_H=a, sine_over_v_polynomial_R=b)
    for key, p in result.items():
        if key != 'multiplier':
            assert all(x.denominator == 1 for x in p)
    return result


def lucas_coordinates(index):
    n = abs(index)
    u, next_u = 0, 1
    for _ in range(n):
        u, next_u = next_u, next_u-4*u
    return F(2*next_u-u, 2**n), F((-1 if index < 0 else 1)*u, 2**n)


def universal_identities():
    """Formal polynomial identities in independent A,B,w,y, with no sampling."""
    def constant(c):
        return {(0, 0, 0, 0): c} if c else {}

    def plus(*terms):
        result = {}
        for term in terms:
            for key, c in term.items():
                result[key] = result.get(key, 0)+c
        return {key: c for key, c in result.items() if c}

    def mul(*terms):
        result = constant(1)
        for term in terms:
            following = {}
            for a, ca in result.items():
                for b, cb in term.items():
                    key = tuple(x+y for x, y in zip(a, b))
                    following[key] = following.get(key, 0)+ca*cb
            result = {key: c for key, c in following.items() if c}
        return result

    def sc(term, c):
        return mul(constant(c), term)

    a, b, w, y = [{tuple(int(i == j) for i in range(4)): 1} for j in range(4)]
    a2, b2, w2, y2 = [mul(x, x) for x in (a, b, w, y)]
    residual_norm = plus(a2, sc(b2, 15), constant(-4))
    target_discriminant = plus(constant(4), sc(w2, -15))
    odd = plus(y2, sc(mul(w, a, y), -1), w2, sc(b2, -1))
    even = plus(y2, sc(mul(w, b, y), -15), sc(w2, 15), sc(a2, -1))
    raw_odd = plus(mul(plus(sc(w, 2), sc(mul(a, y), -1)),
                       plus(sc(w, 2), sc(mul(a, y), -1))),
                   sc(mul(b2, plus(constant(4), sc(y2, -15))), -1))
    raw_even = plus(sc(mul(plus(sc(w, 2), sc(mul(b, y), -1)),
                          plus(sc(w, 2), sc(mul(b, y), -1))), 15),
                    sc(mul(a2, plus(constant(4), sc(y2, -1))), -1))
    assert plus(raw_odd, sc(odd, -4)) == mul(residual_norm, y2)
    assert plus(raw_even, sc(even, -4)) == mul(residual_norm, y2)
    odd_disc = plus(mul(w2, a2), sc(w2, -4), sc(b2, 4))
    even_disc = plus(sc(mul(w2, b2), 225), sc(w2, -60), sc(a2, 4))
    assert plus(odd_disc, sc(mul(b2, target_discriminant), -1)) == mul(residual_norm, w2)
    assert plus(even_disc, sc(mul(a2, target_discriminant), -1)) == sc(mul(residual_norm, w2), 15)
    odd_square = mul(plus(sc(y, 2), sc(mul(w, a), -1)), plus(sc(y, 2), sc(mul(w, a), -1)))
    even_square = mul(plus(sc(y, 2), sc(mul(w, b), -15)), plus(sc(y, 2), sc(mul(w, b), -15)))
    assert plus(odd_square, sc(mul(b2, target_discriminant), -1), sc(odd, -4)) == mul(residual_norm, w2)
    assert plus(even_square, sc(mul(a2, target_discriminant), -1), sc(even, -4)) == sc(mul(residual_norm, w2), 15)
    return 6


def replay_eliminant(row, powers):
    ell, delta, coordinate = row['multiplier'], row['shift'], row['coordinate']
    assert ell in powers and coordinate in ('U', 'V')
    a, b = lucas_coordinates(delta)
    p = powers[ell]
    k, r, parity = row['length'], row['r'], row['parity']
    assert k >= 2 and parity in ('odd', 'even')
    L = 4**k
    target = F((4 if parity == 'odd' else -8)*r, L)
    disc = L*L-(60 if parity == 'odd' else 240)*r*r
    assert read_rat(row['target']) == target and row['column_discriminant'] == disc > 0
    assert F(4*disc, L*L) == 4-15*target*target
    split = isqrt(disc)**2 == disc
    assert row['split'] is split
    if coordinate == 'U' and ell % 2:
        f, q = p['sine_polynomial_P'], p['trace_over_v_polynomial_Q']
        linear = add([2*target], scale(f, -a))
        raw = add(times(linear, linear), scale(times([4, 0, -15], times(q, q)), -b*b))
        actual = scale(raw, F(1, 4))
        completed = add(times(add(scale(f, 2), [-target*a]), add(scale(f, 2), [-target*a])),
                        [-b*b*(4-15*target*target)])
        multiplier = b
    else:
        f = p['trace_coordinate_C'] if coordinate == 'V' else p['trace_polynomial_H']
        q = p['divided_sine_D'] if coordinate == 'V' else p['sine_over_v_polynomial_R']
        residual = [4, 0, -1] if coordinate == 'V' else [4, 0, -15]
        linear = add([2*target], scale(f, -b))
        raw = add(scale(times(linear, linear), 15),
                  scale(times(residual, times(q, q)), -a*a*(1 if coordinate == 'V' else 15)))
        actual = scale(raw, F(1, 4))
        completed = add(times(add(scale(f, 2), [-15*target*b]), add(scale(f, 2), [-15*target*b])),
                        [-a*a*(4-15*target*target)])
        multiplier = a
    saved = list(map(read_rat, row['eliminant_coefficients_ascending']))
    assert saved == trim(saved) == actual
    assert completed == scale(actual, 4)
    assert len(actual)-1 == 2*ell and multiplier == read_rat(row['squareclass_multiplier'])
    assert row['even_factor_degree_theorem_applies'] is (bool(multiplier) and not split)
    if row['rational_root_control'] is not None:
        root = read_rat(row['rational_root_control'])
        assert value(actual, root) == 0
        assert split or multiplier == 0
    return 1


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    preserved = frozen_bindings(json.loads((ROOT/CHECKPOINT).read_text()))
    data = json.loads((ROOT/INPUT).read_text())
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserved
    for path, expected in data['sources_sha256'].items():
        assert digest(path) == expected, path
    identities = universal_identities()
    powers = {}
    assert [row['multiplier'] for row in data['power_polynomials']] == list(range(1, 10))
    for row in data['power_polynomials']:
        ell = row['multiplier']
        p = binomial_polynomials(ell)
        assert p == row
        assert len(p['trace_coordinate_C']) == ell+1 and p['trace_coordinate_C'][-1] == 1
        assert len(p['divided_sine_D']) == ell and p['divided_sine_D'][-1] == 1
        powers[ell] = p
    assert [r['shift'] for r in data['shift_coordinates']] == list(range(-4, 5))
    for row in data['shift_coordinates']:
        a, b = lucas_coordinates(row['shift'])
        assert a == read_rat(row['A']) and b == read_rat(row['B'])
        assert a*a+15*b*b == 4 and a != 0 and (b != 0) == (row['shift'] != 0)
    addition_controls = 0
    for ell, p in powers.items():
        for m in range(6):
            v, z = lucas_coordinates(m)
            a = value(p['trace_coordinate_C'], v)
            b = z*value(p['divided_sine_D'], v)
            assert (a, b) == lucas_coordinates(ell*m)
            if ell % 2:
                assert (a, b) == (v*value(p['trace_over_v_polynomial_Q'], z), value(p['sine_polynomial_P'], z))
            else:
                assert (a, b) == (value(p['trace_polynomial_H'], z), v*value(p['sine_over_v_polynomial_R'], z))
            for delta in range(-4, 5):
                A, B = lucas_coordinates(delta)
                assert ((A*a-15*B*b)/2, (A*b+B*a)/2) == lucas_coordinates(ell*m+delta)
                addition_controls += 1
    assert len(data['eliminant_controls']) == 6
    controls = sum(replay_eliminant(row, powers) for row in data['eliminant_controls'])
    assert [row['even_factor_degree_theorem_applies'] for row in data['eliminant_controls']] == [True]*3+[False]*3
    keys = [(r['parity'], r['shift'], r['kind']) for r in data['quadratic_discriminant_controls']]
    assert keys == [(parity, delta, kind) for parity in ('odd', 'even')
                    for delta in range(-4, 5) for kind in ('odd_U', 'even_U_or_V')]
    nonzero_controls = 0
    for row in data['quadratic_discriminant_controls']:
        assert row['length'] == 7 and row['r'] == 1
        w = F(4 if row['parity'] == 'odd' else -8, 4**7)
        a, b = lucas_coordinates(row['shift'])
        if row['kind'] == 'odd_U':
            coefficients, multiplier = [w*w-b*b, -w*a, F(1)], b
        else:
            coefficients, multiplier = [15*w*w-a*a, -15*w*b, F(1)], a
        assert list(map(read_rat, row['coefficients_ascending'])) == coefficients
        disc = coefficients[1]**2-4*coefficients[0]
        assert read_rat(row['discriminant']) == disc == multiplier**2*(4-15*w*w)
        assert row['multiplier_is_zero'] is (multiplier == 0)
        if multiplier:
            nonzero_controls += 1
            assert disc > 0
            assert isqrt(disc.numerator)**2 != disc.numerator or isqrt(disc.denominator)**2 != disc.denominator
    assert nonzero_controls == 34
    old = json.loads((ROOT/'results/suffix_odd_multiplier_obstruction.json').read_text())
    inherited = data['inherited_unshifted_nonsplit_exception']
    assert inherited in old['length_nine_nonsplit_quintic_possibilities']
    assert inherited['parity'] == 'odd' and inherited['r'] == 31810 and inherited['split'] is False
    exception = data['eliminant_controls'][-1]
    assert exception['name'] == 'unshifted_odd_exception' and exception['rational_root_control'] == [1, 8]
    assert value(powers[5]['sine_polynomial_P'], F(1, 8)) == F(15905, 32768)
    assert data['theorem'] == {'all_canonical_lengths_k_at_least': 2, 'all_positive_multipliers': True,
        'all_integer_shifts': True,
        'U_coordinate_exception': 'Odd multiplier and zero shift are outside the even-factor-degree theorem.',
        'V_coordinate_exception': None,
        'nonsplit_conclusion': 'Every irreducible rational factor has even degree; in particular there is no rational linear factor.',
        'all_factorizations_classified': False}
    assert data['newly_excluded_all_index_forms'] == 0
    assert data['remaining_unresolved_seven_edge_forms'] == old['counts']['remaining_unresolved_seven_edge_forms'] == 204058308
    assert data['budgets'] == {'new_divisor_scans': 0, 'new_modular_orbits': 0, 'new_prime_scans': 0,
        'new_support_enumeration': False, 'base_1634_trajectory_extended': False,
        'polynomial_multiplier_controls': [1, 9], 'shift_controls': [-4, 4]}
    paths = [INPUT, 'scripts/validate_suffix_shifted_factors.py', *data['sources_sha256']]
    report = {'status': 'shifted_scalar_factor_obstruction_independently_verified',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': preserved,
        'imports_new_producer_arithmetic': False,
        'method': 'Binomial polynomial coefficients, original Lucas recurrence, direct undivided elimination, and formal multivariate identities.',
        'generic_polynomial_identities_verified': identities,
        'multiplier_polynomial_families_verified': len(powers),
        'positive_and_negative_shift_controls_verified': len(data['shift_coordinates']),
        'exact_normalized_index_addition_controls': addition_controls,
        'undivided_eliminant_controls_verified': controls,
        'quadratic_discriminant_controls_verified': len(data['quadratic_discriminant_controls']),
        'nonzero_nonsplit_quadratic_controls': nonzero_controls,
        'split_rational_root_controls': 2,
        'essential_unshifted_odd_exception_verified': True,
        'theorem_basis': 'The documented norm and completed-square identities embed the original quadratic discriminant field in every covered root field; the tower law gives even irreducible factor degrees.',
        'all_multipliers_and_shifts_proved_by_sampling': False,
        'newly_excluded_all_index_forms': 0, 'remaining_unresolved_seven_edge_forms': 204058308,
        'sources_sha256': {path: digest(path) for path in paths}}
    (ROOT/'results/suffix_shifted_factors_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key: value for key, value in report.items() if key != 'sources_sha256'}))


if __name__ == '__main__':
    main()
