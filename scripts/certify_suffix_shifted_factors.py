"""Exact certificates for shifted Lucas scalar factor obstructions."""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKPOINT = 'results/language_checkpoint_verification.json'
CHECKPOINT_SHA = '3187e9591786828b3adb47214accf26c649b581271426515879b8c96f607a444'
OUTPUT = 'results/suffix_shifted_factors.json'


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def preserve(obj):
    if isinstance(obj, list):
        return sum(map(preserve, obj))
    if not isinstance(obj, dict):
        return 0
    count = 0
    for key, value in obj.items():
        if key == 'overview_documents_sha256':
            continue
        if key.endswith('_sha256') and isinstance(value, dict):
            for path, expected in value.items():
                assert digest(path) == expected, path
                count += 1
        elif key.endswith('_sha256') and isinstance(value, str) and key[:-7] in obj:
            assert digest(obj[key[:-7]]) == value, obj[key[:-7]]
            count += 1
        elif isinstance(value, (dict, list)):
            count += preserve(value)
    return count


def trim(p):
    p = list(p)
    while len(p) > 1 and not p[-1]:
        p.pop()
    return p


def add(a, b):
    return trim([(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))])


def scale(a, s):
    return trim([s*x for x in a])


def mul(a, b):
    result = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    return trim(result)


def compose(a, b):
    result = [0]
    for x in reversed(a):
        result = add(mul(result, b), [x])
    return result


def evaluate(a, x):
    result = F(0)
    for y in reversed(a):
        result = result*x+y
    return result


def rat(x):
    x = F(x)
    return [x.numerator, x.denominator]


def encoded(p):
    return [rat(x) for x in p]


def power_polynomials(ell):
    """Trace C_ell(x) and divided sine D_ell(x), by Lucas recurrence."""
    previous_c, current_c = [2], [0, 1]
    previous_d, current_d = [0], [1]
    for _ in range(1, ell):
        previous_c, current_c = current_c, add(mul([0, 1], current_c), scale(previous_c, -1))
        previous_d, current_d = current_d, add(mul([0, 1], current_d), scale(previous_d, -1))
    assert add(mul(current_c, current_c), mul([4, 0, -1], mul(current_d, current_d))) == [4]
    if ell % 2:
        # C_ell(v)=v*Q_ell(z), z*D_ell(v)=P_ell(z), v^2=4-15z^2.
        p = mul([0, 1], compose(current_d[::2], [4, 0, -15]))
        q = compose(current_c[1::2], [4, 0, -15])
        assert add(mul([4, 0, -15], mul(q, q)), scale(mul(p, p), 15)) == [4]
        forms = {'sine_polynomial_P': p, 'trace_over_v_polynomial_Q': q}
    else:
        # C_ell(v)=H_ell(z), z*D_ell(v)=v*R_ell(z).
        h = compose(current_c[::2], [4, 0, -15])
        r = mul([0, 1], compose(current_d[1::2], [4, 0, -15]))
        assert add(mul(h, h), scale(mul([4, 0, -15], mul(r, r)), 15)) == [4]
        forms = {'trace_polynomial_H': h, 'sine_over_v_polynomial_R': r}
    return {'multiplier': ell, 'trace_coordinate_C': current_c,
            'divided_sine_D': current_d, **forms}


def shift_coordinates(delta):
    # lambda=(1+sqrt(-15))/4; its two coordinates are A/2 and B/2.
    a, b = F(1), F(0)
    for _ in range(abs(delta)):
        a, b = (a-15*b)/4, (a+b)/4
    if delta < 0:
        b = -b
    a, b = 2*a, 2*b
    assert a*a+15*b*b == 4 and a != 0 and (b != 0) == (delta != 0)
    return a, b


def eliminant(ell, delta, target, coordinate):
    a, b = shift_coordinates(delta)
    polynomials = power_polynomials(ell)
    if coordinate == 'U' and ell % 2:
        f = polynomials['sine_polynomial_P']
        answer = add(add(mul(f, f), scale(f, -target*a)), [target*target-b*b])
        direct = add(mul(add([2*target], scale(f, -a)), add([2*target], scale(f, -a))),
                     scale(mul([4, 0, -15], mul(polynomials['trace_over_v_polynomial_Q'],
                                               polynomials['trace_over_v_polynomial_Q'])), -b*b))
        assert direct == scale(answer, 4)
        multiplier = b
    else:
        f = polynomials['trace_coordinate_C'] if coordinate == 'V' else polynomials['trace_polynomial_H']
        answer = add(add(mul(f, f), scale(f, -15*target*b)), [15*target*target-a*a])
        if coordinate == 'V':
            complement = mul([4, 0, -1], mul(polynomials['divided_sine_D'], polynomials['divided_sine_D']))
        else:
            complement = scale(mul([4, 0, -15], mul(polynomials['sine_over_v_polynomial_R'],
                                                    polynomials['sine_over_v_polynomial_R'])), 15)
        direct = add(scale(mul(add([2*target], scale(f, -b)), add([2*target], scale(f, -b))), 15),
                     scale(complement, -a*a))
        assert direct == scale(answer, 4)
        multiplier = a
    return answer, multiplier


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    assert preserved == 901
    powers = [power_polynomials(ell) for ell in range(1, 10)]
    shifts = [{'shift': d, 'A': rat(a), 'B': rat(b)}
              for d in range(-4, 5) for a, b in [shift_coordinates(d)]]
    cases = [
        ('shifted_nonsplit_odd_cubic', 'odd', 7, 1, 3, 1, 'U', None),
        ('unshifted_nonsplit_even_doubling', 'even', 7, 1, 2, 0, 'U', None),
        ('nonsplit_companion_cubic', 'odd', 7, 1, 3, 0, 'V', None),
        ('shifted_split_cubic_control', 'odd', 7, -1792, 3, 1, 'U', F(1, 2)),
        ('unshifted_split_doubling_control', 'even', 7, 896, 2, 0, 'U', F(1, 4)),
        ('unshifted_odd_exception', 'odd', 9, 31810, 5, 0, 'U', F(1, 8)),
    ]
    controls = []
    for name, parity, k, r, ell, delta, coordinate, root in cases:
        L = 4**k
        target = F((4 if parity == 'odd' else -8)*r, L)
        discriminant = L*L-(60 if parity == 'odd' else 240)*r*r
        assert discriminant > 0 and F(4*discriminant, L*L) == 4-15*target*target
        poly, multiplier = eliminant(ell, delta, target, coordinate)
        split = isqrt(discriminant)**2 == discriminant
        if root is not None:
            assert evaluate(poly, root) == 0
        assert split or root is None or multiplier == 0
        controls.append({'name': name, 'parity': parity, 'length': k, 'r': r,
            'multiplier': ell, 'shift': delta, 'coordinate': coordinate,
            'target': rat(target), 'column_discriminant': discriminant, 'split': split,
            'eliminant_coefficients_ascending': encoded(poly),
            'squareclass_multiplier': rat(multiplier),
            'rational_root_control': None if root is None else rat(root),
            'even_factor_degree_theorem_applies': bool(multiplier) and not split})
    # At nonsplit discriminants, each generic quadratic has a nonzero square
    # multiplier of the same discriminant. No factor search is required.
    quadratic_controls = []
    for k, r, parity in ((7, 1, 'odd'), (7, 1, 'even')):
        target = F((4 if parity == 'odd' else -8)*r, 4**k)
        for delta in range(-4, 5):
            a, b = shift_coordinates(delta)
            for kind in ('odd_U', 'even_U_or_V'):
                coefficients = ([target*target-b*b, -target*a, F(1)] if kind == 'odd_U'
                                else [15*target*target-a*a, -15*target*b, F(1)])
                multiplier = b if kind == 'odd_U' else a
                disc = coefficients[1]**2-4*coefficients[0]
                assert disc == multiplier*multiplier*(4-15*target*target)
                quadratic_controls.append({'parity': parity, 'length': k, 'r': r, 'shift': delta,
                    'kind': kind, 'coefficients_ascending': encoded(coefficients),
                    'discriminant': rat(disc), 'multiplier_is_zero': not bool(multiplier)})
    old = json.loads((ROOT/'results/suffix_odd_multiplier_obstruction.json').read_text())
    exception = next(row for row in old['length_nine_nonsplit_quintic_possibilities']
                     if row['parity'] == 'odd' and row['r'] == 31810)
    assert exception['root_numerator'] == 1 and exception['root_denominator_exponent'] == 3
    assert old['counts']['remaining_unresolved_seven_edge_forms'] == 204058308
    paths = [CHECKPOINT, 'docs/suffix-shifted-factor-obstruction.md',
             'scripts/certify_suffix_shifted_factors.py',
             'docs/suffix-split-index-bounds.md', 'docs/suffix-odd-multiplier-obstruction.md',
             'results/suffix_seven_split_columns.json', 'results/suffix_seven_split_columns_validation.json',
             'results/suffix_odd_multiplier_obstruction.json', 'results/suffix_odd_multiplier_obstruction_validation.json']
    report = {'status': 'all_shift_and_multiplier_scalar_factor_obstruction',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': preserved,
        'power_polynomials': powers, 'shift_coordinates': shifts,
        'eliminant_controls': controls, 'quadratic_discriminant_controls': quadratic_controls,
        'inherited_unshifted_nonsplit_exception': exception,
        'theorem': {'all_canonical_lengths_k_at_least': 2, 'all_positive_multipliers': True,
            'all_integer_shifts': True,
            'U_coordinate_exception': 'Odd multiplier and zero shift are outside the even-factor-degree theorem.',
            'V_coordinate_exception': None,
            'nonsplit_conclusion': 'Every irreducible rational factor has even degree; in particular there is no rational linear factor.',
            'all_factorizations_classified': False},
        'newly_excluded_all_index_forms': 0, 'remaining_unresolved_seven_edge_forms': 204058308,
        'budgets': {'new_divisor_scans': 0, 'new_modular_orbits': 0, 'new_prime_scans': 0,
                    'new_support_enumeration': False, 'base_1634_trajectory_extended': False,
                    'polynomial_multiplier_controls': [1, 9], 'shift_controls': [-4, 4]},
        'sources_sha256': {path: digest(path) for path in paths}}
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], 'eliminant_controls': len(controls),
                      'quadratic_discriminant_controls': len(quadratic_controls),
                      'preserved_non_overview_bindings': preserved}))


if __name__ == '__main__':
    main()
