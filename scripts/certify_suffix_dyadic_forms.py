"""Certify direct homogeneous forms for the dyadic irreducibility theorem."""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKPOINT = 'results/padding_checkpoint_verification.json'
CHECKPOINT_SHA = '17d01c35435141e04466e49ebf005b7ece1fbf76a2250e5f73ca05479b352091'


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


def rat(x):
    x = F(x)
    return [x.numerator, x.denominator]


def trim(a):
    a = list(a)
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a


def add(a, b):
    return trim([(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))])


def scale(a, c):
    return trim([c*x for x in a])


def mul(a, b):
    answer = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            answer[i+j] += x*y
    return trim(answer)


def power(a, n):
    answer = [1]
    for _ in range(n):
        answer = mul(answer, a)
    return answer


def evaluate_homogeneous(a, degree, u, v):
    return sum(c*u**(degree-i)*v**i for i, c in enumerate(a))


def coefficients(ell):
    # Repeated multiplication by z+s in Q[z,s]/(s^2+15).
    e, o = [1], [0]
    for _ in range(ell):
        e, o = add(mul(e, [0, 1]), scale(o, -15)), add(e, mul(o, [0, 1]))
    assert add(mul(e, e), scale(mul(o, o), 15)) == power([15, 0, 1], ell)
    return e, o


def shift(delta):
    a, b = F(1), F(0)
    for _ in range(abs(delta)):
        a, b = (a-15*b)/4, (a+b)/4
    if delta < 0:
        b = -b
    return 2*a, 2*b


def lucas(n):
    assert n >= 0
    u, following = 0, 1
    for _ in range(n):
        u, following = following, following-4*u
    return u, 2*following-u


def make_form(ell, delta, w):
    e, o = coefficients(ell)
    A, B = shift(delta)
    imaginary = add(scale(o, A), scale(e, B))
    trace = add(scale(e, A), scale(o, -15*B))
    norm_half = power([15, 0, 1], ell//2)
    g = add(imaginary, scale(norm_half, -w))
    quotient = scale(add(imaginary, scale(norm_half, w)), -15)
    D = 4-15*w*w
    assert add(mul(trace, trace), scale(mul(norm_half, norm_half), -D)) == mul(g, quotient)
    return g, trace, quotient


def encode(a):
    return [rat(c) for c in a]


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    assert preserved == 934
    ell_values = [2, 4, 8, 16]
    powers = [{'ell': ell, 'E': e, 'O': o} for ell in ell_values for e, o in [coefficients(ell)]]
    shifts = [{'delta': delta, 'A': rat(A), 'B': rat(B)} for delta in range(-3, 4) for A, B in [shift(delta)]]
    rows = []
    for parity in ('odd', 'even'):
        k, r, L = 7, 1, 4**7
        w = F(4 if parity == 'odd' else -8, L)
        Delta = L*L-(60 if parity == 'odd' else 240)
        assert Delta > 0 and isqrt(Delta)**2 != Delta
        D = 4-15*w*w
        for ell in ell_values:
            for delta in range(-3, 4):
                A, B = shift(delta)
                g, trace, quotient = make_form(ell, delta, w)
                assert len(g) == ell+1 and g[-1] == B-w != 0
                # Basis 1,s,sqrt(D),s*sqrt(D); c=lambda^(-delta)*(sqrt(D)+s*w)/2.
                c = [15*B*w/4, A*w/4, A/4, -B/4]
                norm = [-(A*A-15*B*B)/4, A*B/2]
                controls = []
                for m in range(1, 9):
                    J = ell*m+delta
                    if J < 0:
                        continue
                    u, v = lucas(m)
                    UJ, _ = lucas(J)
                    actual = evaluate_homogeneous(g, ell, u, v)
                    assert actual == F(2)**(ell-delta)*(UJ-w*2**J)
                    phase = 2*k+(4 if parity == 'odd' else 3)
                    n = (J-phase)//2 if J >= phase and (J-phase) % 2 == 0 else None
                    C = None
                    if n is not None:
                        C = (-UJ if parity == 'odd' else UJ)+64*r*4**n
                        assert actual == (-1 if parity == 'odd' else 1)*F(2)**(ell-delta)*C
                        assert C % 2 == 1
                    controls.append({'m': m, 'J': J, 'u': u, 'v': v, 'G_value': rat(actual),
                                     'canonical_index_n': n, 'canonical_C': C})
                rows.append({'parity': parity, 'length': k, 'r': r, 'ell': ell, 'delta': delta,
                    'w': rat(w), 'Delta': Delta, 'D': rat(D),
                    'G_coefficients_ascending': encode(g), 'trace_numerator_coefficients': encode(trace),
                    'trace_square_remainder_quotient': encode(quotient),
                    'c_coordinates_in_1_s_a_sa': encode(c), 'relative_norm_coordinates_in_1_s': encode(norm),
                    'relative_norm_negative_square_root_in_K': [rat(A/2), rat(-B/2)],
                    'direct_center_controls': controls})
    # Positive split control: -4G=(z^2-2z-15)(z^2-30z-15).
    split_g, _, _ = make_form(4, 0, F(1, 4))
    split_factors = [[-15, -2, 1], [-15, -30, 1]]
    assert scale(split_g, -4) == mul(*split_factors)
    # Nonsplit multiplier six: the dyadic hypothesis cannot be removed.
    q, w = F(1, 16), F(753, 4096)
    N, H = [15, 0, 1], [0, 4]
    first = add(H, scale(N, -q))
    second = add(scale(mul(N, N), 3), scale(add(add(mul(H, H), scale(mul(H, N), q)), scale(mul(N, N), q*q)), -15))
    six_g, _, _ = make_form(6, 0, w)
    assert mul(first, second) == six_g
    remainder = 3-45*q*q
    assert add(second, scale(mul(N, N), -remainder)) == scale(mul(first, add(H, scale(N, 2*q))), -15)
    old = json.loads((ROOT/'results/suffix_odd_multiplier_obstruction.json').read_text())
    inherited = next(row for row in old['seven_edge_roots'] if row['parity'] == 'odd' and row['r'] == 753)
    assert inherited['disposition'] == 'already_forbidden_modulo_three_progression'
    paths = [CHECKPOINT, 'docs/suffix-dyadic-form-irreducibility.md', 'scripts/certify_suffix_dyadic_forms.py',
             'docs/suffix-split-index-bounds.md', 'docs/suffix-shifted-factor-obstruction.md',
             'results/suffix_shifted_factors.json', 'results/suffix_shifted_factors_validation.json',
             'results/suffix_odd_multiplier_obstruction.json', 'results/suffix_odd_multiplier_obstruction_validation.json',
             'results/suffix_seven_support.json.gz', 'results/suffix_seven_support_validation.json']
    report = {'status': 'direct_dyadic_center_form_irreducibility_certified',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA, 'preserved_non_overview_bindings': preserved,
        'power_coefficients': powers, 'shift_coordinates': shifts, 'nonsplit_forms': rows,
        'split_control': {'parity': 'odd', 'length': 7, 'r': 1024, 'ell': 4, 'delta': 0,
                          'w': [1, 4], 'G_coefficients': encode(split_g), 'scale': -4,
                          'factors_ascending': split_factors},
        'nondyadic_nonsplit_control': {'parity': 'odd', 'length': 7, 'r': 753, 'ell': 6, 'delta': 0,
            'w': rat(w), 'q': rat(q), 'G_coefficients': encode(six_g),
            'factors_ascending': [encode(first), encode(second)],
            'quadratic_discriminant': [1009, 64], 'coprime_remainder_coefficient': rat(remainder),
            'inherited_forbidden_progression': inherited},
        'quadratic_tower_companion_norms': [{'degree': n, 'permutation': [(i+1) % n for i in range(n)],
            'constant_term': '-c', 'root_norm': 'c' if n == 1 else '-c'} for n in (1, 2, 4, 8, 16)],
        'theorem': {'all_lengths_k_at_least': 2, 'discriminant': 'positive nonsquare',
                    'multipliers': 'every power of two at least two', 'shifts': 'every integer',
                    'conclusion': 'The direct homogeneous center form is irreducible over Q.',
                    'all_even_multipliers_covered': False},
        'newly_excluded_all_index_forms': 0, 'remaining_unresolved_seven_edge_forms': 204058308,
        'budgets': {'new_divisor_scans': 0, 'new_prime_scans': 0, 'new_modular_orbits': 0,
                    'new_support_enumeration': False, 'base_1634_trajectory_extended': False,
                    'dyadic_multiplier_controls': ell_values, 'shift_controls': [-3, 3],
                    'Lucas_source_index_controls': [1, 8]},
        'sources_sha256': {path: digest(path) for path in paths}}
    (ROOT/'results/suffix_dyadic_forms.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], 'nonsplit_forms': len(rows),
        'direct_center_controls': sum(len(r['direct_center_controls']) for r in rows),
        'canonical_phase_controls': sum(t['canonical_C'] is not None for r in rows for t in r['direct_center_controls']),
        'preserved_non_overview_bindings': preserved}))


if __name__ == '__main__':
    main()
