"""Independent binomial, field-norm, and original-row checks of direct forms."""

from fractions import Fraction as F
import gzip
from hashlib import sha256
from itertools import product
import json
from math import comb, gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INPUT = 'results/suffix_dyadic_forms.json'
CHECKPOINT = 'results/padding_checkpoint_verification.json'
CHECKPOINT_SHA = '17d01c35435141e04466e49ebf005b7ece1fbf76a2250e5f73ca05479b352091'


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def preserve(checkpoint):
    bindings = []
    for key in ('current_implementation_sha256', 'auxiliary_sources_sha256',
                'configuration_sha256', 'proof_documents_sha256', 'artifacts_sha256'):
        bindings.extend(checkpoint[key].items())
    for key in ('test_summary', 'repository_audit', 'verification_script', 'previous_checkpoint'):
        bindings.append((checkpoint[key], checkpoint[key+'_sha256']))
    bindings.append((checkpoint['full_test_suite']['log'], checkpoint['full_test_suite']['log_sha256']))
    prior = checkpoint['previous_checkpoint_preservation']
    bindings.append((prior['manifest'], prior['manifest_sha256']))
    assert len(bindings) == 934
    for path, expected in bindings:
        assert digest(path) == expected, path
    return len(bindings)


def rational(pair):
    assert len(pair) == 2 and all(type(x) is int for x in pair)
    assert pair[1] > 0 and gcd(*pair) == 1
    return F(*pair)


def trim(a):
    a = list(map(F, a))
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a


def plus(a, b):
    result = [F(0)]*max(len(a), len(b))
    for row in (a, b):
        for i, x in enumerate(row):
            result[i] += x
    return trim(result)


def scale(a, c):
    return trim([x*c for x in a])


def multiply(a, b):
    return trim([sum(a[i]*b[n-i] for i in range(len(a)) if 0 <= n-i < len(b))
                 for n in range(len(a)+len(b)-1)])


def power(a, n):
    result = [F(1)]
    for _ in range(n):
        result = multiply(result, a)
    return result


def binomial_parts(ell):
    e, o = [F(0)]*(ell+1), [F(0)]*(ell+1)
    for s_power in range(ell+1):
        coefficient = comb(ell, s_power)*(-15)**(s_power//2)
        (o if s_power % 2 else e)[ell-s_power] = F(coefficient)
    return trim(e), trim(o)


def lucas(n):
    u = [0, 1]
    for _ in range(n):
        u.append(u[-1]-4*u[-2])
    return u[n], 2*u[n+1]-u[n]


def shift(delta):
    u, v = lucas(abs(delta))
    return F(v, 2**abs(delta)), F((-1 if delta < 0 else 1)*u, 2**abs(delta))


def field_product(x, y, D):
    """Multiply in basis 1,s,a,s*a, where s^2=-15 and a^2=D."""
    answer = [F(0)]*4
    for i, ci in enumerate(x):
        for j, cj in enumerate(y):
            coefficient = ci*cj
            if i & j & 1:
                coefficient *= -15
            if i & j & 2:
                coefficient *= D
            answer[i ^ j] += coefficient
    return answer


def norm_to_K(x, D):
    conjugate = [c*(-1 if i & 2 else 1) for i, c in enumerate(x)]
    answer = field_product(x, conjugate, D)
    assert answer[2:] == [0, 0]
    return answer[:2]


def direct_form(ell, delta, w):
    e, o = binomial_parts(ell)
    A, B = shift(delta)
    norm_half = power([15, 0, 1], ell//2)
    imaginary = plus(scale(o, A), scale(e, B))
    trace = plus(scale(e, A), scale(o, -15*B))
    g = plus(imaginary, scale(norm_half, -w))
    assert plus(multiply(e, e), scale(multiply(o, o), 15)) == power([15, 0, 1], ell)
    assert plus(multiply(trace, trace), scale(multiply(imaginary, imaginary), 15)) == scale(power([15, 0, 1], ell), 4)
    quotient = scale(plus(imaginary, scale(norm_half, w)), -15)
    assert plus(multiply(trace, trace), scale(power([15, 0, 1], ell), -(4-15*w*w))) == multiply(g, quotient)
    return g, trace, quotient


def original_C(parity, r, n, baselines):
    a, c = baselines[parity][:2]
    sigma = F(2*a+8*c, 15)
    assert sigma.denominator == 1
    d = 4*r-int(sigma)
    values = [a+10*c+16*d, 9*a+26*c+64*d, 49*a+170*c+256*d]
    while len(values) <= n:
        values.append(64*values[-3]+12*values[-2]-3*values[-1])
    return values[n]


def verify_form(row, baselines):
    parity, ell, delta = row['parity'], row['ell'], row['delta']
    assert parity in ('odd', 'even') and ell in (2, 4, 8, 16) and delta in range(-3, 4)
    assert row['length'] == 7 and row['r'] == 1
    L = 4**7
    w = F(4 if parity == 'odd' else -8, L)
    Delta = L*L-(60 if parity == 'odd' else 240)
    D = 4-15*w*w
    assert rational(row['w']) == w and row['Delta'] == Delta and rational(row['D']) == D
    assert Delta > 0 and isqrt(Delta)**2 != Delta and D == F(4*Delta, L*L)
    A, B = shift(delta)
    assert A*A+15*B*B == 4 and A and (bool(B) == bool(delta))
    g, trace, quotient = direct_form(ell, delta, w)
    assert g == list(map(rational, row['G_coefficients_ascending']))
    assert trace == list(map(rational, row['trace_numerator_coefficients']))
    assert quotient == list(map(rational, row['trace_square_remainder_quotient']))
    assert len(g) == ell+1 and g[-1] == B-w != 0
    # Independently construct c by multiplying lambda^(-delta) and zeta.
    inverse_lambda = [A/2, -B/2, F(0), F(0)]
    zeta = [F(0), w/2, F(1, 2), F(0)]
    c = field_product(inverse_lambda, zeta, D)
    assert c == list(map(rational, row['c_coordinates_in_1_s_a_sa']))
    assert norm_to_K(zeta, D) == [-1, 0]
    negative_square = [-x for x in field_product(inverse_lambda, inverse_lambda, D)[:2]]
    assert norm_to_K(c, D) == norm_to_K([-x for x in c], D) == negative_square
    assert negative_square == list(map(rational, row['relative_norm_coordinates_in_1_s']))
    assert inverse_lambda[:2] == list(map(rational, row['relative_norm_negative_square_root_in_K']))
    # The rational nonsquareness underlying -1 not being a square in K.
    assert isqrt(15)**2 != 15
    expected_sources = [m for m in range(1, 9) if ell*m+delta >= 0]
    assert [r['m'] for r in row['direct_center_controls']] == expected_sources
    canonical = 0
    for control in row['direct_center_controls']:
        m, J = control['m'], control['J']
        assert J == ell*m+delta
        u, v = lucas(m)
        assert (control['u'], control['v']) == (u, v)
        assert v*v+15*u*u == 4**(m+1)
        actual = sum(coefficient*u**(ell-i)*v**i for i, coefficient in enumerate(g))
        assert rational(control['G_value']) == actual
        UJ, _ = lucas(J)
        assert actual == F(2)**(ell-delta)*(UJ-w*2**J)
        phase = 18 if parity == 'odd' else 17
        n = (J-phase)//2 if J >= phase and (J-phase) % 2 == 0 else None
        assert control['canonical_index_n'] == n
        if n is None:
            assert control['canonical_C'] is None
        else:
            C = original_C(parity, 1, n, baselines)
            assert control['canonical_C'] == C
            assert actual == (-1 if parity == 'odd' else 1)*F(2)**(ell-delta)*C
            assert C % 2 == 1
            canonical += 1
    return len(expected_sources), canonical


def verify_controls(data, baselines):
    split = data['split_control']
    assert {k: split[k] for k in ('parity', 'length', 'r', 'ell', 'delta', 'w', 'scale')} == {
        'parity': 'odd', 'length': 7, 'r': 1024, 'ell': 4, 'delta': 0, 'w': [1, 4], 'scale': -4}
    g, _, _ = direct_form(4, 0, F(1, 4))
    assert g == list(map(rational, split['G_coefficients']))
    assert split['factors_ascending'] == [[-15, -2, 1], [-15, -30, 1]]
    assert scale(g, -4) == multiply(*split['factors_ascending'])
    assert 4-15*F(1, 4)**2 == F(7, 4)**2
    row = data['nondyadic_nonsplit_control']
    assert {k: row[k] for k in ('parity', 'length', 'r', 'ell', 'delta', 'w', 'q')} == {
        'parity': 'odd', 'length': 7, 'r': 753, 'ell': 6, 'delta': 0,
        'w': [753, 4096], 'q': [1, 16]}
    q, w = F(1, 16), F(753, 4096)
    assert 3*q-15*q**3 == w
    g, _, _ = direct_form(6, 0, w)
    assert g == list(map(rational, row['G_coefficients']))
    first, second = [list(map(rational, p)) for p in row['factors_ascending']]
    assert len(first) == 3 and len(second) == 5 and multiply(first, second) == g
    assert first == [F(-15, 16), F(4), F(-1, 16)]
    assert first[1]**2-4*first[0]*first[2] == rational(row['quadratic_discriminant']) == F(1009, 64)
    assert isqrt(1009)**2 != 1009
    N, H = [15, 0, 1], [0, 4]
    remainder = rational(row['coprime_remainder_coefficient'])
    assert remainder == 3-45*q*q == F(723, 256) != 0
    assert plus(second, scale(multiply(N, N), -remainder)) == scale(multiply(first, plus(H, scale(N, 2*q))), -15)
    # gcd(N,H)=1: the only root of H is zero and N(0)=15.
    assert H == [0, 4] and N[0] == 15
    inherited = row['inherited_forbidden_progression']
    old = json.loads((ROOT/'results/suffix_odd_multiplier_obstruction.json').read_text())
    assert inherited in old['seven_edge_roots'] and inherited['r'] == 753 and inherited['parity'] == 'odd'
    assert inherited['split'] is False and inherited['index_residue'] == 0 and inherited['index_modulus'] == 3
    Delta = 4**14-60*753**2
    assert inherited['discriminant'] == Delta == 1009*482**2
    assert inherited['disposition'] == 'already_forbidden_modulo_three_progression'
    a, c = baselines['odd'][:2]
    d = 4*753-(2*a+8*c)//15
    assert d % 3 == 0
    # Every support value e satisfies d+e=0 modulo15; choosing e=-d
    # gives the same residue modulo three as every member of this column.
    e = -d
    C = [original_C('odd', 753, n, baselines) % 3 for n in range(3)]
    D = [(-2*a-4*c+16*e) % 3, (-18*a-52*c+64*e) % 3, (30*a-84*c+256*e) % 3]
    assert list(map(list, zip(C, D))) == inherited['initial_C_D_residues_mod3']
    assert C[0] == 0 and D[0] == 1
    # The cubic transfer reduces to X_(n+3)=X_n modulo three.
    assert (64 % 3, 12 % 3, -3 % 3) == (1, 0, 0)


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    data = json.loads((ROOT/INPUT).read_text())
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserved
    for path, expected in data['sources_sha256'].items():
        assert digest(path) == expected, path
    support = json.loads(gzip.decompress((ROOT/'results/suffix_seven_support.json.gz').read_bytes()))
    baselines = {row['parity']: row['baseline'] for row in support['batches']}
    assert [row['ell'] for row in data['power_coefficients']] == [2, 4, 8, 16]
    for row in data['power_coefficients']:
        assert binomial_parts(row['ell']) == (row['E'], row['O'])
    assert [row['delta'] for row in data['shift_coordinates']] == list(range(-3, 4))
    for row in data['shift_coordinates']:
        assert shift(row['delta']) == (rational(row['A']), rational(row['B']))
    labels = [(row['parity'], row['ell'], row['delta']) for row in data['nonsplit_forms']]
    assert labels == list(product(('odd', 'even'), (2, 4, 8, 16), range(-3, 4)))
    totals = [0, 0]
    for row in data['nonsplit_forms']:
        totals = [a+b for a, b in zip(totals, verify_form(row, baselines))]
    assert totals == [446, 132]
    norms = data['quadratic_tower_companion_norms']
    assert [r['degree'] for r in norms] == [1, 2, 4, 8, 16]
    for row in norms:
        n = row['degree']
        permutation = [(j+1) % n for j in range(n)]
        assert row['permutation'] == permutation and row['constant_term'] == '-c'
        inversions = sum(permutation[i] > permutation[j] for i in range(n) for j in range(i+1, n))
        determinant_sign = (-1)**inversions
        # Multiplication by t on 1,t,...,t^(n-1) has just this one
        # nonzero determinant term, containing c exactly once.
        assert determinant_sign == (-1)**(n-1)
        assert row['root_norm'] == ('c' if determinant_sign == 1 else '-c')
    verify_controls(data, baselines)
    assert data['theorem'] == {'all_lengths_k_at_least': 2, 'discriminant': 'positive nonsquare',
        'multipliers': 'every power of two at least two', 'shifts': 'every integer',
        'conclusion': 'The direct homogeneous center form is irreducible over Q.',
        'all_even_multipliers_covered': False}
    assert data['newly_excluded_all_index_forms'] == 0 and data['remaining_unresolved_seven_edge_forms'] == 204058308
    assert data['budgets'] == {'new_divisor_scans': 0, 'new_prime_scans': 0, 'new_modular_orbits': 0,
        'new_support_enumeration': False, 'base_1634_trajectory_extended': False,
        'dyadic_multiplier_controls': [2, 4, 8, 16], 'shift_controls': [-3, 3], 'Lucas_source_index_controls': [1, 8]}
    paths = [INPUT, 'scripts/validate_suffix_dyadic_forms.py', *data['sources_sha256']]
    result = {'status': 'direct_dyadic_form_arithmetic_and_norm_tower_independently_verified',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': preserved, 'imports_new_producer_arithmetic': False,
        'method': 'Binomial coefficients, four-coordinate field norms, original canonical cubic recurrence, and exact companion determinant norms.',
        'nonsplit_direct_forms_verified': len(labels),
        'exact_trace_square_recovery_identities_verified': len(labels),
        'simultaneous_c_and_negative_c_norm_obstructions_verified': len(labels),
        'Lucas_evaluation_controls': totals[0], 'canonical_C_controls_from_original_rows': totals[1],
        'tower_companion_norm_controls': len(norms),
        'split_factorization_controls': 1, 'nondyadic_nonsplit_factorization_controls': 1,
        'nondyadic_control_already_forbidden_modulo_three': True,
        'theorem_basis': 'The documented relative-norm induction gives every quadratic tower degree; exact trace recovery and the real root field descend degree ell to Q.',
        'irreducibility_inferred_from_finite_factorization_tests': False,
        'newly_excluded_all_index_forms': 0, 'remaining_unresolved_seven_edge_forms': 204058308,
        'sources_sha256': {path: digest(path) for path in paths}}
    (ROOT/'results/suffix_dyadic_forms_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({key: value for key, value in result.items() if key != 'sources_sha256'}))


if __name__ == '__main__':
    main()
