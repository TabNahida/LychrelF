"""Independent binomial expansion, field arithmetic, and canonical-row replay."""

import copy
from fractions import Fraction as F
import gzip
from hashlib import sha256
import json
from math import comb, gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INPUT = 'results/suffix_even_factors.json'
CHECKPOINT = 'results/inverse_checkpoint_verification.json'
CHECKPOINT_SHA = '6dc3a139318a1b4435ace383c72c31e5fd853de2331c6a9cb2e06b928c7bc33c'


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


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
    return trim([(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))])


def scale(a, c):
    return trim([x*c for x in a])


def multiply(a, b):
    return trim([sum(a[i]*b[k-i] for i in range(len(a)) if 0 <= k-i < len(b))
                 for k in range(len(a)+len(b)-1)])


def power(a, n):
    result = [F(1)]
    for _ in range(n):
        result = multiply(result, a)
    return result


def divide(a, b):
    a, b = trim(a), trim(b)
    quotient = [F(0)]*max(1, len(a)-len(b)+1)
    while len(a) >= len(b) and a != [0]:
        degree, coefficient = len(a)-len(b), a[-1]/b[-1]
        quotient[degree] += coefficient
        a = plus(a, [F(0)]*degree+scale(b, -coefficient))
    assert a == [0]
    return trim(quotient)


def evaluate(a, x):
    total = F(0)
    for coefficient in reversed(a):
        total = total*x+coefficient
    return total


def odd_polynomials(p):
    P, Q = [F(0)], [F(0)]
    for i in range(p+1):
        term = [F(0)]*i+scale(power([4, 0, -15], (p-i)//2),
                               F(comb(p, i)*(-15)**(i//2), 2**(p-1)))
        if i % 2:
            P = plus(P, term)
        else:
            Q = plus(Q, term)
    assert plus(multiply([4, 0, -15], multiply(Q, Q)), scale(multiply(P, P), 15)) == [4]
    assert trim([i*c for i, c in enumerate(P)][1:]) == scale(Q, p)
    return P, Q


def lucas(n):
    values = [0, 1]
    while len(values) <= n+1:
        values.append(values[-1]-4*values[-2])
    return values[n], 2*values[n+1]-values[n]


def shifted(delta):
    u, v = lucas(abs(delta))
    return F(v, 2**abs(delta)), F((-1 if delta < 0 else 1)*u, 2**abs(delta))


def direct(ell, delta, w):
    A, B = shifted(delta)
    e, o = [F(0)]*(ell+1), [F(0)]*(ell+1)
    for i in range(ell+1):
        (o if i % 2 else e)[ell-i] = comb(ell, i)*(-15)**(i//2)
    return plus(plus(scale(o, A), scale(e, B)), scale(power([15, 0, 1], ell//2), -w))


def field_product(x, y, D):
    a, b, c, d = x
    e, f, g, h = y
    return [a*e-15*b*f+D*c*g-15*D*d*h,
            a*f+b*e+D*(c*h+d*g),
            a*g+c*e-15*(b*h+d*f),
            a*h+d*e+b*g+c*f]


def check_factor(row):
    p, ell, delta = row['p'], row['ell'], row['delta']
    d, gamma = row['lower_multiplier'], row['lower_shift']
    assert p in (3, 5) and d > 0 and d % 2 == 0 and ell == p*d and delta == p*gamma
    q, w, D = map(rational, (row['q'], row['w'], row['D']))
    P, Q = odd_polynomials(p)
    assert w == evaluate(P, q) and D == 4-15*w*w > 0
    assert isqrt(D.numerator)**2 != D.numerator or isqrt(D.denominator)**2 != D.denominator
    G, first = direct(ell, delta, w), direct(d, gamma, q)
    second = divide(G, first)
    assert G == list(map(rational, row['G']))
    assert first == list(map(rational, row['first_factor']))
    assert second == list(map(rational, row['second_factor']))
    derivative = p*evaluate(Q, q)
    assert derivative == rational(row['derivative_at_q']) != 0
    A, B = shifted(gamma)
    # Four-coordinate multiplication is expanded explicitly, not imported.
    eta = [F(0), q/2, 1/(2*evaluate(Q, q)), F(0)]
    root = field_product([A/2, -B/2, F(0), F(0)], eta, D)
    assert root == list(map(rational, row['root_coordinates']))
    actual = [F(1), F(0), F(0), F(0)]
    for _ in range(p):
        actual = field_product(actual, root, D)
    A, B = shifted(delta)
    target = [15*B*w/4, A*w/4, A/4, -B/4]
    assert actual == target == list(map(rational, row['target_coordinates']))
    return len(G)-1


def original_C(parity, k, r, n, baseline):
    a, c = baseline[parity]
    for _ in range(7, k):
        a, c = -3*a+2*c, -2*a-4*c
    sigma = F(2*a+8*c, 15)
    assert sigma.denominator == 1
    d = 4*r-int(sigma)
    values = [a+10*c+16*d, 9*a+26*c+64*d, 49*a+170*c+256*d]
    while len(values) <= n:
        values.append(64*values[-3]+12*values[-2]-3*values[-1])
    return values[n]


def bound_coefficients(p, a, j):
    P, _ = odd_polynomials(p)
    # Set H=1, divide in A first, then translate the quotient by A=X+a.
    numerator = [P[t]*2**((p-t)*j) for t in range(p+1)]
    numerator[0] -= evaluate(numerator, a)
    in_A = divide(numerator, [-a, 1])
    in_X = [F(0)]
    for t, c in enumerate(in_A):
        in_X = plus(in_X, scale(power([a, 1], t), c))
    assert all(c.denominator == 1 for c in in_X)
    return [int(c) for c in in_X]


def check_bound(row, baseline):
    p, a, j = row['multiplier'], row['root_numerator'], row['root_denominator_exponent']
    cs = bound_coefficients(p, a, j)
    assert cs == row['coefficients_X_ascending'] and cs[0]
    K0 = max(abs(cs[0]), 1+sum(abs(x) for x in cs[1:]))
    assert row['K0'] == K0
    parity, k, r = row['parity'], row['length'], row['r']
    phase = 2*k+(4 if parity == 'odd' else 3)
    expected_l = [l for l in range(j+1, j+17) if p*l >= phase and (p*l-phase) % 2 == 0]
    assert [control['l'] for control in row['integer_center_controls']] == expected_l
    for control in row['integer_center_controls']:
        l, n = control['l'], control['n']
        assert p*l == 2*n+phase and n >= 0 and l > j
        u = lucas(l)[0]
        H, X = 2**(l-j), u-a*2**(l-j)
        Y = sum(c*X**i*H**(p-1-i) for i, c in enumerate(cs))
        C = original_C(parity, k, r, n, baseline)
        assert [control[key] for key in ('U_l', 'H', 'X', 'Y', 'C_n')] == [u, H, X, Y, C]
        assert C == (-1 if parity == 'odd' else 1)*X*Y and C % 2
        assert abs(cs[0])*H <= K0*abs(C)
    # Independent small-integer controls include values unrelated to Lucas orbits.
    trials = 0
    for X in range(-8, 9):
        for H in range(1, 9):
            Y = sum(c*X**i*H**(p-1-i) for i, c in enumerate(cs))
            if X*Y:
                assert abs(cs[0])*H <= K0*abs(X*Y)
                trials += 1
    return len(expected_l), trials


def classify_seven():
    found = []
    for parity, budget in (('odd', 12), ('even', 11)):
        for p in (3, 5, 7, 11):
            P, _ = odd_polynomials(p)
            for j in range(1, budget//p+1):
                limit = isqrt((4*2**(2*j)-1)//15)
                for a in range(-limit, limit+1):
                    if a % 2 == 0:
                        continue
                    w = evaluate(P, F(a, 2**j))
                    r = w*F(4**7, 4 if parity == 'odd' else -8)
                    assert r.denominator == 1
                    r = int(r)
                    discriminant = 4**14-(60 if parity == 'odd' else 240)*r*r
                    assert discriminant > 0
                    if isqrt(discriminant)**2 != discriminant:
                        found.append((parity, p, a, j, r))
    return sorted(found)


def preserve():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    checkpoint = json.loads((ROOT/CHECKPOINT).read_text())
    bindings = []
    for key in ('current_implementation_sha256', 'auxiliary_sources_sha256',
                'configuration_sha256', 'proof_documents_sha256', 'artifacts_sha256'):
        bindings.extend(checkpoint[key].items())
    for key in ('test_summary', 'repository_audit', 'verification_script', 'previous_checkpoint'):
        bindings.append((checkpoint[key], checkpoint[key+'_sha256']))
    bindings.append((checkpoint['full_test_suite']['log'], checkpoint['full_test_suite']['log_sha256']))
    prior = checkpoint['previous_checkpoint_preservation']
    bindings.append((prior['manifest'], prior['manifest_sha256']))
    assert len(bindings) == 968
    for path, expected in bindings:
        assert digest(path) == expected, path
    return len(bindings)


def validate(data):
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == 968
    for path, expected in data['sources_sha256'].items():
        assert digest(path) == expected, path
    assert data['all_even_all_shift_redundancy_through_length_eight']
    assert not data['length_nine_support_or_digit_feasibility_asserted']
    assert data['newly_excluded_all_index_forms'] == 0
    assert data['remaining_unresolved_seven_edge_forms'] == 204058308
    assert set(data['polynomials']) == {'3', '5', '7', '11'}
    for p, coefficients in data['polynomials'].items():
        assert coefficients == odd_polynomials(int(p))[0]
    old = json.loads((ROOT/'results/suffix_odd_multiplier_obstruction.json').read_text())
    seven = data['seven_edge_nonsplit_columns']
    assert seven == [row for row in old['seven_edge_roots'] if not row['split']]
    fields = ('parity', 'multiplier', 'root_numerator', 'root_denominator_exponent', 'r')
    assert sorted(tuple(row[key] for key in fields) for row in seven) == classify_seven()
    assert len(seven) == 10 and all(row['r'] % 3 == 0 and row['multiplier'] == 3 for row in seven)
    factors = data['direct_factor_controls']
    assert len(factors) == 21
    degrees = [check_factor(row) for row in factors]
    alpha = 0
    assert len(data['binary_root_lifts']) == 64
    for precision, value in enumerate(data['binary_root_lifts'], 1):
        assert 0 <= value < 2**precision and value % 2**(precision-1) == alpha
        assert (value*value-value+4) % 2**precision == 0
        alpha = value
    assert alpha % 8 == 4
    support = json.loads(gzip.decompress((ROOT/'results/suffix_seven_support.json.gz').read_bytes()))
    baseline = {batch['parity']: batch['baseline'][:2] for batch in support['batches']}
    bounds = data['integer_factor_bounds']
    inherited = seven+old['length_nine_nonsplit_quintic_possibilities']
    assert len(bounds) == len(inherited) == 14
    control_count = trials = 0
    for row, prior in zip(bounds, inherited):
        assert all(row[key] == value for key, value in prior.items())
        count, small = check_bound(row, baseline)
        control_count += count
        trials += small
        if row['multiplier'] == 5:
            assert row['coefficients_X_ascending'][0] == 7205 and row['K0'] == 16051
    return {'direct_factorizations': len(degrees), 'maximum_control_degree': max(degrees),
            'rational_field_root_powers': len(degrees), 'complete_seven_edge_nonsplit_columns': len(seven),
            'integer_factor_bounds': len(bounds), 'original_canonical_C_controls': control_count,
            'non_Lucas_integer_bound_controls': trials, 'binary_lift_precisions': 64}


def main():
    preserved = preserve()
    data = json.loads((ROOT/INPUT).read_text())
    counts = validate(data)
    mutations = []
    for label in ('direct_factor_coefficient', 'shift_divisibility', 'index_bound_constant'):
        altered = copy.deepcopy(data)
        if label == 'direct_factor_coefficient':
            altered['direct_factor_controls'][0]['first_factor'][0][0] += 1
        elif label == 'shift_divisibility':
            altered['direct_factor_controls'][0]['delta'] += 1
        else:
            altered['integer_factor_bounds'][-1]['K0'] -= 1
        try:
            validate(altered)
        except AssertionError:
            mutations.append(label)
        else:
            raise AssertionError('malformed certificate accepted: '+label)
    report = {'status': 'all_even_factor_reduction_and_bounds_independently_verified',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': preserved, 'imports_producer_arithmetic': False,
        'method': 'Independent binomial expansions, polynomial long division, explicit four-coordinate products, and original canonical cubic rows.',
        **counts, 'rejected_certificate_mutations': mutations,
        'theorem_basis': 'Prime-binomial constant terms, relative norms, the split-2 valuation, Galois descent, and homogeneous integer bounds.',
        'newly_excluded_all_index_forms': 0, 'remaining_unresolved_seven_edge_forms': 204058308,
        'certificate': INPUT, 'certificate_sha256': digest(INPUT),
        'sources_sha256': {'scripts/validate_suffix_even_factors.py': digest('scripts/validate_suffix_even_factors.py')}}
    (ROOT/'results/suffix_even_factors_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
