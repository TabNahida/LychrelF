"""Exact controls for the all-even direct-factor classification and index bound."""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.suffix_odd_multipliers import multiplier_coefficients
from scripts.certify_suffix_dyadic_forms import (
    add, coefficients, encode, evaluate_homogeneous, lucas, make_form, mul,
    power, rat, scale, shift,
)

CHECKPOINT = 'results/inverse_checkpoint_verification.json'
CHECKPOINT_SHA = '6dc3a139318a1b4435ace383c72c31e5fd853de2331c6a9cb2e06b928c7bc33c'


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


def scalar(a, q):
    return sum(c*q**i for i, c in enumerate(a))


def field_mul(x, y, D):
    out = [F(0)]*4
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[i ^ j] += a*b*(-15 if i & j & 1 else 1)*(D if i & j & 2 else 1)
    return out


def field_power(x, n, D):
    out = [F(1), F(0), F(0), F(0)]
    for _ in range(n):
        out = field_mul(out, x, D)
    return out


def compose_factor(p, lower, gamma, q):
    ell, delta = p*lower, p*gamma
    polynomial = multiplier_coefficients(p)
    w = scalar(polynomial, q)
    e, o = coefficients(lower)
    A, B = shift(gamma)
    H = add(scale(o, A), scale(e, B))
    M = power([15, 0, 1], lower//2)
    first = add(H, scale(M, -q))
    second = [F(0)]
    for t, coefficient in enumerate(polynomial):
        for i in range(t):
            second = add(second, scale(mul(power(H, t-1-i), power(M, p-t+i)), coefficient*q**i))
    G, _, _ = make_form(ell, delta, w)
    assert mul(first, second) == G
    derivative = scalar([i*c for i, c in enumerate(polynomial)][1:], q)
    Q = derivative/p
    D = 4-15*w*w
    assert D == (4-15*q*q)*Q*Q and D > 0
    eta = [F(0), q/2, 1/(2*Q), F(0)]
    root = field_mul([A/2, -B/2, F(0), F(0)], eta, D)
    A1, B1 = shift(delta)
    target = field_mul([A1/2, -B1/2, F(0), F(0)], [F(0), w/2, F(1, 2), F(0)], D)
    assert field_power(root, p, D) == target
    return {'p': p, 'lower_multiplier': lower, 'lower_shift': gamma,
            'ell': ell, 'delta': delta, 'q': rat(q), 'w': rat(w), 'D': rat(D),
            'G': encode(G), 'first_factor': encode(first), 'second_factor': encode(second),
            'root_coordinates': encode(root), 'target_coordinates': encode(target),
            'derivative_at_q': rat(derivative)}


def integer_bound(row):
    parity, k, p = row['parity'], row['length'], row['multiplier']
    a, j, r = row['root_numerator'], row['root_denominator_exponent'], row['r']
    polynomial = multiplier_coefficients(p)
    cs = [sum(polynomial[t]*2**((p-t)*j)*comb(t, i+1)*a**(t-i-1)
              for t in range(i+1, p+1)) for i in range(p)]
    K0 = max(abs(cs[0]), 1+sum(abs(x) for x in cs[1:]))
    assert cs[0] != 0
    phase = 2*k+(4 if parity == 'odd' else 3)
    controls = []
    for l in range(j+1, j+17):
        J = p*l
        if J < phase or (J-phase) % 2:
            continue
        n = (J-phase)//2
        u, _ = lucas(l)
        H = 2**(l-j)
        X = u-a*H
        Y = sum(c*X**i*H**(p-1-i) for i, c in enumerate(cs))
        UJ, _ = lucas(J)
        C = (-UJ if parity == 'odd' else UJ)+64*r*4**n
        assert C == (-1 if parity == 'odd' else 1)*X*Y and C % 2
        assert abs(cs[0])*H <= K0*abs(C)
        controls.append({'l': l, 'n': n, 'U_l': u, 'H': H, 'X': X, 'Y': Y, 'C_n': C})
    return {**row, 'coefficients_X_ascending': cs, 'K0': K0,
            'integer_center_controls': controls}


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    assert preserved == 968
    old_path = 'results/suffix_odd_multiplier_obstruction.json'
    old = json.loads((ROOT/old_path).read_text())
    seven = [row for row in old['seven_edge_roots'] if not row['split']]
    nine = old['length_nine_nonsplit_quintic_possibilities']
    factors = [compose_factor(3, lower, gamma, F(1, 16))
               for lower in (2, 4, 6) for gamma in (-2, -1, 0, 1, 2)]
    factors += [compose_factor(5, lower, gamma, F(1, 8))
                for lower in (2, 4) for gamma in (-1, 0, 1)]
    # Hensel lifting the even root: each level has precisely one successful lift.
    alpha, lifts = 0, [0]
    for precision in range(2, 65):
        modulus = 2**precision
        choices = [x for x in (alpha, alpha+modulus//2) if (x*x-x+4) % modulus == 0]
        assert len(choices) == 1
        alpha = choices[0]
        lifts.append(alpha)
    assert alpha % 8 == 4
    bound_rows = [integer_bound(row) for row in seven+nine]
    paths = [CHECKPOINT, old_path, 'docs/suffix-even-factor-classification.md',
             'scripts/certify_suffix_even_factors.py', 'lychrelf/suffix_odd_multipliers.py',
             'scripts/certify_suffix_dyadic_forms.py', 'docs/suffix-dyadic-form-irreducibility.md']
    report = {'status': 'all_even_direct_factorizations_reduce_to_rational_odd_roots',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': preserved,
        'polynomials': {str(p): multiplier_coefficients(p) for p in (3, 5, 7, 11)},
        'seven_edge_nonsplit_columns': seven,
        'direct_factor_controls': factors,
        'binary_root_lifts': lifts, 'integer_factor_bounds': bound_rows,
        'all_even_all_shift_redundancy_through_length_eight': True,
        'length_nine_support_or_digit_feasibility_asserted': False,
        'newly_excluded_all_index_forms': 0, 'remaining_unresolved_seven_edge_forms': 204058308,
        'sources_sha256': {path: digest(path) for path in paths}}
    (ROOT/'results/suffix_even_factors.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], 'direct_factor_controls': len(factors),
                      'integer_factor_bounds': len(bound_rows),
                      'integer_center_controls': sum(len(row['integer_center_controls']) for row in bound_rows),
                      'preserved_non_overview_bindings': preserved}))


if __name__ == '__main__':
    main()
