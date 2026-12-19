"""Produce a finite algebraic certificate excluding every positive joint diagonal."""

from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = 'results/joint_core_insertions.json'
CONTROL = 64
RECURRENCE = [-11, -36, -2816, -65536]
FACTOR_K = {3: 1, 5: 1, 7: 3, 11: 1, 13: 1, 19: 2, 419: 2, 195161: 1, 18016391: 2}
TRANSFER = [[16, 0, 0, 0, 0, 0], [0, -28, 4, 0, 0, 0], [0, -64, 0, 0, 0, 0],
            [0, 0, 0, 49, -14, 1], [0, 0, 0, 112, -16, 0], [0, 0, 0, 256, 0, 0]]


def trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def add(a, b):
    out = [0]*max(len(a), len(b))
    for row in (a, b):
        for i, x in enumerate(row):
            out[i] += x
    return trim(out)


def scale(k, a):
    return trim([k*x for x in a])


def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return trim(out)


def divide(a, b):
    a, b = list(map(Fraction, a)), list(map(Fraction, b))
    q = [Fraction(0)]*max(1, len(a)-len(b)+1)
    while a != [0] and len(a) >= len(b):
        k, coefficient = len(a)-len(b), a[-1]/b[-1]
        q[k] = coefficient
        for i, x in enumerate(b):
            a[i+k] -= coefficient*x
        trim(a)
    return trim(q), a


def bezout(f, g):
    r0, r1 = list(map(Fraction, f)), list(map(Fraction, g))
    a0, a1, b0, b1 = [Fraction(1)], [Fraction(0)], [Fraction(0)], [Fraction(1)]
    while r1 != [0]:
        q, r2 = divide(r0, r1)
        r0, r1 = r1, r2
        a0, a1 = a1, add(a0, scale(-1, mul(q, a1)))
        b0, b1 = b1, add(b0, scale(-1, mul(q, b1)))
    assert len(r0) == 1
    a, b = scale(1/r0[0], a0), scale(1/r0[0], b0)
    k = lcm(*(x.denominator for x in a+b))
    a, b = [int(k*x) for x in a], [int(k*x) for x in b]
    assert add(mul(a, f), mul(b, g)) == [k]
    return a, b, k


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, column)) for column in zip(*b)] for row in a]


def orbit(initial, p):
    state = start = tuple(x % p for x in initial)
    states = []
    for _ in range(1000000):
        states.append(list(state))
        state = (*state[1:], sum(c*x for c, x in zip(RECURRENCE, state[::-1])) % p)
        if state == start:
            break
    else:
        raise AssertionError('orbit discovery cap reached')
    assert len(states) == len(set(map(tuple, states)))
    return {'modulus': p, 'period': len(states), 'states': states, 'closing_state': list(state)}


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p)+1))


def main():
    old = json.loads((ROOT/SOURCE).read_text())
    for name, expected in old['sources_sha256'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    forms = old['general_reduction']['m0_m1_coefficient_forms']
    rows = []
    for j in (0, 1):
        c0, c1 = forms[0][j], forms[1][j]
        rows.append([0, c1[0], c0[0], c1[1], c1[2]+c0[1], c0[2]])
    c, d = rows
    u, v = [c[2], c[4]+7*c[5]], [c[0]+c[5], c[1], c[3]-16*c[5]]
    w, z = [d[2], d[4]+7*d[5]], [d[0]+d[5], d[1], d[3]-16*d[5]]
    rawf = add(mul(w, v), scale(-1, mul(u, z)))
    rawg = add(add(mul(v, v), scale(7, mul([0, 1], mul(v, u)))),
               add(scale(16, mul([0, 0, 1], mul(u, u))), scale(-1, mul(u, u))))
    assert all(x % 256 == 0 for x in rawf) and all(x % 3 == 0 for x in rawg)
    f, g = [x//256 for x in rawf], [x//3 for x in rawg]
    a, b, k = bezout(f, g)
    factored, divisors = 1, [1]
    for p, e in FACTOR_K.items():
        assert prime(p)
        factored *= p**e
        if p != 3:
            divisors = [x*p**j for x in divisors for j in range(e+1)]
    assert factored == k
    targets = sorted(x for t in divisors for x in (-t, t) if x % 8 == 5)
    controls, s, aa, bb = [], 1, 0, 1
    for n in range(CONTROL+1):
        vector = [s*s, s*aa, s*bb, aa*aa, aa*bb, bb*bb]
        pair = [sum(x*y for x, y in zip(row, vector)) for row in rows]
        assert bb*bb-7*aa*bb+16*aa*aa == s*s
        assert pair[0] % 8 == 5
        assert not n or pair[1] % pair[0]
        controls.append({'n': n, 'S_a_b': [s, aa, bb], 'pair': pair})
        s, aa, bb = 4*s, bb-7*aa, -16*aa
    initial = [row['pair'][0] for row in controls[:4]]
    remaining, orbits, scanned = set(targets), [], []
    for p in range(3, 500):
        if not prime(p):
            continue
        saved = orbit(initial, p)
        scanned.append({'modulus': p, 'period': saved['period']})
        residues = {row[0] for row in saved['states']}
        after = {x for x in remaining if x % p in residues}
        if after != remaining:
            saved['eliminated_targets'] = sorted(remaining-after)
            saved['remaining_targets'] = sorted(after)
            orbits.append(saved)
            remaining = after
        if remaining == {-11}:
            break
    assert remaining == {-11}
    t3 = mm(mm(TRANSFER, TRANSFER), TRANSFER)
    lift = [[(t3[i][j]-int(i == j))//3 for j in range(6)] for i in range(6)]
    assert all(t3[i][j] == int(i == j)+3*lift[i][j] for i in range(6) for j in range(6))
    vector0 = [1, 0, 1, 0, 0, 1]
    derivative = sum(c[i]*lift[i][j]*vector0[j] for i in range(6) for j in range(6))
    assert derivative % 3 == 1
    sources = [SOURCE, 'results/new_core_excursions.json', 'results/joint_core_insertions_validation.json',
               'docs/joint-core-diagonals.md', 'scripts/joint_core_diagonals.py']
    result = {
        'status': 'all_positive_joint_diagonal_indices_excluded',
        'scope': 'Only n=m is classified here; the off-diagonal quadrant remains unresolved.',
        'normalization': 'R(n,n,b)=(C[n,n]*b+D[n,n])/(262144*16**n)',
        'seed_rectangle': old['seed_rectangle_n0_to2_m0_to1'],
        'm0_m1_forms': forms, 'quadratic_coordinate_order': ['S^2', 'S*a', 'S*b', 'a^2', 'a*b', 'b^2'],
        'diagonal_coefficient_rows': rows, 'quadratic_transfer': TRANSFER, 'initial_vector': vector0,
        'diagonal_recurrence_newest_first': RECURRENCE,
        'initial_diagonal_pairs': [row['pair'] for row in controls[:4]],
        'elimination': {'u': u, 'v': v, 'w': w, 'z': z, 'raw_F': rawf, 'raw_G': rawg,
                        'F_divisor': 256, 'G_divisor': 3, 'f': f, 'g': g,
                        'bezout_A': a, 'bezout_B': b, 'bezout_K': k,
                        'K_factorization': FACTOR_K, 'necessary_divisor_bound': k//3,
                        'necessary_targets': targets},
        'complete_excluding_orbits': orbits, 'remaining_target': -11,
        'three_adic_lift': {'prime': 3, 'power': 3, 'matrix_B': lift,
                           'projected_derivative': derivative,
                           'C_modulo_3_by_n_residue': [1, 0, 2],
                           'D_modulo_3_by_n_residue': [0, 1, 2],
                           'valuation_identity': 'v_3(C[n,n]+11)=v_3(n) for every n>0'},
        'unique_diagonal_integer_center': {'n': 0, 'm': 0, 'base': 52866},
        'bounded_controls': {'maximum_index': CONTROL, 'rows': controls},
        'budgets': {'discovery_prime_upper_bound_exclusive': 500, 'orbit_transition_cap_per_modulus': 1000000,
                    'actual_scanned_primes_and_periods': scanned,
                    'raw_resultant_route': {'signed_targets': 3240, 'last_used_prime': 83,
                        'resultant': -1811701450800944970660149279137110460137596343769442987210311100006400000},
                    'larger_joint_rectangle_run': False, 'base_1634_trajectory_extended': False},
        'all_joint_pairs_classified': False,
        'sources_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources}}
    (ROOT/'results/joint_core_diagonals.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'necessary_targets': len(targets),
                      'complete_orbits': len(orbits), 'complete_states': sum(x['period'] for x in orbits),
                      'last_prime': orbits[-1]['modulus'], 'remaining_target': -11}))


if __name__ == '__main__':
    main()
