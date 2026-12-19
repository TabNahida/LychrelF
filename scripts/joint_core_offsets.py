"""Certify arbitrary fixed-offset reduction and four infinite offset exclusions."""

from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = 'results/joint_core_insertions.json'
CHECKPOINT = 'results/nondegeneracy_checkpoint_verification.json'
RECURRENCE = [-11, -36, -2816, -65536]
BASIS = [[4, 0, 0], [0, -7, 1], [0, -16, 0]]
TERMINAL = [[0, 1], [-16, -7]]
TRANSFER = [[16, 0, 0, 0, 0, 0], [0, -28, 4, 0, 0, 0], [0, -64, 0, 0, 0, 0],
            [0, 0, 0, 49, -14, 1], [0, 0, 0, 112, -16, 0], [0, 0, 0, 256, 0, 0]]
FACTORS = {
    ('terminal', 1): {2: 1, 5: 1, 41: 2, 241: 2, 1777: 2, 840353: 1, 5075669933: 2},
    ('terminal', 2): {5: 3, 7: 1, 11: 4, 1823: 2, 6691: 2, 62401: 1, 106639459: 2},
    ('early', 1): {5: 1, 7: 2, 1297: 2, 1733: 2, 5527: 2, 1431071: 2, 432918391: 1},
    ('early', 2): {5: 2, 7: 1, 227: 1, 1949: 1, 2909: 1, 11317: 2, 840841: 2, 177158119: 2}}


def trim(a):
    while len(a) > 1 and not a[-1]:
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


def next_forms(forms, direction):
    if direction == 'terminal':
        return [forms[1], [[-7*y-16*x for x, y in zip(forms[0][j], forms[1][j])] for j in (0, 1)]]
    assert direction == 'early'
    return [mm(pair, BASIS) for pair in forms]


def coefficient_rows(forms):
    return [[0, forms[1][j][0], forms[0][j][0], forms[1][j][1],
             forms[1][j][2]+forms[0][j][1], forms[0][j][2]] for j in (0, 1)]


def eliminate(rows):
    c, d = rows
    u, v = [c[2], c[4]+7*c[5]], [c[0]+c[5], c[1], c[3]-16*c[5]]
    w, z = [d[2], d[4]+7*d[5]], [d[0]+d[5], d[1], d[3]-16*d[5]]
    f = add(mul(w, v), scale(-1, mul(u, z)))
    g = add(add(mul(v, v), scale(7, mul([0, 1], mul(v, u)))),
            add(scale(16, mul([0, 0, 1], mul(u, u))), scale(-1, mul(u, u))))
    return {'u': u, 'v': v, 'w': w, 'z': z, 'raw_F': f, 'raw_G': g}


def resultant(f, g):
    m, n = len(f)-1, len(g)-1
    a = [[0]*i+f[::-1]+[0]*(n-1-i) for i in range(n)]
    a += [[0]*i+g[::-1]+[0]*(m-1-i) for i in range(m)]
    sign, old = 1, 1
    for k in range(len(a)-1):
        if not a[k][k]:
            i = next((i for i in range(k+1, len(a)) if a[i][k]), None)
            if i is None:
                return 0
            a[k], a[i] = a[i], a[k]
            sign *= -1
        pivot = a[k][k]
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                value = a[i][j]*pivot-a[i][k]*a[k][j]
                assert value % old == 0
                a[i][j] = value//old
        for i in range(k+1, len(a)):
            a[i][k] = 0
        old = pivot
    return sign*a[-1][-1]


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p)+1))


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


def modular_offset_cycle(initial_forms, direction, p):
    forms = initial_forms
    records = []
    def residue(ff):
        return [[[x % p for x in row] for row in pair] for pair in ff]
    start = residue(forms)
    for h in range(100000):
        current = residue(forms)
        e = eliminate(coefficient_rows(current))
        f, g = [x % p for x in e['raw_F']], [x % p for x in e['raw_G']]
        assert len(f) == 4 and len(g) == 5
        det = resultant(f, g) % p
        records.append({'h_residue': h, 'forms_modulo_p': current,
                        'F_modulo_p': f, 'G_modulo_p': g, 'resultant_modulo_p': det})
        forms = next_forms(current, direction)
        if residue(forms) == start:
            break
    else:
        raise AssertionError('offset period cap reached')
    return {'direction': direction, 'modulus': p, 'period': len(records), 'records': records,
            'closing_forms': residue(forms)}


def main():
    source = json.loads((ROOT/SOURCE).read_text())
    forms = source['general_reduction']['m0_m1_coefficient_forms']
    mod17 = [modular_offset_cycle(forms, direction, 17) for direction in ('terminal', 'early')]
    assert all(group['period'] == 8 and all(row['resultant_modulo_p'] for row in group['records']) for group in mod17)
    failures = [modular_offset_cycle(forms, direction, p)
                for direction in ('terminal', 'early') for p in (7, 11, 13)]
    seed_rows, slices = {}, []
    for direction in ('terminal', 'early'):
        current = forms
        seed_rows[direction] = []
        for h in range(3):
            rows = coefficient_rows(current)
            seed_rows[direction].append(rows)
            if h:
                e = eliminate(rows)
                norms, divisors = [], []
                for raw in (e['raw_F'], e['raw_G']):
                    normalized, divisor = raw[:], 1
                    for p in (2, 3):
                        while all(x % p == 0 for x in normalized):
                            normalized = [x//p for x in normalized]
                            divisor *= p
                    norms.append(normalized)
                    divisors.append(divisor)
                a, b, k = bezout(*norms)
                factors = FACTORS[(direction, h)]
                reconstructed, positive, stripped = 1, [1], 1
                for p, exponent in factors.items():
                    assert prime(p)
                    reconstructed *= p**exponent
                    if p in (2, 3):
                        stripped *= p**exponent
                    else:
                        positive = [d*p**j for d in positive for j in range(exponent+1)]
                assert reconstructed == k
                targets = sorted(x for d in positive for x in (-d, d) if x % 8 == 5)
                controls, vector = [], [1, 0, 1, 0, 0, 1]
                for index in range(65):
                    pair = [sum(x*y for x, y in zip(row, vector)) for row in rows]
                    assert pair[1] % pair[0] and pair[0] % 8 == 5
                    controls.append(pair)
                    vector = [x[0] for x in mm(TRANSFER, [[x] for x in vector])]
                orbits, scanned, remaining = [], [], set(targets)
                for p in range(3, 1000):
                    if not prime(p):
                        continue
                    saved = orbit([x[0] for x in controls[:4]], p)
                    scanned.append({'modulus': p, 'period': saved['period']})
                    residues = {state[0] for state in saved['states']}
                    after = {x for x in remaining if x % p in residues}
                    if after != remaining:
                        saved['eliminated_targets'] = sorted(remaining-after)
                        saved['remaining_targets'] = sorted(after)
                        orbits.append(saved)
                        remaining = after
                    if not remaining:
                        break
                assert not remaining
                e.update({'F_unit_divisor': divisors[0], 'G_unit_divisor': divisors[1],
                          'f': norms[0], 'g': norms[1], 'bezout_A': a, 'bezout_B': b, 'bezout_K': k,
                          'K_factorization': factors, 'removed_2_3_factor': stripped,
                          'necessary_divisor_bound': k//stripped, 'necessary_targets': targets})
                slices.append({'direction': direction, 'offset': h,
                    'parameterization': ['n=k', 'm=k+h'] if direction == 'terminal' else ['n=k+h', 'm=k'],
                    'forms_at_offset': current, 'coefficient_rows': rows, 'elimination': e,
                    'initial_pairs': controls[:4], 'complete_excluding_orbits': orbits,
                    'finite_controls_k0_to64': controls, 'actual_scanned_primes_and_periods': scanned,
                    'all_nonnegative_k_excluded': True})
            current = next_forms(current, direction)
    sources = [SOURCE, 'results/joint_core_insertions_validation.json', 'results/joint_core_diagonals.json',
               'results/joint_core_diagonals_validation.json', CHECKPOINT,
               'docs/joint-core-offsets.md', 'scripts/joint_core_offsets.py']
    result = {'status': 'all_fixed_offsets_have_nonzero_divisor_bounds_and_four_offsets_are_excluded',
        'scope': 'Each fixed nonnegative offset has a nonzero computable bound independent of k; h=1,2 in both directions are excluded for every k>=0. Larger offsets are not classified.',
        'joint_seed_rectangle': source['seed_rectangle_n0_to2_m0_to1'], 'm0_m1_forms': forms,
        'basis_transfer': BASIS, 'terminal_transfer': TERMINAL,
        'quadratic_transfer': TRANSFER, 'quadratic_initial_vector': [1, 0, 1, 0, 0, 1],
        'quartic_recurrence_newest_first': RECURRENCE,
        'offset_seed_coefficient_rows': seed_rows,
        'all_offset_mod17_certificates': mod17,
        'failed_single_modulus_routes': failures,
        'four_offset_exclusions': slices,
        'budgets': {'fixed_offsets_examined': [1, 2], 'directions': ['terminal', 'early'],
                    'offset_moduli_examined': [7, 11, 13, 17], 'offset_transition_cap': 100000,
                    'coefficient_prime_upper_bound_exclusive': 1000, 'coefficient_orbit_cap': 1000000,
                    'finite_control_maximum_k': 64, 'larger_joint_rectangle_run': False,
                    'base_1634_trajectory_extended': False, 'gpu_search_run': False},
        'remaining_region': 'Any new accepting pair has n,m>=3, abs(n-m)>=3, n=0 or2 mod3, and numeral base=n mod3; these conditions are not sufficient.',
        'all_joint_pairs_classified': False,
        'sources_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources}}
    (ROOT/'results/joint_core_offsets.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'all_offset_mod17_states': 16,
        'slices': [{'direction': s['direction'], 'offset': s['offset'],
                    'targets': len(s['elimination']['necessary_targets']),
                    'modular_states': sum(o['period'] for o in s['complete_excluding_orbits'])} for s in slices]}))


if __name__ == '__main__':
    main()
