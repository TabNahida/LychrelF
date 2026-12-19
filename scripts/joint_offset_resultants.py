"""Factor all joint-offset resultants and certify twelve infinite exclusions."""

from functools import lru_cache
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKPOINT = 'results/sieve_checkpoint_verification.json'
CHECKPOINT_SHA = '778d7dca9fe6db16a0a3b8ff04b1aa53cb51e4700bf88f330d4c79373eaf7509'
U = [[4, 0, 0], [0, -7, 1], [0, -16, 0]]
W = [[0, 1], [-16, -7]]
T = [[16, 0, 0, 0, 0, 0], [0, -28, 4, 0, 0, 0], [0, -64, 0, 0, 0, 0],
     [0, 0, 0, 49, -14, 1], [0, 0, 0, 112, -16, 0], [0, 0, 0, 256, 0, 0]]
REC = [-11, -36, -2816, -65536]
V_ROWS = {'terminal': [430260736, -194976496, 27908023],
          'early': [432918391, -195735826, 27908023]}
FACTORS = {
    ('terminal', 3): {5: 7, 11: 1, 41: 1, 1061: 1},
    ('terminal', 4): {5: 7, 157: 1, 601: 1, 2099: 1},
    ('terminal', 5): {5: 5, 97: 1, 35200127: 1},
    ('terminal', 6): {5: 5, 11: 1, 12227: 1, 424559: 1},
    ('terminal', 7): {5: 6, 13: 1, 37: 1, 47: 1, 7898333: 1},
    ('terminal', 8): {5: 6, 9091: 1, 292544929: 1},
    ('early', 3): {5: 6, 11: 1, 1783395553: 1},
    ('early', 4): {5: 7, 31: 1, 52012716121: 1},
    ('early', 5): {5: 5, 27777135956023: 1},
    ('early', 6): {5: 5, 11: 1, 101: 1, 420400269361: 1},
    ('early', 7): {5: 6, 13: 1, 113094983584343: 1},
    ('early', 8): {5: 6, 373: 1, 7673: 1, 62851: 1, 122029: 1}}


# Sparse exact polynomials in S,a,b, with S^2=16*a^2-7*a*b+b^2.
def clean(p):
    return {key: value for key, value in p.items() if value}


def constant(c):
    return {(0, 0, 0): c} if c else {}


def variable(i):
    return {tuple(int(i == j) for j in range(3)): 1}


def add(*polys):
    out = {}
    for poly in polys:
        for key, value in poly.items():
            out[key] = out.get(key, 0)+value
    return clean(out)


def scale(c, poly):
    return clean({key: c*value for key, value in poly.items()})


def multiply(p, q):
    out = {}
    for (s, a, b), c in p.items():
        for (t, d, e), f in q.items():
            ss, aa, bb = s+t, a+d, b+e
            if ss < 2:
                terms = [((ss, aa, bb), c*f)]
            else:
                assert ss == 2
                terms = [((0, aa+2, bb), 16*c*f), ((0, aa+1, bb+1), -7*c*f), ((0, aa, bb+2), c*f)]
            for key, value in terms:
                out[key] = out.get(key, 0)+value
    return clean(out)


def power(p, n):
    out = constant(1)
    for _ in range(n):
        out = multiply(out, p)
    return out


def xadd(*arrays):
    return [add(*(row[i] for row in arrays if i < len(row))) for i in range(max(map(len, arrays)))]


def xmul(p, q):
    out = [{} for _ in range(len(p)+len(q)-1)]
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] = add(out[i+j], multiply(a, b))
    return out


def xscale(c, array):
    return [scale(c, p) for p in array]


def linear_parts(row):
    return ([row[2], add(row[4], scale(7, row[5]))],
            [add(row[0], row[5]), row[1], add(row[3], scale(-16, row[5]))])


def projection_cubic(row):
    u, v = linear_parts(row)
    return add(multiply(multiply(u[1], u[1]), v[0]),
               scale(-1, multiply(multiply(u[0], u[1]), v[1])),
               multiply(multiply(u[0], u[0]), v[2]))


def eliminate(rows):
    (u, v), (w, z) = map(linear_parts, rows)
    f = xadd(xmul(w, v), xscale(-1, xmul(u, z)))
    g = xadd(xmul(v, v), xscale(7, [{}]+xmul(v, u)),
             xscale(16, [{}, {}]+xmul(u, u)), xscale(-1, xmul(u, u)))
    return f, g


def symbolic_determinant(matrix):
    @lru_cache(None)
    def recurse(columns):
        if not columns:
            return constant(1)
        row = len(matrix)-len(columns)
        return add(*(scale((-1)**k, multiply(matrix[row][col], recurse(columns[:k]+columns[k+1:])))
                     for k, col in enumerate(columns)))
    return recurse(tuple(range(len(matrix))))


def sylvester(f, g, zero):
    m, n = len(f)-1, len(g)-1
    return [[zero]*i+f[::-1]+[zero]*(n-1-i) for i in range(n)]+[
        [zero]*i+g[::-1]+[zero]*(m-1-i) for i in range(m)]


def determinant(matrix):
    a = [row[:] for row in matrix]
    previous, sign = 1, 1
    for k in range(len(a)-1):
        if not a[k][k]:
            index = next((i for i in range(k+1, len(a)) if a[i][k]), None)
            if index is None:
                return 0
            a[index], a[k] = a[k], a[index]
            sign *= -1
        pivot = a[k][k]
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                value = pivot*a[i][j]-a[i][k]*a[k][j]
                assert value % previous == 0
                a[i][j] = value//previous
        for i in range(k+1, len(a)):
            a[i][k] = 0
        previous = pivot
    return sign*a[-1][-1]


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def next_forms(forms, direction):
    return ([forms[1], [[-7*y-16*x for x, y in zip(forms[0][j], forms[1][j])] for j in (0, 1)]]
            if direction == 'terminal' else [mm(pair, U) for pair in forms])


def coefficient_rows(forms):
    return [[0, forms[1][j][0], forms[0][j][0], forms[1][j][1],
             forms[1][j][2]+forms[0][j][1], forms[0][j][2]] for j in (0, 1)]


def symbolic_rows(forms, direction):
    s, a, b = [variable(i) for i in range(3)]
    if direction == 'terminal':
        rows0, rows1 = coefficient_rows(forms), coefficient_rows(next_forms(forms, direction))
        return [[add(scale(x, a), scale(y, b)) for x, y in zip(r1, r0)] for r1, r0 in zip(rows1, rows0)]
    shifted = [[[scale(row[0], s), add(scale(-7*row[1]-16*row[2], a), scale(row[1], b)),
                 add(scale(row[1], a), scale(row[2], b))] for row in pair] for pair in forms]
    return [[{}, shifted[1][j][0], shifted[0][j][0], shifted[1][j][1],
             add(shifted[1][j][2], shifted[0][j][1]), shifted[0][j][2]] for j in (0, 1)]


def projections(rows):
    c, d = rows
    return [rows, [d, c], [[add(x, y) for x, y in zip(c, d)], d],
            [[add(x, scale(-1, y)) for x, y in zip(c, d)], d]]


def binary_coefficients(poly, degree):
    assert all(s == 0 and a+b == degree for s, a, b in poly)
    return [poly.get((0, degree-i, i), 0) for i in range(degree+1)]


def evaluate(poly, s, a, b):
    return sum(c*s**i*a**j*b**k for (i, j, k), c in poly.items())


def prime(p):
    if p == 2:
        return True
    return p > 2 and p % 2 and all(p % d for d in range(3, isqrt(p)+1, 2))


def orbit(initial, p):
    state = start = tuple(x % p for x in initial)
    states = []
    for _ in range(1000000):
        states.append(list(state))
        state = (*state[1:], sum(c*x for c, x in zip(REC, state[::-1])) % p)
        if state == start:
            break
    else:
        raise AssertionError('orbit cap reached')
    assert len(states) == len(set(map(tuple, states)))
    return {'modulus': p, 'period': len(states), 'states': states, 'closing_state': list(state)}


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    source = json.loads((ROOT/'results/joint_core_offsets.json').read_text())
    forms = source['m0_m1_forms']
    s, a, b = [variable(i) for i in range(3)]
    q = add(scale(16, multiply(a, a)), scale(-7, multiply(a, b)), multiply(b, b))
    common_constant = -2**112*3**2*5**5
    structure, lines = [], []
    for direction in ('terminal', 'early'):
        rows = symbolic_rows(forms, direction)
        vrow = V_ROWS[direction]
        vpoly = add(scale(vrow[0], multiply(a, a)), scale(vrow[1], multiply(a, b)), scale(vrow[2], multiply(b, b)))
        hpoly = scale(common_constant, multiply(power(q, 3), vpoly))
        cubics, expanded = [], []
        for pair in projections(rows):
            cubic = projection_cubic(pair[0])
            f, g = eliminate(pair)
            resultant = symbolic_determinant(sylvester(f, g, {}))
            assert resultant == multiply(power(cubic, 2), hpoly)
            cubics.append(cubic)
            expanded.append(binary_coefficients(resultant, 14))
        coefficients = [binary_coefficients(p, 3) for p in cubics]
        pair_resultants = [determinant(sylvester(coefficients[0], row, 0)) for row in coefficients[1:]]
        pair_gcd = gcd(*pair_resultants)
        exponents = [215, 3, 7] if direction == 'terminal' else [237, 4, 7]
        assert pair_gcd == 2**exponents[0]*3**exponents[1]*5**exponents[2]
        table25 = [[evaluate(p, 0, 1, t) % 25 for p in cubics] for t in range(25)]
        roots25 = [t for t, row in enumerate(table25) if not any(row)]
        assert roots25 == [1, 6, 11, 16, 21]
        five_cycle, aa, bb = [], 0, 1
        for h in range(10):
            residues = [evaluate(p, 0, aa, bb) % 5 for p in cubics]
            assert (not any(residues)) == (h % 5 == 4)
            five_cycle.append({'h': h, 'a_b': [aa, bb], 'cubic_residues': residues})
            aa, bb = (bb-7*aa) % 5, (-16*aa) % 5
        assert (aa, bb) == (0, 1)
        margins = []
        for bound, sign in ((23000000, 1), (29000000, -1)):
            ra, rb, rc = sign*(vrow[0]-16*bound), sign*(vrow[1]+7*bound), sign*(vrow[2]-bound)
            assert ra > 0 and 4*ra*rc-rb*rb > 0
            margins.append({'bound': bound, 'sign': sign, 'row': [ra, rb, rc], 'four_ac_minus_b_squared': 4*ra*rc-rb*rb})
        offset_controls, ff, aa, bb = [], forms, 0, 1
        for h in range(33):
            rr = coefficient_rows(ff)
            assert [[evaluate(p, 4**h, aa, bb) for p in row] for row in rows] == rr
            vv = evaluate(vpoly, 0, aa, bb)
            assert 23000000*16**h < vv < 29000000*16**h
            projection_values = [evaluate(p, 0, aa, bb) for p in cubics]
            common = gcd(*projection_values)
            while common % 2 == 0:
                common //= 2
            while common % 3 == 0:
                common //= 3
            assert common == 5**(h % 5 == 4)
            offset_controls.append({'h': h, 'a_b': [aa, bb], 'V': vv, 'projection_cubics': projection_values})
            if 3 <= h <= 8:
                raw_bound = 5**(5+2*(h % 5 == 4))*vv
                bound, removed = raw_bound, 1
                for p in (2, 3):
                    while bound % p == 0:
                        bound //= p
                        removed *= p
                factors = FACTORS[(direction, h)]
                assert all(prime(p) for p in factors)
                assert prod(p**e for p, e in factors.items()) == bound
                positive = [1]
                for p, e in factors.items():
                    positive = [d*p**j for d in positive for j in range(e+1)]
                targets = sorted(x for d in positive for x in (-d, d) if x % 8 == 5)
                controls, vec = [], [1, 0, 1, 0, 0, 1]
                for k in range(33):
                    pair = [sum(x*y for x, y in zip(row, vec)) for row in rr]
                    assert pair[0] % 8 == 5 and pair[1] % pair[0]
                    controls.append(pair)
                    vec = [row[0] for row in mm(T, [[x] for x in vec])]
                remaining, saved_orbits, scanned = set(targets), [], []
                for p in range(3, 500):
                    if not prime(p):
                        continue
                    saved = orbit([pair[0] for pair in controls[:4]], p)
                    scanned.append({'modulus': p, 'period': saved['period']})
                    residues = {state[0] for state in saved['states']}
                    after = {x for x in remaining if x % p in residues}
                    if after != remaining:
                        saved['eliminated_targets'] = sorted(remaining-after)
                        saved['remaining_targets'] = sorted(after)
                        saved_orbits.append(saved)
                        remaining = after
                    if not remaining:
                        break
                assert not remaining
                lines.append({'direction': direction, 'offset': h, 'coefficient_rows': rr,
                              'V': vv, 'raw_divisor_bound': raw_bound, 'removed_2_3_factor': removed,
                              'necessary_divisor_bound': bound, 'factorization': factors, 'necessary_targets': targets,
                              'initial_pairs': controls[:4], 'finite_controls_k0_to32': controls,
                              'complete_excluding_orbits': saved_orbits,
                              'actual_scanned_primes_and_periods': scanned, 'all_k_excluded': True})
            ff = next_forms(ff, direction)
            aa, bb = bb-7*aa, -16*aa
        structure.append({'direction': direction, 'V_row_a2_ab_b2': vrow,
            'projection_cubic_rows_a3_a2b_ab2_b3': coefficients,
            'expanded_resultants_a14_to_b14': expanded,
            'projection_pair_resultants': pair_resultants, 'projection_pair_resultant_gcd': pair_gcd,
            'gcd_prime_exponents_2_3_5': exponents,
            'projective_residues_mod25': table25, 'common_projective_zeros_mod25': roots25,
            'coordinate_cycle_mod5': five_cycle, 'strict_quadratic_margins': margins,
            'finite_offset_controls_h0_to32': offset_controls})
    paths = [CHECKPOINT, 'results/joint_core_insertions.json', 'results/joint_core_offsets.json',
             'results/joint_core_offsets_validation.json', 'docs/joint-offset-resultants.md',
             'scripts/joint_offset_resultants.py']
    report = {'status': 'symbolic_all_offset_projection_factor_removal_and_twelve_infinite_exclusions',
        'scope': 'The divisor bound is proved for every offset. Complete exclusion is proved here only for h=3,...,8 in both directions.',
        'checkpoint_sha256': CHECKPOINT_SHA, 'checkpoint': CHECKPOINT,
        'm0_m1_forms': forms, 'joint_seed_rectangle': source['joint_seed_rectangle'],
        'projection_order': ['C,D', 'D,C', 'C+D,D', 'C-D,D'],
        'common_resultant_constant': common_constant,
        'symbolic_coefficient_ring': 'Z[S,a,b]/(S^2-16*a^2+7*a*b-b^2)',
        'resultant_identity': 'Res_x(F_j,G_j)=-2^112*3^2*5^5*Q(a,b)^3*J_j(a,b)^2*V(a,b)',
        'universal_divisor_bound': 'C[n,m] divides 5^(5+2*[h=4 mod5])*V_h for every integer center on either offset line',
        'quadratic_sequence_recurrence_newest_first': [33, -528, 4096],
        'quadratic_sequence_transfer': [[49, -14, 1], [112, -16, 0], [256, 0, 0]],
        'common_positive_quadratic_discriminant_margin': 10015072072701696,
        'uniform_V_bounds': [23000000, 29000000],
        'directions': structure, 'quartic_recurrence_newest_first': REC,
        'quadratic_running_index_transfer': T,
        'twelve_offset_exclusions': lines,
        'budgets': {'offsets_fully_classified': [3, 4, 5, 6, 7, 8],
                    'coefficient_prime_upper_bound_exclusive': 500, 'orbit_transition_cap': 1000000,
                    'finite_running_index_control_maximum': 32, 'finite_offset_control_maximum': 32,
                    'symbolic_identity_offset_cutoff': None, 'larger_joint_rectangle_run': False,
                    'base_1634_trajectory_extended': False, 'gpu_search_run': False},
        'remaining_region': 'Any additional accepting pair must have n,m>=3, abs(n-m)>=9, n=0 or2 mod3, and numeral base=n mod3. These conditions are not sufficient.',
        'all_joint_pairs_classified': False,
        'sources_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in paths}}
    (ROOT/'results/joint_offset_resultants.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], 'all_offset_symbolic_identities': 8,
        'complete_lines': len(lines), 'signed_divisor_targets': sum(len(x['necessary_targets']) for x in lines),
        'complete_orbits': sum(len(x['complete_excluding_orbits']) for x in lines),
        'complete_states': sum(o['period'] for x in lines for o in x['complete_excluding_orbits'])}))


if __name__ == '__main__':
    main()
