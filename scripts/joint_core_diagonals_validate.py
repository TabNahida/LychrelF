"""Independent carry, recurrence, integer-identity, orbit, and lifting checks."""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INPUT = 'results/joint_core_diagonals.json'


def mm(a, b):
    return [[sum(a[i][k]*b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def power(a, n):
    out = identity(len(a))
    for _ in range(n):
        out = mm(out, a)
    return out


def quadratic(a, b):
    return [a[i]*b[j]+(a[j]*b[i] if i != j else 0)
            for i, j in ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))]


def polynomial_sum(*terms):
    out = {}
    for weight, a, b in terms:
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i+j] = out.get(i+j, 0)+weight*x*y
    while out and not out[max(out)]:
        del out[max(out)]
    return [out.get(i, 0) for i in range(max(out, default=0)+1)]


def val(x, p):
    assert x
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p)+1))


def add(*rows):
    return tuple(sum(x) for x in zip(*rows))


def scale(k, row):
    return tuple(k*x for x in row)


def columns(p, t, old, new):
    cl, cr, dl, dr, el, er, hl, hr = old
    cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
    base, one = (F(0), F(0), F(1), F(0)), (F(0), F(0), F(0), F(1))
    sy = add(p, scale(hnl, base), scale(-hl, one))
    high = add(sy, scale(-hr, base), scale(hnr, one))
    low = scale(F(1, 4), add(sy, scale(-4, high), scale(-2, t),
        scale(2*(cnl+cr+dnl)+enl+er, base), scale(-2*(cl+cnr+dl)-el-enr, one)))
    zl = add(low, high, scale(cl, one), scale(-cnl, base))
    zr = add(low, high, scale(cnr, one), scale(-cr, base))
    fl = add(zl, zr, scale(dl, one), scale(-dnl, base))
    fr = add(zl, zr, scale(dnr, one), scale(-dr, base))
    yl = add(fl, t, scale(el, one), scale(-enl, base))
    yr = add(fl, t, scale(enr, one), scale(-er, base))
    assert add(yl, yr, scale(hl, one), scale(-hnl, base)) == p
    assert add(yl, yr, scale(hnr, one), scale(-hr, base)) == high
    return low, fr, high


def carry_pair(backbone, n, m):
    path = [tuple(row['carries']) for row in backbone['symbolic_state_path']]
    raw = backbone['symbolic_state_path'][1]
    p, t = [(F(0), F(0), F(raw[key][0], raw[key][2]), F(raw[key][1], raw[key][2]))
            for key in ('low_digit', 'high_image_digit')]
    old = path[1]
    for new in [path[1]]*n+path[2:8]+[path[7]]*m+[path[8]]:
        p, t, high = columns(p, t, old, new)
        old = new
    residual = add(p, scale(-1, high))
    assert residual[:2] == (0, 0)
    pair = [x*262144*4**(n+m) for x in residual[2:]]
    assert all(x.denominator == 1 for x in pair)
    return list(map(int, pair))


def determinant(a):
    a = [list(map(F, row)) for row in a]
    answer = F(1)
    for k in range(len(a)):
        pivot = next(i for i in range(k, len(a)) if a[i][k])
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            answer *= -1
        value = a[k][k]
        answer *= value
        for i in range(k+1, len(a)):
            ratio = a[i][k]/value
            for j in range(k, len(a)):
                a[i][j] -= ratio*a[k][j]
    assert answer.denominator == 1
    return int(answer)


def main():
    data = json.loads((ROOT/INPUT).read_text())
    for name, digest in data['sources_sha256'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    source = json.loads((ROOT/'results/joint_core_insertions.json').read_text())
    for name, digest in source['sources_sha256'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    seeds = data['seed_rectangle']
    assert seeds == source['seed_rectangle_n0_to2_m0_to1']
    backbone = json.loads((ROOT/'results/terminal_core_layers_width17.json').read_text())['accepting_paths'][268]
    for n in range(3):
        for m in range(2):
            assert carry_pair(backbone, n, m) == seeds[n][m]
    assert all(pair[0] % 8 == 5 for row in seeds for pair in row)
    assert sum((-3, 12, 64)) % 8 == sum((-7, -16)) % 8 == 1
    assert [[pair[0] % 3 for pair in row] for row in seeds] == [[1, 1], [0, 0], [2, 2]]
    assert [[pair[1] % 3 for pair in row] for row in seeds] == [[0, 0], [1, 1], [2, 2]]
    assert -7 % 3 == 2 and -16 % 3 == 2
    assert [x % 3 for x in (-3, 12, 64)] == [0, 0, 1]
    basis = [[4, 0, 0], [0, -7, 1], [0, -16, 0]]
    bp = [power(basis, i) for i in range(4)]
    assert all(bp[3][i][j]+3*bp[2][i][j]-12*bp[1][i][j]-64*bp[0][i][j] == 0
               for i in range(3) for j in range(3))
    forms = data['m0_m1_forms']
    assert forms == source['general_reduction']['m0_m1_coefficient_forms']
    for n in range(3):
        v = mm(bp[n], [[1], [0], [1]])
        assert [[sum(row[i]*v[i][0] for i in range(3)) for row in pair] for pair in forms] == seeds[n]
    h = [[-3, -2], [2, -4]]
    h2 = mm(h, h)
    assert all(h2[i][j]+7*h[i][j]+16*int(i == j) == 0 for i in range(2) for j in range(2))
    # The transfer scales the conic by sixteen as a polynomial identity.
    q0 = [0, 0, 0, 16, -7, 1]
    q1 = [16*x-7*y+z for x, y, z in zip(quadratic(basis[1], basis[1]),
            quadratic(basis[1], basis[2]), quadratic(basis[2], basis[2]))]
    assert q1 == [16*x for x in q0]
    expected_rows = []
    for j in (0, 1):
        expected_rows.append([x+y for x, y in zip(quadratic([0, 1, 0], forms[1][j]),
                                                         quadratic([0, 0, 1], forms[0][j]))])
    rows = data['diagonal_coefficient_rows']
    assert rows == expected_rows
    t = [quadratic(basis[i], basis[j]) for i, j in ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))]
    assert t == data['quadratic_transfer']
    assert data['quadratic_coordinate_order'] == ['S^2', 'S*a', 'S*b', 'a^2', 'a*b', 'b^2']
    assert data['initial_vector'] == [1, 0, 1, 0, 0, 1]
    rec = data['diagonal_recurrence_newest_first']
    assert rec == [-11, -36, -2816, -65536]
    characteristic = polynomial_sum((1, [256, -17, 1], [256, 28, 1]))
    assert characteristic == [65536, 2816, 36, 11, 1]
    tp = [power(t, i) for i in range(5)]
    operator = [[sum(characteristic[k]*tp[k][i][j] for k in range(5)) for j in range(6)] for i in range(6)]
    assert mm(rows, operator) == [[0]*6, [0]*6]
    e = data['elimination']
    u, v, w, z = [e[key] for key in ('u', 'v', 'w', 'z')]
    for row, linear, free in ((rows[0], u, v), (rows[1], w, z)):
        assert linear == [row[2], row[4]+7*row[5]]
        assert free == [row[0]+row[5], row[1], row[3]-16*row[5]]
    rawf = polynomial_sum((1, w, v), (-1, u, z))
    rawg = polynomial_sum((1, v, v), (7, [0]+v, u), (16, [0, 0]+u, u), (-1, u, u))
    assert rawf == e['raw_F'] and rawg == e['raw_G']
    assert e['F_divisor'] == 256 and e['G_divisor'] == 3
    assert rawf == [256*x for x in e['f']] and rawg == [3*x for x in e['g']]
    assert polynomial_sum((1, e['bezout_A'], e['f']), (1, e['bezout_B'], e['g'])) == [e['bezout_K']]
    factors = {int(p): exponent for p, exponent in e['K_factorization'].items()}
    assert factors == {3: 1, 5: 1, 7: 3, 11: 1, 13: 1, 19: 2, 419: 2, 195161: 1, 18016391: 2}
    assert all(prime(p) for p in factors)
    assert prod(p**k for p, k in factors.items()) == e['bezout_K']
    assert e['necessary_divisor_bound'] == e['bezout_K']//3
    divisors = [1]
    for p, k in factors.items():
        if p != 3:
            divisors = [d*p**j for d in divisors for j in range(k+1)]
    targets = sorted(x for d in divisors for x in (-d, d) if x % 8 == 5)
    assert targets == e['necessary_targets'] and len(targets) == 864
    # Rebuild diagonal controls using only the two inherited recurrences.
    maximum = data['bounded_controls']['maximum_index']
    assert maximum == 64
    by_n = [[pair[:] for pair in row] for row in seeds]
    while len(by_n) <= maximum:
        by_n.append([[sum(coef*by_n[-1-i][m][j] for i, coef in enumerate((-3, 12, 64)))
                      for j in (0, 1)] for m in (0, 1)])
    controls = data['bounded_controls']['rows']
    assert len(controls) == maximum+1
    pairs = []
    for n, saved in enumerate(controls):
        row = [pair[:] for pair in by_n[n]]
        while len(row) <= n:
            row.append([-7*row[-1][j]-16*row[-2][j] for j in (0, 1)])
        pair = row[n]
        pairs.append(pair)
        assert saved['n'] == n and pair == saved['pair']
        s, a, b = saved['S_a_b']
        assert [[s], [a], [b]] == mm(power(basis, n), [[1], [0], [1]])
        assert b*b-7*a*b+16*a*a == s*s
        vv = [s*s, s*a, s*b, a*a, a*b, b*b]
        assert [sum(x*y for x, y in zip(form, vv)) for form in rows] == pair
        if n:
            assert pair[1] % pair[0] and val(pair[0]+11, 3) == val(n, 3)
    assert data['initial_diagonal_pairs'] == pairs[:4]
    assert all(carry_pair(backbone, n, n) == pairs[n] for n in range(4))
    for n in range(maximum-3):
        assert pairs[n+4] == [sum(rec[i]*pairs[n+3-i][j] for i in range(4)) for j in (0, 1)]
    remaining, states_count = set(targets), 0
    orbits = data['complete_excluding_orbits']
    assert [x['modulus'] for x in orbits] == [7, 13, 17, 19, 23, 31, 43, 47, 53, 61]
    assert [x['period'] for x in orbits] == [12, 21, 8, 9, 11, 15, 77, 23, 13, 30]
    for saved in orbits:
        p, states = saved['modulus'], saved['states']
        assert prime(p) and states[0] == [x[0] % p for x in pairs[:4]]
        assert all(len(s) == 4 and all(0 <= x < p for x in s) for s in states)
        assert len(states) == saved['period'] == len(set(map(tuple, states)))
        assert saved['closing_state'] == states[0]
        for before, after in zip(states, states[1:]+states[:1]):
            assert after == before[1:]+[sum(rec[i]*before[3-i] for i in range(4)) % p]
        after = {x for x in remaining if x % p in {s[0] for s in states}}
        assert saved['eliminated_targets'] == sorted(remaining-after)
        assert saved['remaining_targets'] == sorted(after)
        remaining = after
        states_count += len(states)
    assert remaining == {data['remaining_target']} == {-11} and states_count == 219
    lift = data['three_adic_lift']
    assert lift['prime'] == lift['power'] == 3
    assert tp[3] == [[int(i == j)+3*lift['matrix_B'][i][j] for j in range(6)] for i in range(6)]
    derivative = mm(mm([rows[0]], lift['matrix_B']), [[x] for x in data['initial_vector']])[0][0]
    assert derivative == lift['projected_derivative'] == 198915664 and derivative % 3 == 1
    assert lift['C_modulo_3_by_n_residue'] == [1, 0, 2]
    assert lift['D_modulo_3_by_n_residue'] == [0, 1, 2]
    assert lift['valuation_identity'] == 'v_3(C[n,n]+11)=v_3(n) for every n>0'
    assert data['unique_diagonal_integer_center'] == {'n': 0, 'm': 0, 'base': 52866}
    assert pairs[0] == [-11, 581526] and pairs[0][0]*52866+pairs[0][1] == 0
    budget = data['budgets']
    assert not budget['larger_joint_rectangle_run'] and not budget['base_1634_trajectory_extended']
    assert budget['discovery_prime_upper_bound_exclusive'] == 500
    assert budget['orbit_transition_cap_per_modulus'] == 1000000
    scanned = budget['actual_scanned_primes_and_periods']
    assert [x['modulus'] for x in scanned] == [p for p in range(3, 62) if prime(p)]
    for saved in scanned:
        p = saved['modulus']
        start = state = tuple(x[0] % p for x in pairs[:4])
        period = 0
        while True:
            state = (*state[1:], sum(rec[i]*state[3-i] for i in range(4)) % p)
            period += 1
            if state == start:
                break
            assert period < 1000000
        assert period == saved['period']
    m, n = len(rawf)-1, len(rawg)-1
    sylvester = [[0]*i+rawf[::-1]+[0]*(n-1-i) for i in range(n)]
    sylvester += [[0]*i+rawg[::-1]+[0]*(m-1-i) for i in range(m)]
    raw_resultant = determinant(sylvester)
    history = budget['raw_resultant_route']
    assert raw_resultant == history['resultant']
    raw_odd = {5: 5, 7: 4, 11: 1, 13: 1, 19: 2, 419: 2, 195161: 1, 18016391: 2}
    assert abs(raw_resultant) == 2**112*3**4*prod(p**e for p, e in raw_odd.items())
    raw_divisors = [1]
    for p, e in raw_odd.items():
        raw_divisors = [d*p**j for d in raw_divisors for j in range(e+1)]
    raw_targets = {x for d in raw_divisors for x in (-d, d) if x % 8 == 5}
    assert len(raw_targets) == history['signed_targets'] == 3240
    for saved in orbits:
        residues = {state[0] for state in saved['states']}
        raw_targets = {x for x in raw_targets if x % saved['modulus'] in residues}
    assert len(raw_targets) == 2 and history['last_used_prime'] == 83
    start = state = tuple(x[0] % 83 for x in pairs[:4])
    residues, period = set(), 0
    while True:
        residues.add(state[0])
        state = (*state[1:], sum(rec[i]*state[3-i] for i in range(4)) % 83)
        period += 1
        if state == start:
            break
        assert period < 1000000
    assert period == 41 and {x for x in raw_targets if x % 83 in residues} == {-11}
    assert not data['all_joint_pairs_classified']
    paths = [INPUT, 'docs/joint-core-diagonals.md', 'scripts/joint_core_diagonals_validate.py',
             'results/terminal_core_layers_width17.json']
    result = {'status': 'independent_all_positive_joint_diagonal_exclusion_checks_passed',
        'scope': 'n=m>0 has no integer center; n=m=0 gives base 52866. Other off-diagonal pairs are not classified.',
        'carry_replay_seed_pairs': 6, 'carry_replay_diagonal_pairs': 4,
        'exact_quadratic_transfer_and_row_annihilation': True,
        'exact_bezout_identity': True, 'prime_factorization_verified': True,
        'signed_divisor_targets': len(targets), 'complete_modular_orbits': len(orbits),
        'complete_modular_states': states_count, 'remaining_target': -11,
        'exact_three_adic_matrix_identity_and_unit_derivative': True,
        'finite_control_indices': maximum+1, 'all_joint_pairs_classified': False,
        'sources_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in paths}}
    (ROOT/'results/joint_core_diagonals_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'sources_sha256'}))


if __name__ == '__main__':
    main()
