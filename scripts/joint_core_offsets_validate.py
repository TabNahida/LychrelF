"""Independent verification of fixed-offset structure and four infinite exclusions."""

from hashlib import sha256
from fractions import Fraction as F
import json
from math import isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INPUT = 'results/joint_core_offsets.json'
CHECKPOINT = 'results/nondegeneracy_checkpoint_verification.json'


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


def psum(*terms):
    out = {}
    for weight, a, b in terms:
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i+j] = out.get(i+j, 0)+weight*x*y
    while out and not out[max(out)]:
        del out[max(out)]
    return [out.get(i, 0) for i in range(max(out, default=0)+1)]


def elimination(rows):
    result, linear = {}, []
    for row in rows:
        linear.append(([row[2], row[4]+7*row[5]], [row[0]+row[5], row[1], row[3]-16*row[5]]))
    (u, v), (w, z) = linear
    f = psum((1, w, v), (-1, u, z))
    g = psum((1, v, v), (7, [0]+v, u), (16, [0, 0]+u, u), (-1, u, u))
    return {'u': u, 'v': v, 'w': w, 'z': z, 'raw_F': f, 'raw_G': g}


def shifted_forms(forms, u, w, direction, h):
    if direction == 'early':
        return [mm(pair, power(u, h)) for pair in forms]
    assert direction == 'terminal'
    transfer = power(w, h)
    return [[[sum(transfer[i][k]*forms[k][j][z] for k in (0, 1)) for z in range(3)]
             for j in (0, 1)] for i in (0, 1)]


def coefficient_rows(forms):
    return [[x+y for x, y in zip(quadratic([0, 1, 0], forms[1][j]),
                                  quadratic([0, 0, 1], forms[0][j]))] for j in (0, 1)]


def determinant_mod(matrix, p):
    a = [[x % p for x in row] for row in matrix]
    result = 1
    for k in range(len(a)):
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[pivot], a[k] = a[k], a[pivot]
            result = -result
        result = result*a[k][k] % p
        inv = pow(a[k][k], -1, p)
        for i in range(k+1, len(a)):
            ratio = a[i][k]*inv % p
            for j in range(k, len(a)):
                a[i][j] = (a[i][j]-ratio*a[k][j]) % p
    return result % p


def sylvester(f, g):
    assert len(f) == 4 and len(g) == 5
    return [[0]*i+f[::-1]+[0]*(3-i) for i in range(4)]+[
        [0]*i+g[::-1]+[0]*(2-i) for i in range(3)]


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


def preserve_bindings(obj):
    count = 0
    if isinstance(obj, list):
        return sum(preserve_bindings(x) for x in obj)
    if not isinstance(obj, dict):
        return 0
    for key, value in obj.items():
        if key == 'overview_documents_sha256':
            continue
        if key.endswith('_sha256') and isinstance(value, dict):
            for path, digest in value.items():
                assert sha256((ROOT/path).read_bytes()).hexdigest() == digest, path
                count += 1
        elif key.endswith('_sha256') and isinstance(value, str) and key[:-7] in obj:
            path = obj[key[:-7]]
            assert sha256((ROOT/path).read_bytes()).hexdigest() == value, path
            count += 1
        elif isinstance(value, (list, dict)):
            count += preserve_bindings(value)
    return count


def main():
    data = json.loads((ROOT/INPUT).read_text())
    for path, digest in data['sources_sha256'].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == digest, path
    bindings = preserve_bindings(json.loads((ROOT/CHECKPOINT).read_text()))
    assert bindings == 673
    frozen = json.loads((ROOT/'results/joint_core_insertions.json').read_text())
    forms = data['m0_m1_forms']
    assert forms == frozen['general_reduction']['m0_m1_coefficient_forms']
    seeds = data['joint_seed_rectangle']
    assert seeds == frozen['seed_rectangle_n0_to2_m0_to1']
    backbone = json.loads((ROOT/'results/terminal_core_layers_width17.json').read_text())['accepting_paths'][268]
    assert all(carry_pair(backbone, n, m) == seeds[n][m] for n in range(3) for m in range(2))
    assert all(pair[0] % 8 == 5 for row in seeds for pair in row)
    assert sum((-3, 12, 64)) % 8 == sum((-7, -16)) % 8 == 1
    assert [[pair[0] % 3 for pair in row] for row in seeds] == [[1, 1], [0, 0], [2, 2]]
    assert [[pair[1] % 3 for pair in row] for row in seeds] == [[0, 0], [1, 1], [2, 2]]
    assert sum((-7, -16)) % 3 == 1 and [x % 3 for x in (-3, 12, 64)] == [0, 0, 1]
    u, w = data['basis_transfer'], data['terminal_transfer']
    assert u == [[4, 0, 0], [0, -7, 1], [0, -16, 0]]
    assert w == [[0, 1], [-16, -7]]
    up = [power(u, n) for n in range(4)]
    wp = [power(w, n) for n in range(3)]
    assert all(up[3][i][j]+3*up[2][i][j]-12*up[1][i][j]-64*up[0][i][j] == 0
               for i in range(3) for j in range(3))
    assert all(wp[2][i][j]+7*wp[1][i][j]+16*wp[0][i][j] == 0
               for i in range(2) for j in range(2))
    for n in range(3):
        vector = mm(up[n], [[1], [0], [1]])
        assert [[sum(row[i]*vector[i][0] for i in range(3)) for row in pair] for pair in forms] == seeds[n]
    h = [[-3, -2], [2, -4]]
    h2 = mm(h, h)
    assert all(h2[i][j]+7*h[i][j]+16*int(i == j) == 0 for i in range(2) for j in range(2))
    qnew = [16*x-7*y+z for x, y, z in zip(quadratic(u[1], u[1]), quadratic(u[1], u[2]), quadratic(u[2], u[2]))]
    assert qnew == [16*x for x in [0, 0, 0, 16, -7, 1]]
    t = [quadratic(u[i], u[j]) for i, j in ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))]
    assert t == data['quadratic_transfer']
    assert data['quadratic_initial_vector'] == [1, 0, 1, 0, 0, 1]
    rec = data['quartic_recurrence_newest_first']
    assert rec == [-11, -36, -2816, -65536]
    characteristic = psum((1, [256, -17, 1], [256, 28, 1]))
    assert characteristic == [65536, 2816, 36, 11, 1]
    powers = [power(t, n) for n in range(5)]
    operator = [[sum(characteristic[n]*powers[n][i][j] for n in range(5)) for j in range(6)] for i in range(6)]
    for direction in ('terminal', 'early'):
        expected = [coefficient_rows(shifted_forms(forms, u, w, direction, n)) for n in range(3)]
        assert expected == data['offset_seed_coefficient_rows'][direction]
        assert all(mm(rows, operator) == [[0]*6, [0]*6] for rows in expected)
    for matrix in (u, w):
        assert [[x % 17 for x in row] for row in power(matrix, 8)] == identity(len(matrix))
    all_offset_states, failed_states = 0, 0
    mod17 = data['all_offset_mod17_certificates']
    failures = data['failed_single_modulus_routes']
    assert [(x['direction'], x['modulus']) for x in mod17] == [('terminal', 17), ('early', 17)]
    assert [(x['direction'], x['modulus']) for x in failures] == [(d, p) for d in ('terminal', 'early') for p in (7, 11, 13)]
    for group in mod17+failures:
        p, period, direction = group['modulus'], group['period'], group['direction']
        assert prime(p) and period == {7: 12, 11: 30, 13: 42, 17: 8}[p]
        assert len(group['records']) == period
        distinct, nonzero = set(), []
        for offset, saved in enumerate(group['records']):
            ff = shifted_forms(forms, u, w, direction, offset)
            reduced = [[[x % p for x in row] for row in pair] for pair in ff]
            assert saved['h_residue'] == offset and saved['forms_modulo_p'] == reduced
            distinct.add(tuple(x for pair in reduced for row in pair for x in row))
            e = elimination(coefficient_rows(ff))
            f, g = [x % p for x in e['raw_F']], [x % p for x in e['raw_G']]
            assert len(f) == 4 and len(g) == 5
            assert saved['F_modulo_p'] == f and saved['G_modulo_p'] == g
            determinant = determinant_mod(sylvester(f, g), p)
            assert determinant == saved['resultant_modulo_p']
            nonzero.append(bool(determinant))
            if p == 17:
                assert f[-1] in (5, 12) and g[-1] in (8, 9) and determinant
        assert len(distinct) == period
        closing = shifted_forms(forms, u, w, direction, period)
        closing = [[[x % p for x in row] for row in pair] for pair in closing]
        assert closing == group['closing_forms'] == group['records'][0]['forms_modulo_p']
        if p == 17:
            assert all(nonzero)
            all_offset_states += period
        else:
            assert not all(nonzero)
            failed_states += period
    assert all_offset_states == 16 and failed_states == 168
    # Produce only the two initial m columns through n=66, then each required offset line.
    by_n = [[pair[:] for pair in row] for row in seeds]
    while len(by_n) <= 66:
        by_n.append([[sum(coef*by_n[-1-i][m][j] for i, coef in enumerate((-3, 12, 64)))
                      for j in (0, 1)] for m in (0, 1)])
    slices = data['four_offset_exclusions']
    assert [(s['direction'], s['offset']) for s in slices] == [('terminal', 1), ('terminal', 2), ('early', 1), ('early', 2)]
    totals, counts = 0, []
    expected_counts = [(162, 171, 9), (1080, 168, 8), (486, 89, 7), (648, 121, 8)]
    for item, (target_count, state_count, orbit_count) in zip(slices, expected_counts):
        direction, offset = item['direction'], item['offset']
        ff = shifted_forms(forms, u, w, direction, offset)
        assert ff == item['forms_at_offset']
        rows = coefficient_rows(ff)
        assert rows == item['coefficient_rows']
        expected_parameterization = ['n=k', 'm=k+h'] if direction == 'terminal' else ['n=k+h', 'm=k']
        assert item['parameterization'] == expected_parameterization
        e = item['elimination']
        for key, value in elimination(rows).items():
            assert e[key] == value
        for raw, normalized, key in (('raw_F', 'f', 'F_unit_divisor'), ('raw_G', 'g', 'G_unit_divisor')):
            divisor = e[key]
            assert divisor > 0 and e[raw] == [divisor*x for x in e[normalized]]
            for p in (2, 3):
                while divisor % p == 0:
                    divisor //= p
            assert divisor == 1
        assert psum((1, e['bezout_A'], e['f']), (1, e['bezout_B'], e['g'])) == [e['bezout_K']]
        factors = {int(p): exponent for p, exponent in e['K_factorization'].items()}
        assert all(exponent > 0 and prime(p) for p, exponent in factors.items())
        assert prod(p**exponent for p, exponent in factors.items()) == e['bezout_K'] > 0
        removed = prod(p**exponent for p, exponent in factors.items() if p in (2, 3))
        assert removed == e['removed_2_3_factor'] and e['necessary_divisor_bound'] == e['bezout_K']//removed
        divs = [1]
        for p, exponent in factors.items():
            if p not in (2, 3):
                divs = [d*p**j for d in divs for j in range(exponent+1)]
        targets = sorted(x for d in divs for x in (-d, d) if x % 8 == 5)
        assert targets == e['necessary_targets'] and len(targets) == target_count
        controls = item['finite_controls_k0_to64']
        assert len(controls) == 65 and item['initial_pairs'] == controls[:4]
        for k, pair in enumerate(controls):
            n, m = (k, k+offset) if direction == 'terminal' else (k+offset, k)
            sequence = [x[:] for x in by_n[n]]
            while len(sequence) <= m:
                sequence.append([-7*sequence[-1][j]-16*sequence[-2][j] for j in (0, 1)])
            assert sequence[m] == pair and pair[1] % pair[0] and pair[0] % 8 == 5
            v = mm(power(u, k), [[1], [0], [1]])
            s, a, b = (x[0] for x in v)
            assert b*b-7*a*b+16*a*a == s*s
            q = [s*s, s*a, s*b, a*a, a*b, b*b]
            assert [sum(x*y for x, y in zip(row, q)) for row in rows] == pair
            if k < 4:
                assert carry_pair(backbone, n, m) == pair
        for k in range(61):
            assert controls[k+4] == [sum(rec[i]*controls[k+3-i][j] for i in range(4)) for j in (0, 1)]
        remaining, total = set(targets), 0
        orbits = item['complete_excluding_orbits']
        assert len(orbits) == orbit_count
        for saved in orbits:
            p, states = saved['modulus'], saved['states']
            assert prime(p) and states[0] == [pair[0] % p for pair in controls[:4]]
            assert len(states) == saved['period'] == len(set(map(tuple, states)))
            assert all(len(state) == 4 and all(0 <= x < p for x in state) for state in states)
            assert saved['closing_state'] == states[0]
            for before, after in zip(states, states[1:]+states[:1]):
                assert after == before[1:]+[sum(rec[i]*before[3-i] for i in range(4)) % p]
            residues = {state[0] for state in states}
            after = {x for x in remaining if x % p in residues}
            assert saved['eliminated_targets'] == sorted(remaining-after)
            assert saved['remaining_targets'] == sorted(after)
            remaining = after
            total += len(states)
        assert not remaining and total == state_count and item['all_nonnegative_k_excluded']
        scanned = item['actual_scanned_primes_and_periods']
        assert [s['modulus'] for s in scanned] == [p for p in range(3, orbits[-1]['modulus']+1) if prime(p)]
        for saved in scanned:
            p = saved['modulus']
            state = start = tuple(pair[0] % p for pair in controls[:4])
            period = 0
            while True:
                state = (*state[1:], sum(rec[i]*state[3-i] for i in range(4)) % p)
                period += 1
                if state == start:
                    break
                assert period < 1000000
            assert period == saved['period']
        totals += total
        counts.append({'direction': direction, 'offset': offset, 'signed_divisor_targets': len(targets),
                       'complete_orbits': len(orbits), 'complete_states': total, 'finite_controls': 65})
    assert totals == 549
    budget = data['budgets']
    assert budget == {'fixed_offsets_examined': [1, 2], 'directions': ['terminal', 'early'],
                     'offset_moduli_examined': [7, 11, 13, 17], 'offset_transition_cap': 100000,
                     'coefficient_prime_upper_bound_exclusive': 1000, 'coefficient_orbit_cap': 1000000,
                     'finite_control_maximum_k': 64, 'larger_joint_rectangle_run': False,
                     'base_1634_trajectory_extended': False, 'gpu_search_run': False}
    assert not data['all_joint_pairs_classified']
    paths = [INPUT, 'docs/joint-core-offsets.md', 'scripts/joint_core_offsets_validate.py', CHECKPOINT,
             'results/terminal_core_layers_width17.json']
    result = {'status': 'independent_all_fixed_offset_reduction_and_four_exclusion_checks_passed',
        'scope': 'Every fixed offset has a nonzero resultant bound. Only h=1,2 in both directions are fully excluded here.',
        'all_offset_mod17_complete_states': all_offset_states,
        'full_degrees_and_nonzero_sylvester_residues': 16,
        'failed_single_modulus_states_replayed': failed_states,
        'all_offset_quartic_row_operator_induction_seeds_checked': True,
        'six_joint_seed_pairs_and_sixteen_offset_pairs_rebuilt_from_carry_columns': True,
        'four_explicit_integer_bezout_identities_checked': True,
        'complete_prime_factorizations_checked': 4,
        'slices': counts, 'total_excluding_orbits': 32, 'total_excluding_states': totals,
        'preserved_nondegeneracy_checkpoint_non_overview_bindings': bindings,
        'all_joint_pairs_classified': False,
        'sources_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in paths}}
    (ROOT/'results/joint_core_offsets_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'sources_sha256'}))


if __name__ == '__main__':
    main()
