"""Independently check all-offset resultant removal and twelve exclusions.

No producer arithmetic is imported. Degree-bounded conic interpolation,
rational Gaussian determinants, and the original joint recurrences replace
the producer's quotient-ring arithmetic and quadratic-coordinate controls.
"""

from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INPUT = 'results/joint_offset_resultants.json'
CHECKPOINT = 'results/sieve_checkpoint_verification.json'
CHECKPOINT_SHA = '778d7dca9fe6db16a0a3b8ff04b1aa53cb51e4700bf88f330d4c79373eaf7509'


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def preserve_bindings(obj):
    if isinstance(obj, list):
        return sum(preserve_bindings(item) for item in obj)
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
            path = obj[key[:-7]]
            assert digest(path) == value, path
            count += 1
        elif isinstance(value, (list, dict)):
            count += preserve_bindings(value)
    return count


def mm(a, b):
    return [[sum(a[i][k]*b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def matrix_power(a, n):
    out = identity(len(a))
    for _ in range(n):
        out = mm(out, a)
    return out


def quadratic(a, b):
    return [a[i]*b[j]+(a[j]*b[i] if i != j else 0)
            for i, j in ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))]


def rows_at(forms, direction, s, a, b):
    if direction == 'early':
        transfer = [[s, 0, 0], [0, b-7*a, a], [0, -16*a, b]]
        shifted = [mm(pair, transfer) for pair in forms]
    else:
        assert direction == 'terminal'
        transfer = [[b, a], [-16*a, b-7*a]]
        shifted = [[[sum(transfer[i][k]*forms[k][j][z] for k in range(2))
                     for z in range(3)] for j in range(2)] for i in range(2)]
    return [[x+y for x, y in zip(quadratic([0, 1, 0], shifted[1][j]),
                                  quadratic([0, 0, 1], shifted[0][j]))]
            for j in range(2)]


def projections(rows):
    c, d = rows
    return [(c, d), (d, c), ([x+y for x, y in zip(c, d)], d),
            ([x-y for x, y in zip(c, d)], d)]


def polynomial_sum_of_products(size, terms):
    result = [0]*size
    for scalar, a, b in terms:
        assert len(a)+len(b)-1 <= size
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                result[i+j] += scalar*x*y
    return result


def eliminants(rows):
    (u, v), (w, z) = [([r[2], r[4]+7*r[5]],
                        [r[0]+r[5], r[1], r[3]-16*r[5]]) for r in rows]
    f = polynomial_sum_of_products(4, [(1, w, v), (-1, u, z)])
    g = polynomial_sum_of_products(5, [(1, v, v), (7, [0]+v, u),
                                       (16, [0, 0]+u, u), (-1, u, u)])
    cubic = u[1]**2*v[0]-u[0]*u[1]*v[1]+u[0]**2*v[2]
    return f, g, cubic


def sylvester(a, b):
    # Retain the nominal degrees even at a lower-degree specialization.
    m, n = len(a)-1, len(b)-1
    matrix = [[0]*(m+n) for _ in range(m+n)]
    for shift in range(n):
        matrix[shift][shift:shift+m+1] = a[::-1]
    for shift in range(m):
        matrix[n+shift][shift:shift+n+1] = b[::-1]
    return matrix


def determinant(matrix):
    a = [[Fraction(x) for x in row] for row in matrix]
    result = Fraction(1)
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[pivot], a[j] = a[j], a[pivot]
            result = -result
        result *= a[j][j]
        for i in range(j+1, len(a)):
            scale = a[i][j]/a[j][j]
            for k in range(j, len(a)):
                a[i][k] -= scale*a[j][k]
    assert result.denominator == 1
    return int(result)


def homogeneous(row, a, b):
    return sum(x*a**(len(row)-1-i)*b**i for i, x in enumerate(row))


def norm(a, b):
    return 16*a*a-7*a*b+b*b


def prime(n):
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    for divisor in range(5, isqrt(n)+1, 6):
        if n % divisor == 0 or n % (divisor+2) == 0:
            return False
    return True


def signed_targets(factors):
    divisors = {1}
    for p, exponent in factors:
        assert prime(p) and exponent > 0
        divisors = {d*p**e for d in divisors for e in range(exponent+1)}
    return sorted(x for d in divisors for x in (d, -d) if x % 8 == 5)


def recurrence_orbit(initial, modulus, recurrence, cap):
    state = tuple(x % modulus for x in initial)
    start, states, visited = state, [], set()
    while state not in visited:
        assert len(states) < cap
        visited.add(state)
        states.append(list(state))
        newest = sum(recurrence[-1-i]*state[i] for i in range(4)) % modulus
        state = (*state[1:], newest)
    assert state == start
    return states


def joint_controls(seeds, direction, offset):
    # Generate only the original two seed columns in n, then advance m
    # independently to each requested line-control point.
    columns = [[list(pair) for pair in row] for row in seeds]
    for n in range(3, 41):
        columns.append([[sum(c*columns[n-j-1][m][component]
                             for j, c in enumerate((-3, 12, 64)))
                         for component in range(2)] for m in range(2)])
    controls = []
    for k in range(33):
        n, m = (k, k+offset) if direction == 'terminal' else (k+offset, k)
        row = [list(pair) for pair in columns[n]]
        for index in range(2, m+1):
            row.append([-7*row[index-1][component]-16*row[index-2][component]
                        for component in range(2)])
        controls.append(row[m])
    return controls


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    frozen = json.loads((ROOT/CHECKPOINT).read_text())
    preserved = preserve_bindings(frozen)
    assert preserved == 704
    data = json.loads((ROOT/INPUT).read_text())
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    for path, expected in data['sources_sha256'].items():
        assert digest(path) == expected, path
    prerequisite = json.loads((ROOT/'results/joint_core_offsets.json').read_text())
    core = json.loads((ROOT/'results/joint_core_insertions.json').read_text())
    forms, seeds = data['m0_m1_forms'], data['joint_seed_rectangle']
    assert forms == prerequisite['m0_m1_forms'] == core['general_reduction']['m0_m1_coefficient_forms']
    assert seeds == prerequisite['joint_seed_rectangle'] == core['seed_rectangle_n0_to2_m0_to1']
    assert forms == [[[27392, -23939, -27403], [556288, -369786, 25238]],
                     [[123648, 606021, -23939], [-1751808, 2184694, -369786]]]
    assert all(pair[0] % 8 == 5 for row in seeds for pair in row)
    assert sum((-3, 12, 64)) % 8 == sum((-7, -16)) % 8 == 1
    assert [[[x % 3 for x in pair] for pair in row] for row in seeds] == [
        [[1, 0], [1, 0]], [[0, 1], [0, 1]], [[2, 2], [2, 2]]]
    assert sum((-7, -16)) % 3 == 1 and [x % 3 for x in (-3, 12, 64)] == [0, 0, 1]

    u, w = [[4, 0, 0], [0, -7, 1], [0, -16, 0]], [[0, 1], [-16, -7]]
    powers_u, powers_w = [matrix_power(u, i) for i in range(4)], [matrix_power(w, i) for i in range(3)]
    assert all(powers_u[3][i][j]+3*powers_u[2][i][j]-12*powers_u[1][i][j]-64*powers_u[0][i][j] == 0
               for i in range(3) for j in range(3))
    assert all(powers_w[2][i][j]+7*powers_w[1][i][j]+16*powers_w[0][i][j] == 0
               for i in range(2) for j in range(2))
    for n in range(3):
        vector = mm(powers_u[n], [[1], [0], [1]])
        assert [[sum(row[i]*vector[i][0] for i in range(3)) for row in pair] for pair in forms] == seeds[n]
    coordinates = ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))
    transfer = [quadratic(u[i], u[j]) for i, j in coordinates]
    assert transfer == data['quadratic_running_index_transfer'] == prerequisite['quadratic_transfer']
    recurrence = data['quartic_recurrence_newest_first']
    assert recurrence == [-11, -36, -2816, -65536] == prerequisite['quartic_recurrence_newest_first']
    characteristic = [65536, 2816, 36, 11, 1]
    powers = [matrix_power(transfer, i) for i in range(5)]
    operator = [[sum(characteristic[k]*powers[k][i][j] for k in range(5))
                 for j in range(6)] for i in range(6)]
    for direction in ('terminal', 'early'):
        a, b = 0, 1
        for h in range(2 if direction == 'terminal' else 3):
            rows = rows_at(forms, direction, 4**h, a, b)
            assert rows == prerequisite['offset_seed_coefficient_rows'][direction][h]
            assert mm(rows, operator) == [[0]*6, [0]*6]
            a, b = b-7*a, -16*a

    assert data['projection_order'] == ['C,D', 'D,C', 'C+D,D', 'C-D,D']
    constant = -2**112*3**2*5**5
    assert constant == data['common_resultant_constant']
    assert data['uniform_V_bounds'] == [23000000, 29000000]
    norm_row = [16, -7, 1]
    n_matrix = [quadratic([0, -7, 1], [0, -7, 1])[3:],
                quadratic([0, -7, 1], [0, -16, 0])[3:],
                quadratic([0, -16, 0], [0, -16, 0])[3:]]
    assert n_matrix == data['quadratic_sequence_transfer'] == [[49, -14, 1], [112, -16, 0], [256, 0, 0]]
    assert mm([norm_row], n_matrix) == [[16*x for x in norm_row]]
    assert data['quadratic_sequence_recurrence_newest_first'] == [33, -528, 4096]
    n_powers = [matrix_power(n_matrix, i) for i in range(4)]
    assert all(sum(c*n_powers[k][i][j] for k, c in enumerate((-4096, 528, -33, 1))) == 0
               for i in range(3) for j in range(3))

    # Polynomial identity checks: 15 terminal points suffice for degree 14;
    # 29 conic parameters suffice for degree 28. Cubic checks have lower degree.
    proof_checks = []
    structures = data['directions']
    assert [s['direction'] for s in structures] == ['terminal', 'early']
    for structure in structures:
        direction = structure['direction']
        vrow = structure['V_row_a2_ab_b2']
        expected_v = ([430260736, -194976496, 27908023] if direction == 'terminal'
                      else [432918391, -195735826, 27908023])
        assert vrow == expected_v
        cubics = structure['projection_cubic_rows_a3_a2b_ab2_b3']
        expanded = structure['expanded_resultants_a14_to_b14']
        assert len(cubics) == len(expanded) == 4
        assert all(len(row) == 4 for row in cubics) and all(len(row) == 15 for row in expanded)
        samples = ([(0, 1, t) for t in range(15)] if direction == 'terminal' else
                   [(t*t-7*t+16, 7-2*t, 16-t*t) for t in range(29)])
        boundary = [(1, 0, 1), (1, 0, -1)]
        for s, a, b in samples+boundary:
            if direction == 'early':
                assert s*s == norm(a, b)
                if a:
                    parameter = Fraction(b-s, a)
                    assert parameter.denominator == 1
                    scale = Fraction(a, 7-2*parameter)
                    assert s == scale*(parameter**2-7*parameter+16)
                    assert b == scale*(16-parameter**2)
            rows = rows_at(forms, direction, s, a, b)
            for projection, pair in enumerate(projections(rows)):
                f, g, j = eliminants(pair)
                assert j == homogeneous(cubics[projection], a, b)
                resultant = determinant(sylvester(f, g))
                assert resultant == homogeneous(expanded[projection], a, b)
                assert resultant == constant*norm(a, b)**3*j*j*homogeneous(vrow, a, b)
        proof_checks.append({'direction': direction, 'projected_identities': 4,
                             'interpolation_points_per_identity': len(samples),
                             'boundary_points_per_identity': len(boundary),
                             'polynomial_degree_bound': 14 if direction == 'terminal' else 28})

        pair_resultants = [determinant(sylvester(cubics[0], row)) for row in cubics[1:]]
        assert pair_resultants == structure['projection_pair_resultants']
        exponents = [215, 3, 7] if direction == 'terminal' else [237, 4, 7]
        common = gcd(*pair_resultants)
        assert exponents == structure['gcd_prime_exponents_2_3_5']
        assert common == structure['projection_pair_resultant_gcd'] == prod(p**e for p, e in zip((2, 3, 5), exponents))
        assert all(pair_resultants)
        assert cubics[0][-1] % 5 == 2
        residues25 = [[homogeneous(row, 1, t) % 25 for row in cubics] for t in range(25)]
        roots25 = [t for t, row in enumerate(residues25) if row == [0]*4]
        assert residues25 == structure['projective_residues_mod25']
        assert roots25 == structure['common_projective_zeros_mod25'] == [1, 6, 11, 16, 21]
        assert all(norm(1, t) % 5 == (t-1)**2 % 5 for t in range(25))
        assert all(norm(1, t) % 5 == 0 for t in roots25)
        a, b, seen = 0, 1, set()
        assert len(structure['coordinate_cycle_mod5']) == 10
        for h, saved in enumerate(structure['coordinate_cycle_mod5']):
            assert (a, b) not in seen and norm(a, b) % 5 == 1
            seen.add((a, b))
            residues = [homogeneous(row, a, b) % 5 for row in cubics]
            assert saved == {'h': h, 'a_b': [a, b], 'cubic_residues': residues}
            assert (residues == [0]*4) == (h % 5 == 4)
            a, b = (b-7*a) % 5, -16*a % 5
        assert (a, b) == (0, 1)
        margin = 4*vrow[0]*vrow[2]-vrow[1]**2
        assert vrow[0] > 0 and margin == data['common_positive_quadratic_discriminant_margin'] == 10015072072701696
        for saved, bound, sign, expected_margin in zip(structure['strict_quadratic_margins'],
                (23000000, 29000000), (1, -1), (67906216701696, 82993384701696)):
            row = [sign*(x-bound*y) for x, y in zip(vrow, norm_row)]
            assert row[0] > 0 and 4*row[0]*row[2]-row[1]**2 == expected_margin
            assert saved == {'bound': bound, 'sign': sign, 'row': row,
                             'four_ac_minus_b_squared': expected_margin}
        assert len(structure['strict_quadratic_margins']) == 2
        a, b, values = 0, 1, []
        assert len(structure['finite_offset_controls_h0_to32']) == 33
        for h, saved in enumerate(structure['finite_offset_controls_h0_to32']):
            assert norm(a, b) == 16**h
            value = homogeneous(vrow, a, b)
            assert 23000000*16**h < value < 29000000*16**h
            projection_values = [homogeneous(row, a, b) for row in cubics]
            assert saved == {'h': h, 'a_b': [a, b], 'V': value, 'projection_cubics': projection_values}
            g = gcd(*projection_values)
            assert g > 0
            for p in (2, 3):
                while g % p == 0:
                    g //= p
            assert g == 5**(h % 5 == 4)
            values.append(value)
            if h >= 3:
                assert value == 33*values[-2]-528*values[-3]+4096*values[-4]
            a, b = b-7*a, -16*a
        assert values[:3] == ([27908023, 430260736, 6389862400] if direction == 'terminal'
                             else [27908023, 432918391, 6435042535])
    vt = structures[0]['V_row_a2_ab_b2']
    assert [vt[0]+7*vt[1]+49*vt[2], -vt[1]-14*vt[2], vt[2]] == structures[1]['V_row_a2_ab_b2']

    budgets = data['budgets']
    assert budgets == {'offsets_fully_classified': [3, 4, 5, 6, 7, 8],
        'coefficient_prime_upper_bound_exclusive': 500, 'orbit_transition_cap': 1000000,
        'finite_running_index_control_maximum': 32, 'finite_offset_control_maximum': 32,
        'symbolic_identity_offset_cutoff': None, 'larger_joint_rectangle_run': False,
        'base_1634_trajectory_extended': False, 'gpu_search_run': False}
    lines = data['twelve_offset_exclusions']
    assert [(line['direction'], line['offset']) for line in lines] == [
        (direction, h) for direction in ('terminal', 'early') for h in range(3, 9)]
    total_targets = total_orbits = total_states = total_scanned = 0
    summaries = []
    for line in lines:
        direction, h = line['direction'], line['offset']
        structure = structures[direction == 'early']
        a, b = 0, 1
        for _ in range(h):
            a, b = b-7*a, -16*a
        assert line['coefficient_rows'] == rows_at(forms, direction, 4**h, a, b)
        value = homogeneous(structure['V_row_a2_ab_b2'], a, b)
        bound = raw_bound = 5**(5+2*(h % 5 == 4))*value
        assert line['V'] == value and line['raw_divisor_bound'] == raw_bound
        for p in (2, 3):
            while bound % p == 0:
                bound //= p
        assert bound == line['necessary_divisor_bound']
        assert raw_bound//bound == line['removed_2_3_factor']
        factors = sorted((int(p), exponent) for p, exponent in line['factorization'].items())
        assert all(isinstance(e, int) for _, e in factors)
        assert prod(p**e for p, e in factors) == bound
        targets = signed_targets(factors)
        assert targets == line['necessary_targets']
        controls = joint_controls(seeds, direction, h)
        assert controls == line['finite_controls_k0_to32'] and controls[:4] == line['initial_pairs']
        assert all(c % 8 == 5 and d % c for c, d in controls)
        for k in range(4, 33):
            assert controls[k] == [sum(recurrence[j]*controls[k-1-j][component] for j in range(4))
                                   for component in range(2)]
        remaining, saved_index, scanned_count = set(targets), 0, 0
        exclusions = line['complete_excluding_orbits']
        scanned = line['actual_scanned_primes_and_periods']
        assert scanned and [x['modulus'] for x in scanned] == [p for p in range(3, scanned[-1]['modulus']+1) if prime(p)]
        for entry in scanned:
            p = entry['modulus']
            assert remaining and p < 500
            states = recurrence_orbit([pair[0] for pair in controls[:4]], p, recurrence, 1000000)
            assert entry == {'modulus': p, 'period': len(states)}
            residues = {state[0] for state in states}
            after = {target for target in remaining if target % p in residues}
            if after != remaining:
                saved = exclusions[saved_index]
                assert saved == {'modulus': p, 'period': len(states), 'states': states,
                                 'closing_state': states[0],
                                 'eliminated_targets': sorted(remaining-after),
                                 'remaining_targets': sorted(after)}
                saved_index += 1
                total_states += len(states)
            remaining = after
            scanned_count += 1
        assert not remaining and saved_index == len(exclusions) and line['all_k_excluded'] is True
        total_targets += len(targets)
        total_orbits += len(exclusions)
        total_scanned += scanned_count
        summaries.append({'direction': direction, 'offset': h, 'signed_targets': len(targets),
                          'complete_excluding_orbits': len(exclusions),
                          'complete_excluding_states': sum(o['period'] for o in exclusions),
                          'actual_scanned_primes': scanned_count, 'all_k_excluded': True})
    assert (total_targets, total_orbits, total_states) == (300, 51, 915)
    assert data['all_joint_pairs_classified'] is False
    sources = [INPUT, CHECKPOINT, 'scripts/joint_offset_resultants_validate.py',
               *data['sources_sha256']]
    report = {'status': 'all_offset_projection_factor_removal_and_twelve_exclusions_independently_verified',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': preserved,
        'verification_method': 'Degree-bounded conic interpolation with exact rational Gaussian determinants; original joint recurrences; complete modular orbit replay.',
        'all_offset_factorization_checks': proof_checks,
        'all_offset_quartic_recurrence_operator_verified': True,
        'projection_gcd_prime_support_and_exact_five_valuation_verified': True,
        'positive_quadratic_forms_and_uniform_bounds_verified': True,
        'quadratic_sequence_operator_recurrence_verified': True,
        'complete_lines': len(lines), 'signed_divisor_targets': total_targets,
        'complete_excluding_orbits': total_orbits, 'complete_excluding_states': total_states,
        'actual_scanned_prime_orbits_replayed': total_scanned,
        'line_summaries': summaries, 'all_joint_pairs_classified': False,
        'sources_sha256': {path: digest(path) for path in dict.fromkeys(sources)}}
    output = ROOT/'results/joint_offset_resultants_validation.json'
    output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key: report[key] for key in ('status', 'preserved_non_overview_bindings',
          'complete_lines', 'signed_divisor_targets', 'complete_excluding_orbits', 'complete_excluding_states')}))


if __name__ == '__main__':
    main()
