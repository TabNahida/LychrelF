"""Independently replay joint torus certificates using ordinary matrices."""

from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INPUT = 'results/joint_torus_annihilators.json'
CHECKPOINT = 'results/resolution_checkpoint_verification.json'
CHECKPOINT_SHA = 'a4c3fbd3b4ea9b0b521c777ee9eeafef507928d35541f44f866bc3ea7464a2ec'
IDENTITY = [[1, 0], [0, 1]]
M = [[-7, 1], [-16, 0]]


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def preserve(obj):
    if isinstance(obj, list):
        return sum(preserve(item) for item in obj)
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


def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def verify_primes(records):
    proved = {p for p in range(2, 1001) if trial_prime(p)}
    assert len(records) == 52
    assert [r['n'] for r in records] == sorted({r['n'] for r in records})
    for record in records:
        n, w = record['n'], record['witness']
        factors = {int(p): e for p, e in record['n_minus_one_factorization'].items()}
        assert n > 1000 and 1 < w < n
        assert factors and all(p in proved and isinstance(e, int) and e > 0 for p, e in factors.items())
        assert prod(p**e for p, e in factors.items()) == n-1
        assert pow(w, n-1, n) == 1
        gs = [gcd(n, pow(w, (n-1)//q, n)-1) for q in factors]
        assert gs == record['factor_order_gcds'] == [1]*len(factors)
        proved.add(n)
    return proved


def mm(a, b, modulus=None):
    out = [[sum(a[i][k]*b[k][j] for k in range(len(b)))
            for j in range(len(b[0]))] for i in range(len(a))]
    return [[x % modulus for x in row] for row in out] if modulus else out


def mpow(a, exponent, modulus=None):
    out = [[int(i == j) for j in range(len(a))] for i in range(len(a))]
    for bit in bin(exponent)[2:]:
        out = mm(out, out, modulus)
        if bit == '1':
            out = mm(out, a, modulus)
    return out


def determinant(a):
    return a[0][0]*a[1][1]-a[1][0]*a[0][1]


def point_matrix(pair, modulus):
    u, v = pair
    assert isinstance(u, int) and isinstance(v, int) and 0 <= u < modulus and 0 <= v < modulus
    return [[(u*M[i][j]+v*IDENTITY[i][j]) % modulus for j in range(2)] for i in range(2)]


def euler(value, p):
    return pow(value % p, (p-1)//2, p)


def coefficients_of_product(a, b):
    # Expand in a polynomial dictionary instead of the producer's six-term formula.
    out = {}
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            monomial = [0, 0, 0]
            monomial[i] += 1
            monomial[j] += 1
            key = tuple(monomial)
            out[key] = out.get(key, 0)+ai*bj
    return out


def verify_all_offset_recurrence(core):
    forms, seeds = core['m0_m1_forms'], core['joint_seed_rectangle']
    u, w = [[4, 0, 0], [0, -7, 1], [0, -16, 0]], [[0, 1], [-16, -7]]
    assert u == core['basis_transfer'] and w == core['terminal_transfer']
    for matrix, characteristic in ((u, [-64, -12, 3, 1]), (w, [16, 7, 1])):
        powers = [mpow(matrix, k) for k in range(len(characteristic))]
        assert all(sum(c*powers[k][i][j] for k, c in enumerate(characteristic)) == 0
                   for i in range(len(matrix)) for j in range(len(matrix)))
    for n in range(3):
        vector = mm(mpow(u, n), [[1], [0], [1]])
        assert [[sum(row[i]*vector[i][0] for i in range(3)) for row in pair] for pair in forms] == seeds[n]
    # The seed residue patterns and recurrence identities prove these for all n,m.
    assert all(pair[0] % 8 == 5 for row in seeds for pair in row)
    assert sum((-3, 12, 64)) % 8 == sum((-7, -16)) % 8 == 1
    assert [[[x % 3 for x in pair] for pair in row] for row in seeds] == [
        [[1, 0], [1, 0]], [[0, 1], [0, 1]], [[2, 2], [2, 2]]]
    assert sum((-7, -16)) % 3 == 1 and [x % 3 for x in (-3, 12, 64)] == [0, 0, 1]
    order = [(2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2)]
    pairs = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
    transfer = [[coefficients_of_product(u[i], u[j])[key] for key in order] for i, j in pairs]
    assert transfer == core['quadratic_transfer']
    powers = [mpow(transfer, k) for k in range(5)]
    operator = [[sum(c*powers[k][i][j] for k, c in enumerate((65536, 2816, 36, 11, 1)))
                 for j in range(6)] for i in range(6)]
    # Offset coefficient rows are linear in (4^h,a_h,b_h). Prove their
    # annihilation on the three formal basis vectors, hence at every offset.
    checks = 0
    for direction in ('terminal', 'early'):
        for s, a, b in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
            if direction == 'early':
                shift = [[s, 0, 0], [0, b-7*a, a], [0, -16*a, b]]
                shifted = [mm(pair, shift) for pair in forms]
            else:
                shift = [[b, a], [-16*a, b-7*a]]
                shifted = [[[sum(shift[i][k]*forms[k][j][z] for k in range(2))
                             for z in range(3)] for j in range(2)] for i in range(2)]
            rows = []
            for j in range(2):
                left = coefficients_of_product([0, 1, 0], shifted[1][j])
                right = coefficients_of_product([0, 0, 1], shifted[0][j])
                rows.append([left[key]+right[key] for key in order])
            assert mm(rows, operator) == [[0]*6, [0]*6]
            checks += 1
    return checks


def verify_algebra(data, originals, five):
    cforms = [row[0] for row in originals]
    eforms = [[Fraction(row[1][i]-4*row[0][i], 5) for i in range(3)] for row in originals]
    assert all(x.denominator == 1 for row in eforms for x in row)
    eforms = [[int(x) for x in row] for row in eforms]
    assert cforms == data['normalized_C_forms'] == five['normalized_C_forms']
    assert eforms == data['normalized_E_forms'] == five['integral_E_forms']
    first, second = coefficients_of_product(cforms[0], eforms[1]), coefficients_of_product(cforms[1], eforms[0])
    det = {k: first[k]-second[k] for k in first}
    order = [(2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2)]
    values = [det[k] for k in order]
    assert values == data['determinant_coefficients_s2_su_sv_u2_uv_v2']
    assert values[3:] == [2**31*16, -2**31*7, 2**31]
    reduced = [Fraction(values[0]+2**31, 2**20), Fraction(values[1], 2**20), Fraction(values[2], 2**20)]
    assert reduced == data['determinant_over_2_to20_on_norm_conic'] == [-20224, -36167, 9169]
    a, b, denominator = -reduced[1], -reduced[0], reduced[2]
    elimination = [16*denominator**2-7*denominator*a+a*a,
                   -7*denominator*b+2*a*b, b*b-denominator**2]
    quadratic = [110624768, 54948608, 108313205]
    assert elimination == [3*x for x in quadratic]
    assert quadratic == data['elimination_quadratic_u2_u_1']
    assert quadratic[1]**2-4*quadratic[0]*quadratic[2] == data['quadratic_discriminant'] == -8151*2347264**2
    assert 9169 == 53*173 and quadratic[0] == 2**19*211
    m2 = mm(M, M)
    assert all(m2[i][j]+7*M[i][j]+16*IDENTITY[i][j] == 0 for i in range(2) for j in range(2))
    s = [[Fraction(M[i][j]+4*IDENTITY[i][j], 2) for j in range(2)] for i in range(2)]
    r = [[Fraction(x, 4) for x in row] for row in M]
    assert mm(s, s) == r and determinant(s) == determinant(r) == 1
    assert data['square_root_of_generator_coordinates'] == ['1/2', '2']
    # The product of trace+2 over the two n points is an optional exact diagnostic.
    alpha, beta = Fraction(2*36167, 9169)-7, Fraction(2*20224, 9169)+2
    root_sum, root_product = Fraction(-quadratic[1], quadratic[0]), Fraction(quadratic[2], quadratic[0])
    diagnostic = alpha*alpha*root_product+alpha*beta*root_sum+beta*beta
    assert diagnostic == Fraction(4319742245, 110624768)
    assert diagnostic == Fraction(5*(7*13*17*19)**2, 2**19*211)
    return cforms, eforms


def verify_torus(saved, proved, cforms, eforms):
    p = saved['prime']
    assert p in proved and gcd(p, 2*3*5*11*13*19*53*173*211*2347264) == 1
    r = [[x*pow(4, -1, p) % p for x in row] for row in M]
    chi = euler(-15, p)
    chi = -1 if chi == p-1 else chi
    assert chi in (-1, 1) and saved['minus_15_legendre'] == chi
    initial = p-chi
    assert saved['initial_exponent'] == initial and mpow(r, initial, p) == IDENTITY
    exponent, chain = initial, []
    for q in range(2, 500):
        if not trial_prime(q):
            continue
        while exponent % q == 0 and mpow(r, exponent//q, p) == IDENTITY:
            chain.append({'divisor': q, 'before': exponent, 'after': exponent//q})
            exponent //= q
    assert chain == saved['annihilator_reduction_chain'] and exponent == saved['annihilator']
    assert exponent > 0 and mpow(r, exponent, p) == IDENTITY
    assert saved['generator_annihilator_power'] == [0, 1]
    radical = saved['minus_8151_square_root']
    assert isinstance(radical, int) and 0 < radical <= p//2 and radical*radical % p == -8151 % p
    roots = sorted({(-54948608+sign*2347264*radical)*pow(221249536, -1, p) % p for sign in (-1, 1)})
    # A degree-two polynomial with a unit leading coefficient and two distinct
    # roots has exactly these roots. The linear equation then determines v.
    assert len(roots) == 2 and len(saved['n_candidates']) == 2
    assert [point['coordinates'][0] for point in saved['n_candidates']] == roots
    surviving, weak_n, weak_norm, weak_both = [], False, False, False
    pair_count = 0
    for u, point in zip(roots, saved['n_candidates']):
        v = (20224+36167*u)*pow(9169, -1, p) % p
        assert point['coordinates'] == [u, v]
        assert (110624768*u*u+54948608*u+108313205) % p == 0
        n_matrix = point_matrix([u, v], p)
        assert determinant(n_matrix) % p == 1
        c0, c1 = [sum(a*b for a, b in zip(row, (1, u, v))) % p for row in cforms]
        e0, e1 = [sum(a*b for a, b in zip(row, (1, u, v))) % p for row in eforms]
        assert point['C_row'] == [c0, c1] and point['E_row'] == [e0, e1]
        assert (c0, c1) != (0, 0) and (c0*e1-c1*e0) % p == 0
        kernel = [c0, -c1 % p]
        a = determinant(point_matrix(kernel, p)) % p
        legendre = euler(a, p)
        assert point['kernel_norm'] == a and point['kernel_norm_euler'] == legendre
        n_trace = n_matrix[0][0]+n_matrix[1][1]+2
        n_square = euler(n_trace, p) in (0, 1)
        assert point['trace_plus_two_euler'] == euler(n_trace, p)
        assert mpow(n_matrix, exponent, p) == point_matrix(point['annihilator_power'], p)
        n_ok = mpow(n_matrix, exponent, p) == IDENTITY
        expected_ms = []
        if legendre == 1:
            a_root = point['kernel_norm_square_root']
            assert isinstance(a_root, int) and 0 < a_root <= p//2 and a_root*a_root % p == a
            expected_ms = [[sign*c0*pow(a_root, -1, p) % p, -sign*c1*pow(a_root, -1, p) % p]
                           for sign in (-1, 1)]
            assert expected_ms[0] != expected_ms[1]
        else:
            assert legendre in (0, p-1) and point['kernel_norm_square_root'] is None
        assert [m['coordinates'] for m in point['m_candidates']] == expected_ms
        weak_n |= n_square
        weak_norm |= n_square and bool(expected_ms)
        for mp in point['m_candidates']:
            pair_count += 1
            x, y = mp['coordinates']
            m_matrix = point_matrix([x, y], p)
            assert determinant(m_matrix) % p == 1
            assert (x*c1+y*c0) % p == 0 and (x*e1+y*e0) % p == 0
            trace_euler = euler(m_matrix[0][0]+m_matrix[1][1]+2, p)
            assert mp['trace_plus_two_euler'] == trace_euler
            weak_both |= n_square and trace_euler in (0, 1)
            result = mpow(m_matrix, exponent, p)
            assert result == point_matrix(mp['annihilator_power'], p)
            if n_ok and result == IDENTITY:
                surviving.append([[u, v], [x, y]])
    assert pair_count <= 4
    assert saved['weak_filter_survival'] == {'n_square': weak_n, 'n_square_and_m_norm': weak_norm, 'both_square': weak_both}
    assert surviving == saved['annihilator_surviving_pairs']
    assert saved['globally_forbidden'] is (not surviving)
    return pair_count


def original_controls(seeds, direction, h):
    # Build the original joint recurrences through n=48, not through n=44.
    columns = [[pair[:] for pair in row] for row in seeds]
    for n in range(3, 33+h):
        columns.append([[sum(c*columns[n-j-1][m][z] for j, c in enumerate((-3, 12, 64)))
                         for z in range(2)] for m in range(2)])
    controls = []
    for k in range(33):
        n, m = (k, k+h) if direction == 'terminal' else (k+h, k)
        row = [pair[:] for pair in columns[n]]
        for _ in range(2, m+1):
            row.append([-7*row[-1][z]-16*row[-2][z] for z in range(2)])
        controls.append(row[m])
    return controls


def valuation(n, p):
    assert n
    exponent = 0
    while n % p == 0:
        n //= p
        exponent += 1
    return exponent


def factor_map(record):
    return {int(p): e for p, e in record.items()}


def signed_divisors(factors):
    positive = {1}
    for p, exponent in factors.items():
        positive = {d*p**e for d in positive for e in range(exponent+1)}
    return sorted(t for d in positive for t in (d, -d) if t % 8 == 5)


def verify_scan(saved, targets, initial):
    remaining, witness_index, all_periods, excluding_states = set(targets), 0, [], 0
    scanned = saved['scanned_primes_and_periods']
    assert scanned and [r['modulus'] for r in scanned] == [p for p in range(3, scanned[-1]['modulus']+1) if trial_prime(p)]
    for record in scanned:
        p = record['modulus']
        assert p < 500 and remaining
        start = tuple(x % p for x in initial)
        state, seen, orbit = start, set(), []
        while state not in seen:
            assert len(orbit) < 1000000
            seen.add(state)
            orbit.append(list(state))
            a, b, c, d = state
            state = (b, c, d, (-65536*a-2816*b-36*c-11*d) % p)
        assert state == start and len(orbit) == record['period']
        all_periods.append(len(orbit))
        residues = {r[0] for r in orbit}
        after = {t for t in remaining if t % p in residues}
        if after != remaining:
            certificate = {'modulus': p, 'states': orbit, 'eliminated_targets': sorted(remaining-after), 'remaining_targets': sorted(after)}
            assert saved['excluding_orbits'][witness_index] == certificate
            witness_index += 1
            excluding_states += len(orbit)
        remaining = after
    assert len(saved['excluding_orbits']) == witness_index
    assert sorted(remaining) == saved['remaining_targets'] == []
    return witness_index, excluding_states, sum(all_periods), max(all_periods)


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    assert preserved == 801
    data = json.loads((ROOT/INPUT).read_text())
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    for path, expected in data['sources_sha256'].items():
        assert digest(path) == expected, path
    core = json.loads((ROOT/'results/joint_core_offsets.json').read_text())
    algebra = json.loads((ROOT/'results/joint_offset_resultants.json').read_text())
    old = json.loads((ROOT/'results/joint_offset_arithmetic.json').read_text())
    five = json.loads((ROOT/'results/joint_five_adic_centers.json').read_text())
    five_validation = json.loads((ROOT/'results/joint_five_adic_centers_validation.json').read_text())
    algebra_validation = json.loads((ROOT/'results/joint_offset_resultants_validation.json').read_text())
    assert five_validation['uniform_integer_center_divisor_bound'] == 'C divides 5*V_h'
    assert five_validation['all_depth_offset_root_identification_and_exact_maximum_verified'] is True
    assert five_validation['sources_sha256']['results/joint_five_adic_centers.json'] == digest('results/joint_five_adic_centers.json')
    assert algebra_validation['all_offset_quartic_recurrence_operator_verified'] is True
    assert algebra_validation['sources_sha256']['results/joint_offset_resultants.json'] == digest('results/joint_offset_resultants.json')
    assert core['m0_m1_forms'] == algebra['m0_m1_forms'] and core['joint_seed_rectangle'] == algebra['joint_seed_rectangle']
    assert core['quartic_recurrence_newest_first'] == [-11, -36, -2816, -65536]
    recurrence_basis_checks = verify_all_offset_recurrence(core)
    cforms, eforms = verify_algebra(data, core['m0_m1_forms'], five)
    proved = verify_primes(data['prime_certificates'])
    uniform = data['uniform_prime_certificates']
    assert len(uniform) == 25 and [r['prime'] for r in uniform] == sorted({r['prime'] for r in uniform})
    pair_count = sum(verify_torus(r, proved, cforms, eforms) for r in uniform)
    forbidden = {r['prime'] for r in uniform if r['globally_forbidden']}
    assert sorted(forbidden) == data['globally_forbidden_primes'] and len(forbidden) == 16
    assert data['primes_unresolved_by_annihilator'] == sorted({r['prime'] for r in uniform}-forbidden)
    weak_counts = {key: sum(not r['weak_filter_survival'][key] for r in uniform)
                   for key in ('n_square', 'n_square_and_m_norm', 'both_square')}
    assert weak_counts == data['weak_filter_exclusion_counts'] == {'n_square': 5, 'n_square_and_m_norm': 9, 'both_square': 10}
    lines = data['eight_offset_exclusions']
    assert [(r['direction'], r['offset']) for r in lines] == [(direction, h) for direction in ('terminal', 'early') for h in range(13, 17)]
    all_factors, scan_totals, before, after, per_line = set(), [0, 0, 0, 0], 0, 0, []
    for line in lines:
        direction, h = line['direction'], line['offset']
        row = next(r['V_row_a2_ab_b2'] for r in algebra['directions'] if r['direction'] == direction)
        mat = IDENTITY
        for _ in range(h):
            mat = mm(mat, M)
        a, b = mat[0][1], mat[1][1]
        v = row[0]*a*a+row[1]*a*b+row[2]*b*b
        assert v == line['V'] and v != 0
        v5 = valuation(v, 5)
        cap = 1+v5 if h % 5 == (3 if direction == 'terminal' else 2) else 1
        assert line['V_valuation_at_five'] == v5 and line['five_valuation_cap'] == cap
        inherited = next(r for r in five['offset_maximum_controls_h0_to32'] if r['direction'] == direction and r['h'] == h)
        assert inherited['V_valuation'] == v5 and inherited['exact_maximum_common_valuation'] == cap
        bound = 5*abs(v)
        removed = {p: valuation(bound, p) for p in (2, 3)}
        assert factor_map(line['removed_two_three_valuations_from_5V']) == removed
        for p, e in removed.items():
            bound //= p**e
        bound //= 5**max(0, valuation(bound, 5)-cap)
        factors = factor_map(line['sharp_factorization_before_torus'])
        assert all(p in proved and isinstance(e, int) and e > 0 for p, e in factors.items())
        assert prod(p**e for p, e in factors.items()) == bound == line['sharp_bound_before_torus']
        all_factors.update(factors)
        reduced = {p: e for p, e in factors.items() if p not in forbidden}
        assert factor_map(line['globally_removed_prime_powers']) == {p: e for p, e in factors.items() if p in forbidden}
        assert factor_map(line['reduced_factorization']) == reduced
        assert line['reduced_bound'] == prod(p**e for p, e in reduced.items())
        old_targets, targets = signed_divisors(factors), signed_divisors(reduced)
        assert old_targets == line['targets_before_torus'] and targets == line['targets_after_torus']
        before += len(old_targets)
        after += len(targets)
        per_line.append(len(targets))
        controls = original_controls(core['joint_seed_rectangle'], direction, h)
        assert controls == line['finite_controls_k0_to32']
        assert all(c % 8 == 5 and d % c for c, d in controls)
        assert all(controls[k][j] == -11*controls[k-1][j]-36*controls[k-2][j]-2816*controls[k-3][j]-65536*controls[k-4][j]
                   for k in range(4, 33) for j in range(2))
        counts = verify_scan(line['complete_C_only_scan'], targets, [r[0] for r in controls[:4]])
        scan_totals = [scan_totals[i]+counts[i] for i in range(3)]+[max(scan_totals[3], counts[3])]
        assert line['all_k_excluded'] is True
    assert all_factors-{5, 11, 13} == {r['prime'] for r in uniform}
    assert (before, after, per_line) == (118, 31, [2, 4, 8, 2, 4, 2, 8, 1])
    assert scan_totals[:2] == [18, 246]
    assert old['remaining_region'].replace('>=13', '>=17') == data['remaining_region']
    assert data['all_joint_pairs_classified'] is False
    assert data['budgets'] == {'new_offsets': [13, 14, 15, 16], 'odd_prime_upper_bound_exclusive': 500,
        'orbit_transition_cap': 1000000, 'annihilator_trial_divisor_upper_bound_exclusive': 500,
        'finite_running_index_control_maximum': 32, 'new_integer_rectangle_scan': False,
        'base_1634_trajectory_extended': False, 'exact_group_orders_required': False}
    paths = [INPUT, 'scripts/joint_torus_annihilators_validate.py', *data['sources_sha256']]
    report = {'status': 'joint_torus_annihilators_and_eight_complete_lines_independently_verified',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': preserved,
        'exact_determinant_line_and_quadratic_elimination_verified': True,
        'complete_algebraic_n_and_m_candidate_sets_verified': True,
        'generator_and_candidate_powers_verified_by_independent_matrices': True,
        'uniform_prime_exclusions': len(forbidden), 'primes_unresolved_by_this_test': 9,
        'algebraic_n_points_checked': 2*len(uniform), 'joint_algebraic_pairs_checked': pair_count,
        'recursive_nonleaf_primality_certificates': len(data['prime_certificates']),
        'weak_filter_exclusion_counts': weak_counts,
        'sharp_five_adic_and_uniform_divisor_bounds_bound_to_frozen_proofs': True,
        'all_offset_quartic_operator_formal_basis_checks': recurrence_basis_checks,
        'all_index_mod8_and_mod3_recurrence_invariants_verified': True,
        'complete_offset_lines_excluded': len(lines), 'signed_targets_before_torus': before,
        'signed_targets_after_torus': after, 'targets_per_line': per_line,
        'excluding_orbits_replayed': scan_totals[0], 'excluding_states_replayed': scan_totals[1],
        'all_scanned_states_replayed': scan_totals[2], 'maximum_scanned_period': scan_totals[3],
        'original_joint_recurrence_control_pairs_checked': 33*len(lines),
        'maximum_original_index_checked': 48, 'all_joint_pairs_classified': False,
        'sources_sha256': {path: digest(path) for path in paths}}
    (ROOT/'results/joint_torus_annihilators_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'sources_sha256'}))


if __name__ == '__main__':
    main()
