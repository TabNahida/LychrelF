"""Independent verification of the joint-offset arithmetic package."""

from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INPUT = 'results/joint_offset_arithmetic.json'
CHECKPOINT = 'results/frontier_checkpoint_verification.json'
CHECKPOINT_SHA = '9ba53290d8cd0243bb136b26055c046fcad92251ef6ee878e71df782b5f73454'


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
    return n >= 2 and all(n % k for k in range(2, isqrt(n)+1))


def matmul(a, b, modulus=None):
    out = [[sum(a[i][k]*b[k][j] for k in range(len(b)))
            for j in range(len(b[0]))] for i in range(len(a))]
    if modulus:
        out = [[x % modulus for x in row] for row in out]
    return out


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def linear_power(a, n, modulus=None):
    out = identity(len(a))
    for _ in range(n):
        out = matmul(out, a, modulus)
    return out


def pair_product(left, right, modulus=None):
    # Independent exponentiation in Z[x]/(x^2+7*x+16), with pair a*x+b.
    a, b = left
    c, d = right
    out = (-7*a*c+a*d+b*c, b*d-16*a*c)
    return tuple(x % modulus for x in out) if modulus else out


def offset_coordinates(h, modulus=None):
    out, factor = (0, 1), (1, 0)
    for bit in bin(h)[2:]:
        out = pair_product(out, out, modulus)
        if bit == '1':
            out = pair_product(out, factor, modulus)
    return out


def form(row, z):
    a, b = z
    return row[0]*a*a+row[1]*a*b+row[2]*b*b


def verify_primes(records):
    proved = {n for n in range(2, 1001) if trial_prime(n)}
    assert len(records) == 39 and [x['n'] for x in records] == sorted({x['n'] for x in records})
    for record in records:
        n, w = record['n'], record['witness']
        factors = {int(p): e for p, e in record['n_minus_one_factorization'].items()}
        assert n > 1000 and factors and 1 < w < n
        assert all(p in proved and isinstance(e, int) and e > 0 for p, e in factors.items())
        assert prod(p**e for p, e in factors.items()) == n-1
        assert pow(w, n-1, n) == 1
        order_gcds = []
        for p in factors:
            remainder = pow(w, (n-1)//p, n)
            order_gcds.append(gcd(n, remainder-1))
        assert order_gcds == record['factor_order_gcds'] == [1]*len(factors)
        proved.add(n)
    return proved


def quotient_from_forms(forms, modulus):
    period, state = 2*modulus, [1, 0, 1]
    m_coordinates = [(0, 1)]
    for _ in range(1, period):
        a, b = m_coordinates[-1]
        m_coordinates.append(((b-7*a) % modulus, -16*a % modulus))
    hits, raw = [], bytearray()
    for n in range(period):
        fixed = [[sum(x*y for x, y in zip(row, state)) % modulus for row in matrix] for matrix in forms]
        for m, (a, b) in enumerate(m_coordinates):
            pair = [(a*fixed[1][j]+b*fixed[0][j]) % modulus for j in range(2)]
            raw.extend(pair)
            if not any(pair):
                hits.append([n, m])
        s, a, b = state
        state = [4*s % modulus, (b-7*a) % modulus, -16*a % modulus]
    assert state == [1, 0, 1]
    return hits, sha256(raw).hexdigest()


def original_joint_controls(seeds, direction, offset):
    columns = [[pair[:] for pair in row] for row in seeds]
    for n in range(3, 45):
        columns.append([[sum(c*columns[n-j-1][m][z] for j, c in enumerate((-3, 12, 64)))
                         for z in range(2)] for m in range(2)])
    values = []
    for k in range(33):
        n, m = (k, k+offset) if direction == 'terminal' else (k+offset, k)
        row = [pair[:] for pair in columns[n]]
        for index in range(2, m+1):
            row.append([-7*row[-1][z]-16*row[-2][z] for z in range(2)])
        values.append(row[m])
    return values


def complete_orbit(initial, modulus):
    start = tuple(x % modulus for x in initial)
    seen, output, state = set(), [], start
    while state not in seen:
        assert len(output) < 1000000
        seen.add(state)
        output.append(list(state))
        a, b, c, d = state
        state = (b, c, d, (-65536*a-2816*b-36*c-11*d) % modulus)
    assert state == start
    return output


def divisors(factors):
    out = {1}
    for p, exponent in factors.items():
        out = {d*p**e for d in out for e in range(exponent+1)}
    return sorted(t for d in out for t in (d, -d) if t % 8 == 5)


def check_scan(record, candidates, initial):
    remaining, used, states_count = set(candidates), 0, 0
    scanned = record['scanned_primes_and_periods']
    assert scanned and [x['modulus'] for x in scanned] == [p for p in range(3, scanned[-1]['modulus']+1) if trial_prime(p)]
    for saved in scanned:
        p = saved['modulus']
        assert remaining and p < 500
        states = complete_orbit(initial, p)
        assert saved['period'] == len(states)
        possible = {state[0] for state in states}
        survivors = {target for target in remaining if target % p in possible}
        if survivors != remaining:
            witness = record['excluding_orbits'][used]
            assert witness == {'modulus': p, 'states': states,
                               'eliminated_targets': sorted(remaining-survivors), 'remaining_targets': sorted(survivors)}
            used += 1
            states_count += len(states)
        remaining = survivors
    assert len(record['excluding_orbits']) == used and sorted(remaining) == record['remaining_targets']
    if remaining:
        assert scanned[-1]['modulus'] == 499 and len(scanned) == 94
    return used, states_count


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    assert preserved == 735
    data = json.loads((ROOT/INPUT).read_text())
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    for path, expected in data['sources_sha256'].items():
        assert digest(path) == expected, path
    prior = json.loads((ROOT/'results/joint_offset_resultants.json').read_text())
    validation = json.loads((ROOT/'results/joint_offset_resultants_validation.json').read_text())
    assert validation['all_offset_quartic_recurrence_operator_verified'] is True
    assert validation['projection_gcd_prime_support_and_exact_five_valuation_verified'] is True
    assert validation['sources_sha256']['results/joint_offset_resultants.json'] == digest('results/joint_offset_resultants.json')
    forms, seeds = prior['m0_m1_forms'], prior['joint_seed_rectangle']
    assert prior['quartic_recurrence_newest_first'] == [-11, -36, -2816, -65536]
    proved = verify_primes(data['prime_certificates'])
    assert {3, 7, 11, 13, 19, 3299} <= proved
    assert data['squarefree_field_discriminant'] == -8151 == -3*11*13*19
    assert -8151 % 4 == 1
    assert data['discriminant_square_multiplier'] == 1108464 == 2**4*3*7*3299
    assert data['discriminant'] == -8151*1108464**2
    m = data['coordinate_transfer']
    assert m == [[-7, 1], [-16, 0]]
    m2 = matmul(m, m)
    assert all(m2[i][j]+7*m[i][j]+16*int(i == j) == 0 for i in range(2) for j in range(2))
    fifth = linear_power(m, 5)
    assert fifth == data['fifth_coordinate_transfer'] == [[-231, 305], [-4880, 1904]]
    assert data['M_fifth_as_bI_plus_aM'] == [1904, 305]
    assert all(fifth[i][j] == 1904*int(i == j)+305*m[i][j] for i in range(2) for j in range(2))
    assert 1904 % 5 == 4 and (305//5) % 5 == 1
    # For e>=1 and binomial degree j>=2, the coefficient valuation is
    # v5(binomial(5,j))+j*e >= e+2; its minimum occurs at e=1.
    assert all((1 if j < 5 else 0)+(j-1) >= 2 for j in range(2, 6))
    assert 4**4 % 5 == 1 and 4**5 % 5 == 4

    structures = data['directions']
    assert [x['direction'] for x in structures] == ['terminal', 'early']
    for structure in structures:
        direction, row = structure['direction'], structure['V_row']
        expected = next(x['V_row_a2_ab_b2'] for x in prior['directions'] if x['direction'] == direction)
        assert row == expected and gcd(*row) == 1
        assert row[1]**2-4*row[0]*row[2] == data['discriminant']
        assert [r['prime'] for r in structure['excluded_prime_certificates']] == [3, 7, 19, 3299]
        for record in structure['excluded_prime_certificates']:
            p = record['prime']
            roots = [t for t in range(p) if form(row, (1, t)) % p == 0]
            assert row[2] % p and roots == [record['unique_projective_root_b_over_a']]
            t = roots[0]
            q = (16-7*t+t*t) % p
            assert q == record['Q_at_root']
            assert pow(q, (p-1)//2, p) == record['Q_euler_value'] in (0, p-1)
        ramified = structure['ramified_prime_valuation_certificates']
        assert [(r['prime'], r['projective_period']) for r in ramified] == [(11, 3), (13, 7)]
        for record in ramified:
            p, period = record['prime'], record['projective_period']
            a, b, cycle = 0, 1, []
            for _ in range(period):
                cycle.append([a, b])
                a, b = (b-7*a) % p, -16*a % p
            assert cycle == record['representatives']
            assert [h for h, (a0, b0) in enumerate(cycle) if a0 == 0] == [0]
            scalar = record['closing_scalar']
            assert scalar and linear_power(m, period, p) == [[scalar, 0], [0, scalar]]
            assert row[0] % p and row[1] % p == 0 and row[2] % p == 0 and row[2] % (p*p)
            assert record['valuation_when_divisible'] == 1
        residues = [form(row, offset_coordinates(h, 5)) % 5 for h in range(5)]
        assert residues == structure['V_residues_h0_to4_mod5']
        assert [h for h, v in enumerate(residues) if not v] == [2, 3]
        assert len(structure['five_adic_directional_derivatives']) == 2
        for h, saved in zip((2, 3), structure['five_adic_directional_derivatives']):
            a, b = offset_coordinates(h, 5)
            derivative = ((2*row[0]*a+row[1]*b)*(b-7*a)+(row[1]*a+2*row[2]*b)*(-16*a)) % 5
            assert saved == {'h': h, 'coordinates_mod5': [a, b], 'directional_derivative_mod5': derivative}
            assert derivative == {2: 3, 3: 2}[h]
        roots = [2, 3]
        lifts = structure['five_adic_unique_lift_controls']
        assert len(lifts) == 8
        for exponent, saved in enumerate(lifts, 1):
            modulus = 5**exponent
            coeff_a, coeff_b = offset_coordinates(modulus, 5*modulus)
            assert coeff_a == modulus and coeff_b % 5 == 4
            candidates = [] if exponent == 1 else [r+j*(modulus//5) for r in roots for j in range(5)]
            if candidates:
                next_roots = sorted(h for h in candidates if form(row, offset_coordinates(h, modulus)) % modulus == 0)
                assert len(next_roots) == 2
                assert all(sum(r % (modulus//5) == old for r in next_roots) == 1 for old in roots)
                roots = next_roots
            assert saved == {'exponent': exponent, 'modulus': modulus, 'roots': roots[:],
                             'tested_lift_candidates': candidates}
    vt, ve = [x['V_row'] for x in structures]
    assert ve == [vt[0]+7*vt[1]+49*vt[2], -vt[1]-14*vt[2], vt[2]]
    for terminal, early in zip(structures[0]['five_adic_unique_lift_controls'], structures[1]['five_adic_unique_lift_controls']):
        assert sorted(-h % terminal['modulus'] for h in terminal['roots']) == early['roots']

    quotients = data['complete_five_adic_joint_quotients']
    assert len(quotients) == 3
    u, w = [[4, 0, 0], [0, -7, 1], [0, -16, 0]], [[0, 1], [-16, -7]]
    for exponent, record in enumerate(quotients, 1):
        modulus, period = 5**exponent, 2*5**exponent
        assert record['exponent'] == exponent and record['modulus'] == modulus
        assert record['basis_period'] == period and record['complete_index_pairs'] == period*period
        assert linear_power(u, period, modulus) == identity(3)
        assert linear_power(w, period, modulus) == identity(2)
        hits, table_hash = quotient_from_forms(forms, modulus)
        nr, sr = ((0, 3), (0, 23), (10, 48))[exponent-1]
        expected = [[n, m0] for n in range(period) for m0 in range(period)
                    if n % (modulus//5) == nr and (n+m0) % modulus == sr]
        assert hits == record['common_zero_pairs'] == expected and len(hits) == 20
        assert table_hash == record['coefficient_table_bytes_sha256']
        assert record['n_residue_mod_5_to_e_minus1'] == nr
        assert record['n_plus_m_residue_mod_5_to_e'] == sr
    caps = data['conditional_C_five_valuation_caps']
    assert caps == {'terminal': {'exception_mod5': 3, 'exception_mod25': 3},
                    'early': {'exception_mod5': 2, 'exception_mod25': 22}}
    for direction, sign in (('terminal', 1), ('early', -1)):
        assert caps[direction]['exception_mod5'] == sign*(23-2*0) % 5
        assert caps[direction]['exception_mod25'] == sign*(48-2*10) % 25

    assert data['budgets'] == {'new_offsets': [9, 10, 11, 12], 'odd_prime_upper_bound_exclusive': 500,
        'orbit_transition_cap': 1000000, 'joint_quotient_maximum_modulus': 125,
        'five_adic_lift_control_maximum_exponent': 8, 'finite_running_index_control_maximum': 32,
        'larger_integer_rectangle_run': False, 'base_1634_trajectory_extended': False}
    lines = data['eight_offset_exclusions']
    assert [(r['direction'], r['offset']) for r in lines] == [(d, h) for d in ('terminal', 'early') for h in range(9, 13)]
    old_count = refined_count = orbit_count = state_count = scanned_count = 0
    for line in lines:
        direction, h = line['direction'], line['offset']
        row = vt if direction == 'terminal' else ve
        value = form(row, offset_coordinates(h))
        assert value == line['V']
        bound = value*5**(5+2*(h % 5 == 4))
        for p in (2, 3):
            while bound % p == 0:
                bound //= p
        assert bound == line['original_bound']
        factors = {int(p): e for p, e in line['original_bound_factorization'].items()}
        assert all(p in proved and isinstance(e, int) and e > 0 for p, e in factors.items())
        assert prod(p**e for p, e in factors.items()) == bound
        original_targets = divisors(factors)
        assert original_targets == line['original_targets']
        cap = 1 if h % 5 != caps[direction]['exception_mod5'] else 2 if h % 25 != caps[direction]['exception_mod25'] else None
        assert cap == line['five_valuation_cap'] and cap is not None
        reduced = dict(factors)
        reduced[5] = min(cap, reduced[5])
        assert {str(p): e for p, e in reduced.items()} == line['refined_bound_factorization']
        assert prod(p**e for p, e in reduced.items()) == line['refined_bound']
        refined_targets = divisors(reduced)
        assert refined_targets == line['refined_targets']
        controls = original_joint_controls(seeds, direction, h)
        assert controls == line['finite_controls_k0_to32']
        assert all(c % 8 == 5 and d % c for c, d in controls)
        # Independently check the saved quadratic rows at all control states.
        # The all-k validity is inherited from the frozen operator proof.
        for k, pair in enumerate(controls):
            a, b = offset_coordinates(k)
            s = 4**k
            vector = (s*s, s*a, s*b, a*a, a*b, b*b)
            assert pair == [sum(x*y for x, y in zip(r, vector)) for r in line['coefficient_rows']]
            if k >= 4:
                assert pair == [sum(c*controls[k-j-1][z] for j, c in enumerate((-11, -36, -2816, -65536))) for z in range(2)]
        initial = [pair[0] for pair in controls[:4]]
        check_scan(line['original_C_only_scan'], original_targets, initial)
        assert line['original_C_only_scan']['remaining_targets'] == ([125] if (direction, h) == ('early', 12) else [])
        used, states = check_scan(line['refined_C_only_scan'], refined_targets, initial)
        assert line['all_k_excluded'] is True and line['refined_C_only_scan']['remaining_targets'] == []
        old_count += len(original_targets)
        refined_count += len(refined_targets)
        orbit_count += used
        state_count += states
        scanned_count += len(line['original_C_only_scan']['scanned_primes_and_periods'])+len(line['refined_C_only_scan']['scanned_primes_and_periods'])
    assert (old_count, refined_count, orbit_count, state_count) == (470, 170, 24, 256)

    obstruction = data['negative_index_obstruction']
    assert (obstruction['direction'], obstruction['offset'], obstruction['index']) == ('early', 12, -7)
    back = obstruction['backward_control_pairs']
    assert [record['k'] for record in back] == list(range(-7, 4))
    back_values = [record['C_D'] for record in back]
    assert back_values[0] == obstruction['C_D'] == [125, 27650]
    assert back_values[-4:] == lines[-1]['finite_controls_k0_to32'][:4]
    for j in range(4, len(back_values)):
        assert back_values[j] == [sum(c*back_values[j-i-1][z] for i, c in enumerate((-11, -36, -2816, -65536))) for z in range(2)]
    assert obstruction['C_only_survivor_for_every_odd_modulus'] == 125 and 27650 % 125 == 25
    initial = lines[-1]['finite_controls_k0_to32'][:4]
    c_orbit = complete_orbit([pair[0] for pair in initial], 125)
    d_orbit = complete_orbit([pair[1] for pair in initial], 125)
    assert len(c_orbit) == len(d_orbit) == 125
    paired = [[c, d] for c, d in zip(c_orbit, d_orbit)]
    assert paired == obstruction['joint_mod125_orbit']
    zeros = sum(c[0] == d[0] == 0 for c, d in paired)
    assert zeros == obstruction['joint_mod125_common_zero_count'] == 0
    assert data['all_joint_pairs_classified'] is False

    paths = [INPUT, 'scripts/joint_offset_arithmetic_validate.py', *data['sources_sha256']]
    report = {'status': 'joint_offset_arithmetic_independently_verified',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': preserved,
        'all_offset_prime_support_and_exact_11_13_valuations_verified': True,
        'all_level_two_branch_five_adic_lifting_verified': True,
        'conditional_all_offset_C_five_valuation_caps_verified': True,
        'complete_joint_quotient_index_pairs': sum(x['complete_index_pairs'] for x in quotients),
        'complete_joint_quotient_zero_pairs': 60,
        'nonleaf_exact_primality_certificates': 39,
        'complete_lines': 8, 'original_signed_targets': old_count, 'refined_signed_targets': refined_count,
        'complete_final_excluding_orbits': orbit_count, 'complete_final_excluding_states': state_count,
        'all_actual_scanned_prime_orbits_replayed': scanned_count,
        'negative_index_C_only_obstruction_verified': True,
        'complete_joint_mod125_obstruction_states': 125,
        'all_joint_pairs_classified': False,
        'sources_sha256': {path: digest(path) for path in dict.fromkeys(paths)}}
    (ROOT/'results/joint_offset_arithmetic_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key: report[key] for key in ('status', 'preserved_non_overview_bindings',
        'complete_lines', 'refined_signed_targets', 'complete_final_excluding_orbits', 'complete_final_excluding_states')}))


if __name__ == '__main__':
    main()
