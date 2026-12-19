"""Check all-depth common-center lifting without producer arithmetic imports."""

from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INPUT = 'results/joint_five_adic_centers.json'
CHECKPOINT = 'results/extension_checkpoint_verification.json'
CHECKPOINT_SHA = 'bde7ef5c51a2d3f2ead1782501652d6a930a4bfa1ff779450e682bdb1ac3d043'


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
        elif isinstance(value, (list, dict)):
            count += preserve(value)
    return count


def mm(a, b, modulus=None):
    result = [[sum(a[i][k]*b[k][j] for k in range(len(b)))
               for j in range(len(b[0]))] for i in range(len(a))]
    return [[x % modulus for x in row] for row in result] if modulus else result


def identity(size):
    return [[int(i == j) for j in range(size)] for i in range(size)]


def power(a, n, modulus=None):
    result = identity(len(a))
    for digit in bin(n)[2:]:
        result = mm(result, result, modulus)
        if digit == '1':
            result = mm(result, a, modulus)
    return result


def residue(x, modulus):
    x = Fraction(x)
    return x.numerator*pow(x.denominator, -1, modulus) % modulus


def normalized(matrix, modulus):
    return [[x*pow(4, -1, modulus) % modulus for x in row] for row in matrix]


def evaluate(forms, n, m, modulus):
    a = power(normalized([[4, 0, 0], [0, -7, 1], [0, -16, 0]], modulus), n, modulus)
    t = power(normalized([[0, 1], [-16, -7]], modulus), m, modulus)
    initial = mm(a, [[1], [0], [1]], modulus)
    return [mm(mm(t, matrix, modulus), initial, modulus)[0][0] for matrix in forms]


def normalized_offset(h, modulus):
    matrix = power(normalized([[-7, 1], [-16, 0]], modulus), h, modulus)
    return [matrix[0][1], matrix[1][1]]


def v5(n):
    assert n
    exponent = 0
    while n % 5 == 0:
        n //= 5
        exponent += 1
    return exponent


def qvalue(row, coordinates):
    a, b = coordinates
    return row[0]*a*a+row[1]*a*b+row[2]*b*b


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    assert preserved == 766
    data = json.loads((ROOT/INPUT).read_text())
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    for path, expected in data['sources_sha256'].items():
        assert digest(path) == expected, path
    previous = json.loads((ROOT/'results/joint_offset_arithmetic.json').read_text())
    old_validation = json.loads((ROOT/'results/joint_offset_arithmetic_validation.json').read_text())
    algebra = json.loads((ROOT/'results/joint_offset_resultants.json').read_text())
    algebra_validation = json.loads((ROOT/'results/joint_offset_resultants_validation.json').read_text())
    assert old_validation['all_level_two_branch_five_adic_lifting_verified'] is True
    assert algebra_validation['all_offset_factorization_checks'] == [
        {'direction': 'terminal', 'projected_identities': 4, 'interpolation_points_per_identity': 15,
         'boundary_points_per_identity': 2, 'polynomial_degree_bound': 14},
        {'direction': 'early', 'projected_identities': 4, 'interpolation_points_per_identity': 29,
         'boundary_points_per_identity': 2, 'polynomial_degree_bound': 28}]
    assert algebra_validation['positive_quadratic_forms_and_uniform_bounds_verified'] is True
    for report, path in ((old_validation, 'results/joint_offset_arithmetic.json'),
                         (algebra_validation, 'results/joint_offset_resultants.json')):
        assert report['sources_sha256'][path] == digest(path)
    originals = algebra['m0_m1_forms']
    cforms = [matrix[0] for matrix in originals]
    eforms = [[Fraction(matrix[1][i]-4*matrix[0][i], 5) for i in range(3)] for matrix in originals]
    assert all(x.denominator == 1 for row in eforms for x in row)
    eforms = [[int(x) for x in row] for row in eforms]
    assert cforms == data['normalized_C_forms']
    assert eforms == data['integral_E_forms'] == [[89344, -54806, 26970], [-449280, -47878, -54806]]
    forms = [cforms, eforms]

    matrices = [[[4, 0, 0], [0, -7, 1], [0, -16, 0]], [[0, 1], [-16, -7]]]
    assert len(data['normalized_matrix_translation_certificates']) == 2
    increments_mod5 = []
    for raw, saved in zip(matrices, data['normalized_matrix_translation_certificates']):
        z = [[Fraction(x, 4) for x in row] for row in raw]
        size = len(z)
        k = [[z[i][j]-int(i == j) for j in range(size)] for i in range(size)]
        k2 = mm(k, k)
        assert all(residue(x, 5) == 0 for row in k2 for x in row)
        fifth = power(z, 5)
        assert all(residue(fifth[i][j]-int(i == j)-5*k[i][j], 25) == 0
                   for i in range(size) for j in range(size))
        assert saved == {'normalized_matrix_mod25': [[residue(x, 25) for x in row] for row in z],
                         'increment_matrix_mod25': [[residue(x, 25) for x in row] for row in k],
                         'fifth_power_mod25': [[residue(x, 25) for x in row] for row in fifth]}
        increments_mod5.append([[residue(x, 5) for x in row] for row in k])
    # The binomial induction is uniform in r>=1: for j>=2, the
    # excess valuation over r is at least v5(binomial(5,j))+j-1 >=2.
    assert all((1 if j < 5 else 0)+j-1 >= 2 for j in range(2, 6))
    ka, kt = increments_mod5
    v0, e0 = [[1], [0], [1]], [[1, 0]]
    affine = []
    for matrix in forms:
        entries = [mm(mm(e0, matrix, 5), v0, 5)[0][0],
                   mm(mm(mm(e0, matrix, 5), ka, 5), v0, 5)[0][0],
                   mm(mm(mm(e0, kt, 5), matrix, 5), v0, 5)[0][0],
                   mm(mm(mm(mm(e0, kt, 5), matrix, 5), ka, 5), v0, 5)[0][0]]
        affine.append(entries)
    assert affine == data['normalized_C_E_affine_coefficients_mod5'] == [[4, 2, 2, 0], [4, 1, 2, 0]]
    jacobian, inverse = data['jacobian_mod5'], data['jacobian_inverse_mod5']
    assert jacobian == [[2, 2], [1, 2]] and inverse == [[1, 4], [2, 1]]
    assert jacobian[0][0]*jacobian[1][1]-jacobian[0][1]*jacobian[1][0] == data['jacobian_determinant_mod5'] == 2
    assert mm(jacobian, inverse, 5) == identity(2)

    base = data['complete_base_grid']
    assert [(x['n'], x['m']) for x in base] == [(n, m) for n in range(5) for m in range(5)]
    for saved in base:
        n, m = saved['n'], saved['m']
        actual = evaluate(forms, n, m, 5)
        assert actual == saved['normalized_C_E_mod5'] == [(4+2*n+2*m) % 5, (4+n+2*m) % 5]
    assert [(x['n'], x['m']) for x in base if x['normalized_C_E_mod5'] == [0, 0]] == [(0, 3)]
    roots = data['unique_root_lift_controls']
    assert len(roots) == 12
    old_n, old_m, candidate_count = 0, 3, 25
    vt = algebra['directions'][0]['V_row_a2_ab_b2']
    for exponent, root in enumerate(roots, 1):
        modulus = 5**exponent
        assert root['exponent'] == exponent and root['modulus'] == modulus
        n, m = root['n_star_residue'], root['m_star_residue']
        assert 0 <= n < modulus and 0 <= m < modulus
        if exponent == 1:
            assert (n, m) == (0, 3)
            assert root['previous_representative_C_E_mod_current'] is None
            assert root['lift_correction_digits'] is None and root['complete_lift_grid'] == []
        else:
            previous_modulus = modulus//5
            previous_image = evaluate(forms, old_n, old_m, modulus)
            assert previous_image == root['previous_representative_C_E_mod_current']
            assert all(x % previous_modulus == 0 for x in previous_image)
            reduced_previous = [x//previous_modulus for x in previous_image]
            grid = root['complete_lift_grid']
            assert [(r['dn'], r['dm']) for r in grid] == [(i, j) for i in range(5) for j in range(5)]
            solutions = []
            for saved in grid:
                i, j = saved['dn'], saved['dm']
                actual = evaluate(forms, old_n+i*previous_modulus, old_m+j*previous_modulus, modulus)
                assert all(x % previous_modulus == 0 for x in actual)
                reduced = [x//previous_modulus for x in actual]
                assert reduced == saved['normalized_C_E_div_previous_mod5']
                assert reduced == [(reduced_previous[z]+jacobian[z][0]*i+jacobian[z][1]*j) % 5 for z in range(2)]
                if reduced == [0, 0]:
                    solutions.append([i, j])
            assert len(solutions) == 1 and solutions[0] == root['lift_correction_digits']
            assert [n, m] == [old_n+solutions[0][0]*previous_modulus, old_m+solutions[0][1]*previous_modulus]
            candidate_count += len(grid)
        assert evaluate(forms, n, m, modulus) == [0, 0]
        assert root['sum_star_residue'] == (n+m) % modulus
        eta = (m-n) % modulus
        assert eta == root['eta_terminal_residue'] and -eta % modulus == root['eta_early_residue']
        coords = normalized_offset(eta, modulus)
        assert coords == root['normalized_offset_coordinates_mod_current']
        assert (16*coords[0]**2-7*coords[0]*coords[1]+coords[1]**2) % modulus == 1
        assert qvalue(vt, coords) % modulus == 0
        # Independent controls of the uniform matrix-translation lemma.
        for raw, saved in zip(matrices, data['normalized_matrix_translation_certificates']):
            modulus_next = 5*modulus
            translated = power(normalized(raw, modulus_next), modulus, modulus_next)
            increment = saved['increment_matrix_mod25']
            assert translated == [[(int(i == j)+modulus*increment[i][j]) % modulus_next
                                   for j in range(len(raw))] for i in range(len(raw))]
        old_n, old_m = n, m
    assert candidate_count == 300
    assert len(data['inherited_quotient_matches']) == 3
    for exponent, (match, old) in enumerate(zip(data['inherited_quotient_matches'], previous['complete_five_adic_joint_quotients']), 1):
        modulus = 5**exponent
        nr = roots[exponent-1]['n_star_residue'] % (modulus//5)
        sr = roots[exponent-1]['sum_star_residue']
        expected = [[n, m] for n in range(2*modulus) for m in range(2*modulus)
                    if n % (modulus//5) == nr and (n+m) % modulus == sr]
        assert expected == old['common_zero_pairs'] and len(expected) == 20
        assert match == {'exponent': exponent, 'n_residue_mod_previous': nr,
                         'sum_residue_mod_current': sr, 'inherited_common_zero_pairs': expected}
        # Directly test the asymmetric C,E -> C,D condition on the full
        # small quotient, reusing the already frozen complete larger tables.
        if exponent <= 2:
            for n in range(modulus):
                for m in range(modulus):
                    cn, en = evaluate(forms, n, m, modulus)
                    dn = (4*cn+5*en) % modulus
                    classified = n % (modulus//5) == nr and (n+m) % modulus == sr
                    assert (cn == dn == 0) == classified
                    assert (cn == 0 and en % (modulus//5) == 0) == classified
    eta_certificate = data['terminal_offset_root_projection_certificate']
    coords = normalized_offset(3, 5)
    j0 = algebra['directions'][0]['projection_cubic_rows_a3_a2b_ab2_b3'][0]
    jres = sum(c*coords[0]**(3-i)*coords[1]**i for i, c in enumerate(j0)) % 5
    assert eta_certificate == {'eta_mod5': 3, 'normalized_a_b_mod5': [2, 3], 'J0_mod5': 3}
    assert coords == [2, 3] and jres == 3
    assert algebra['common_resultant_constant'] == -2**112*3**2*5**5 != 0
    for exponent in range(1, 9):
        modulus = 5**exponent
        terminal_roots = previous['directions'][0]['five_adic_unique_lift_controls'][exponent-1]['roots']
        early_roots = previous['directions'][1]['five_adic_unique_lift_controls'][exponent-1]['roots']
        eta = roots[exponent-1]['eta_terminal_residue']
        assert [r for r in terminal_roots if r % 5 == 3] == [eta]
        assert [r for r in early_roots if r % 5 == 2] == [-eta % modulus]

    controls = data['offset_maximum_controls_h0_to32']
    assert [(r['direction'], r['h']) for r in controls] == [(d, h) for d in ('terminal', 'early') for h in range(33)]
    deepest = roots[-1]
    modulus = deepest['modulus']
    for saved in controls:
        direction, h = saved['direction'], saved['h']
        sign, branch = (1, 3) if direction == 'terminal' else (-1, 2)
        offset_difference = (sign*h-deepest['eta_terminal_residue']) % modulus
        assert offset_difference
        distance = v5(offset_difference)
        vrow = previous['directions'][direction == 'early']['V_row']
        vres = qvalue(vrow, normalized_offset(h, modulus)) % modulus
        assert vres
        v_order = v5(vres)
        assert distance == (v_order if h % 5 == branch else 0)
        maximum = distance+1
        witness_modulus = 5**maximum
        k = (deepest['sum_star_residue']-h)*pow(2, -1, witness_modulus) % witness_modulus
        n, m = (k, k+h) if direction == 'terminal' else (k+h, k)
        cn, en = evaluate(forms, n, m, 5*witness_modulus)
        dn = (4*cn+5*en) % (5*witness_modulus)
        assert cn % witness_modulus == dn % witness_modulus == 0 and (cn or dn)
        assert saved == {'direction': direction, 'h': h, 'V_valuation': v_order,
            'offset_distance_valuation': distance, 'exact_maximum_common_valuation': maximum,
            'attaining_k_residue': k, 'attaining_k_modulus': witness_modulus,
            'witness_modulus': 5*witness_modulus, 'normalized_C_D_at_attaining_k': [cn, dn]}
    assert data['budgets'] == {'root_lift_control_maximum_exponent': 12, 'offset_control_maximum': 32,
        'new_complete_integer_offset_exclusions': 0, 'new_integer_rectangle_scan': False,
        'prime_orbit_budget_changed': False, 'base_1634_trajectory_extended': False}
    assert data['all_joint_pairs_classified'] is False
    paths = [INPUT, 'scripts/joint_five_adic_centers_validate.py', *data['sources_sha256']]
    report = {'status': 'all_depth_joint_center_classification_and_C_divides_5V_independently_verified',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': preserved,
        'integral_second_equation_and_normalized_matrix_translation_verified': True,
        'constant_invertible_jacobian_verified': True,
        'unique_hensel_root_and_inverse_congruence_argument_verified': True,
        'asymmetric_C_E_precision_and_exact_C_D_common_valuation_verified': True,
        'nonzero_projection_factor_at_exceptional_offset_verified': True,
        'inherited_all_offset_polynomial_identities_bound': True,
        'all_depth_offset_root_identification_and_exact_maximum_verified': True,
        'uniform_integer_center_divisor_bound': 'C divides 5*V_h',
        'root_control_levels': 12, 'complete_base_and_lift_candidates': candidate_count,
        'inherited_complete_quotient_zero_pairs': 60,
        'exact_attained_offset_maximum_controls': len(controls),
        'new_complete_integer_offset_exclusions': 0, 'all_joint_pairs_classified': False,
        'sources_sha256': {path: digest(path) for path in dict.fromkeys(paths)}}
    (ROOT/'results/joint_five_adic_centers_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key: report[key] for key in ('status', 'preserved_non_overview_bindings',
        'root_control_levels', 'complete_base_and_lift_candidates', 'exact_attained_offset_maximum_controls')}))


if __name__ == '__main__':
    main()
