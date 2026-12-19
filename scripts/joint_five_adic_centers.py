"""Produce the all-depth common-center lifting and sharp five-adic bounds."""

from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKPOINT = 'results/extension_checkpoint_verification.json'
CHECKPOINT_SHA = 'bde7ef5c51a2d3f2ead1782501652d6a930a4bfa1ff779450e682bdb1ac3d043'
U = [[4, 0, 0], [0, -7, 1], [0, -16, 0]]
W = [[0, 1], [-16, -7]]
DEPTH = 12


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def mm(a, b, modulus):
    return [[sum(x*y for x, y in zip(row, col)) % modulus for col in zip(*b)] for row in a]


def matrix_power(a, n, modulus):
    out = [[int(i == j) for j in range(len(a))] for i in range(len(a))]
    for _ in range(n):
        out = mm(out, a, modulus)
    return out


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def pair_product(x, y, modulus):
    a, b = x
    c, d = y
    return ((-7*a*c+a*d+b*c) % modulus, (b*d-16*a*c) % modulus)


def coordinates(n, modulus):
    out, factor = (0, 1), (1, 0)
    while n:
        if n & 1:
            out = pair_product(out, factor, modulus)
        factor = pair_product(factor, factor, modulus)
        n //= 2
    return out


def normalized_coordinates(n, modulus):
    inv = pow(4, -n, modulus)
    return tuple(x*inv % modulus for x in coordinates(n, modulus))


def normalized_pair(forms, n, m, modulus):
    a, b = normalized_coordinates(n, modulus)
    c, d = normalized_coordinates(m, modulus)
    vector = (1, a, b)
    return [sum(x*(c*matrix[1][i]+d*matrix[0][i]) for i, x in enumerate(vector)) % modulus
            for matrix in forms]


def valuation(n):
    assert n
    out = 0
    while n % 5 == 0:
        out += 1
        n //= 5
    return out


def quadratic(row, a, b):
    return row[0]*a*a+row[1]*a*b+row[2]*b*b


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    previous = json.loads((ROOT/'results/joint_offset_arithmetic.json').read_text())
    algebra = json.loads((ROOT/'results/joint_offset_resultants.json').read_text())
    originals = algebra['m0_m1_forms']
    cforms = [matrix[0] for matrix in originals]
    eforms = [[(matrix[1][i]-4*matrix[0][i])//5 for i in range(3)] for matrix in originals]
    assert all(5*eforms[j][i] == originals[j][1][i]-4*originals[j][0][i]
               for i in range(3) for j in range(2))
    forms = [cforms, eforms]
    normalized_matrices = []
    for matrix in (U, W):
        a = [[x*pow(4, -1, 25) % 25 for x in row] for row in matrix]
        k = [[(x-int(i == j)) % 25 for j, x in enumerate(row)] for i, row in enumerate(a)]
        assert mm(k, k, 5) == [[0]*len(a) for _ in a]
        fifth = matrix_power(a, 5, 25)
        assert fifth == [[(int(i == j)+5*k[i][j]) % 25 for j in range(len(a))] for i in range(len(a))]
        normalized_matrices.append({'normalized_matrix_mod25': a, 'increment_matrix_mod25': k,
                                    'fifth_power_mod25': fifth})
    affine = []
    for index in range(2):
        f00 = normalized_pair(forms, 0, 0, 5)[index]
        fn = (normalized_pair(forms, 1, 0, 5)[index]-f00) % 5
        fm = (normalized_pair(forms, 0, 1, 5)[index]-f00) % 5
        cross = (normalized_pair(forms, 1, 1, 5)[index]-f00-fn-fm) % 5
        affine.append([f00, fn, fm, cross])
    assert affine == [[4, 2, 2, 0], [4, 1, 2, 0]]
    base_grid = [{'n': n, 'm': m, 'normalized_C_E_mod5': normalized_pair(forms, n, m, 5)}
                 for n in range(5) for m in range(5)]
    assert [(r['n'], r['m']) for r in base_grid if r['normalized_C_E_mod5'] == [0, 0]] == [(0, 3)]
    lifts, n, m = [], 0, 3
    for exponent in range(1, DEPTH+1):
        modulus, candidates = 5**exponent, []
        if exponent > 1:
            old = modulus//5
            residues = normalized_pair(forms, n, m, modulus)
            assert all(x % old == 0 for x in residues)
            r, s = [x//old for x in residues]
            correction = [(-r-4*s) % 5, (-2*r-s) % 5]
            for dn in range(5):
                for dm in range(5):
                    image = normalized_pair(forms, n+dn*old, m+dm*old, modulus)
                    assert all(x % old == 0 for x in image)
                    quotient = [x//old for x in image]
                    assert quotient == [(r+2*dn+2*dm) % 5, (s+dn+2*dm) % 5]
                    candidates.append({'dn': dn, 'dm': dm, 'normalized_C_E_div_previous_mod5': quotient})
            assert [(x['dn'], x['dm']) for x in candidates if x['normalized_C_E_div_previous_mod5'] == [0, 0]] == [tuple(correction)]
            n, m = n+correction[0]*old, m+correction[1]*old
        else:
            residues, correction = None, None
        assert normalized_pair(forms, n, m, modulus) == [0, 0]
        eta = (m-n) % modulus
        offset_coords = normalized_coordinates(eta, modulus)
        assert quadratic(algebra['directions'][0]['V_row_a2_ab_b2'], *offset_coords) % modulus == 0
        lifts.append({'exponent': exponent, 'modulus': modulus, 'n_star_residue': n, 'm_star_residue': m,
                      'sum_star_residue': (n+m) % modulus, 'eta_terminal_residue': eta,
                      'eta_early_residue': -eta % modulus,
                      'previous_representative_C_E_mod_current': residues,
                      'lift_correction_digits': correction, 'complete_lift_grid': candidates,
                      'normalized_offset_coordinates_mod_current': list(offset_coords)})
    inherited_quotients = []
    for record in previous['complete_five_adic_joint_quotients']:
        exponent = record['exponent']
        root, modulus = lifts[exponent-1], record['modulus']
        nr, sr = root['n_star_residue'] % (modulus//5), root['sum_star_residue']
        assert nr == record['n_residue_mod_5_to_e_minus1'] and sr == record['n_plus_m_residue_mod_5_to_e']
        inherited_quotients.append({'exponent': exponent, 'n_residue_mod_previous': nr,
                                    'sum_residue_mod_current': sr,
                                    'inherited_common_zero_pairs': record['common_zero_pairs']})
    offset_branch_controls = []
    deepest = lifts[-1]
    full_modulus = deepest['modulus']
    for direction, sign, branch in (('terminal', 1, 3), ('early', -1, 2)):
        vrow = next(s['V_row'] for s in previous['directions'] if s['direction'] == direction)
        for h in range(33):
            delta = (sign*h-deepest['eta_terminal_residue']) % full_modulus
            assert delta
            distance = valuation(delta)
            a, b = coordinates(h, full_modulus)
            vres = quadratic(vrow, a, b) % full_modulus
            assert vres
            v_order = valuation(vres)
            assert distance == (v_order if h % 5 == branch else 0)
            maximum, witness_modulus = distance+1, 5**(distance+1)
            k = (deepest['sum_star_residue']-h)*pow(2, -1, witness_modulus) % witness_modulus
            n0, m0 = (k, k+h) if direction == 'terminal' else (k+h, k)
            control_modulus = 5*witness_modulus
            cn, en = normalized_pair(forms, n0, m0, control_modulus)
            dn = (4*cn+5*en) % control_modulus
            assert cn % witness_modulus == dn % witness_modulus == 0
            assert cn or dn
            offset_branch_controls.append({'direction': direction, 'h': h,
                'V_valuation': v_order, 'offset_distance_valuation': distance,
                'exact_maximum_common_valuation': maximum, 'attaining_k_residue': k,
                'attaining_k_modulus': witness_modulus, 'witness_modulus': control_modulus,
                'normalized_C_D_at_attaining_k': [cn, dn]})
    projection = algebra['directions'][0]['projection_cubic_rows_a3_a2b_ab2_b3'][0]
    eta_mod5 = lifts[0]['eta_terminal_residue']
    aa, bb = normalized_coordinates(eta_mod5, 5)
    jres = sum(c*aa**(3-i)*bb**i for i, c in enumerate(projection)) % 5
    assert eta_mod5 == 3 and [aa, bb] == [2, 3] and jres == 3
    paths = [CHECKPOINT, 'results/joint_offset_arithmetic.json', 'results/joint_offset_arithmetic_validation.json',
             'results/joint_offset_resultants.json', 'results/joint_offset_resultants_validation.json',
             'scripts/joint_five_adic_centers.py', 'docs/joint-five-adic-centers.md']
    report = {'status': 'all_depth_joint_center_lifting_and_uniform_divisor_bound_C_divides_5V',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'normalized_C_forms': cforms, 'integral_E_forms': eforms,
        'E_identity': 'E=(D-4*C)/5; all six coefficient differences are divisible by five',
        'normalized_matrix_translation_certificates': normalized_matrices,
        'normalized_C_E_affine_coefficients_mod5': affine,
        'jacobian_mod5': [[2, 2], [1, 2]], 'jacobian_determinant_mod5': 2,
        'jacobian_inverse_mod5': [[1, 4], [2, 1]],
        'complete_base_grid': base_grid, 'unique_root_lift_controls': lifts,
        'inherited_quotient_matches': inherited_quotients,
        'all_depth_common_zero_classification': '5^e divides C[n,m] and D[n,m] iff n=n_star mod 5^(e-1) and n+m=s_star mod 5^e',
        'exact_common_valuation': 'min(v5(n-n_star)+1,v5(n+m-s_star))',
        'terminal_offset_root_projection_certificate': {'eta_mod5': eta_mod5,
            'normalized_a_b_mod5': [aa, bb], 'J0_mod5': jres},
        'exact_maximum_by_offset': '1+v5(h-eta) terminal; 1+v5(h+eta) early; attained on one running-index class',
        'uniform_necessary_divisor_bound': 'C[n,m] divides 5*V_h for every integer center in both offset directions',
        'sharper_five_exponent': '1+v5(V_h) on terminal h=3 mod5 or early h=2 mod5; 1 on all other classes',
        'offset_maximum_controls_h0_to32': offset_branch_controls,
        'budgets': {'root_lift_control_maximum_exponent': DEPTH, 'offset_control_maximum': 32,
                    'new_complete_integer_offset_exclusions': 0, 'new_integer_rectangle_scan': False,
                    'prime_orbit_budget_changed': False, 'base_1634_trajectory_extended': False},
        'all_joint_pairs_classified': False,
        'sources_sha256': {path: digest(path) for path in paths}}
    (ROOT/'results/joint_five_adic_centers.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], 'root_lift_levels': len(lifts),
                      'complete_lift_candidates': len(base_grid)+sum(len(r['complete_lift_grid']) for r in lifts),
                      'offset_maximum_controls': len(offset_branch_controls)}))


if __name__ == '__main__':
    main()
