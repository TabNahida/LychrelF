"""Independently check the quadratic-character field and Frobenius counts."""

from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INPUT = 'results/joint_galois_characters.json'
CHECKPOINT = 'results/lattice_checkpoint_verification.json'
CHECKPOINT_SHA = '3448517d3492e81e817cfc0089f34f0a8a03f533d7c839595e05fdac2ed3ad36'
P = [F(108313205), F(54948608), F(110624768)]


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def preserve(obj):
    if isinstance(obj, list):
        return sum(preserve(x) for x in obj)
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


def prove_primes(records):
    proven = {n for n in range(2, 1001) if trial_prime(n)}
    assert len(records) == 52 and [r['n'] for r in records] == sorted({r['n'] for r in records})
    for r in records:
        n, w = r['n'], r['witness']
        factors = {int(p): e for p, e in r['n_minus_one_factorization'].items()}
        assert n > 1000 and 1 < w < n
        assert factors and all(p in proven and isinstance(e, int) and e > 0 for p, e in factors.items())
        assert prod(p**e for p, e in factors.items()) == n-1
        assert pow(w, n-1, n) == 1
        gs = [gcd(n, pow(w, (n-1)//q, n)-1) for q in factors]
        assert gs == r['factor_order_gcds'] == [1]*len(factors)
        proven.add(n)
    return proven


def reduce_polynomial(a):
    a = list(map(F, a))
    while len(a) > 2:
        degree = len(a)-1
        multiplier = a[-1]/P[-1]
        for i in range(3):
            a[degree-2+i] -= multiplier*P[i]
        assert a[-1] == 0
        a.pop()
    return a+[F(0)]*(2-len(a))


def plus(a, b):
    return reduce_polynomial([x+y for x, y in zip(a, b)])


def times(a, b):
    coefficients = [F(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            coefficients[i+j] += x*y
    return reduce_polynomial(coefficients)


def scalar(a, s):
    return [x*s for x in a]


def conjugate(a):
    return [a[0]-a[1]*P[1]/P[2], -a[1]]


def read_rat(pair):
    assert len(pair) == 2 and all(isinstance(x, int) for x in pair)
    assert pair[1] > 0 and gcd(*pair) == 1
    return F(*pair)


def convert_sqrt_basis(saved, delta):
    constant, coefficient = map(read_rat, saved)
    return plus([constant, F(0)], scalar(delta, coefficient))


def verify_field(saved, frozen):
    d = saved['quadratic_field_radicand']
    assert d == -8151 and saved['radicand_prime_factors'] == [3, 11, 13, 19]
    assert -prod(saved['radicand_prime_factors']) == d and d % 4 == 1
    assert all(trial_prime(p) for p in saved['radicand_prime_factors'])
    assert list(reversed(P)) == frozen['elimination_quadratic_u2_u_1']
    assert P[1]**2-4*P[0]*P[2] == d*2347264**2
    u = [F(0), F(1)]
    v = [F(20224, 9169), F(36167, 9169)]
    delta = [F(214643, 9169), F(864256, 9169)]
    assert times(delta, delta) == [d, 0] and conjugate(delta) == scalar(delta, -1)
    assert [convert_sqrt_basis(a, delta) for a in saved['n_coordinates']] == [u, v]
    assert plus(plus(scalar(times(u, u), 16), scalar(times(u, v), -7)), times(v, v)) == [1, 0]
    c0, c1 = [plus([F(row[0]), F(0)], plus(scalar(u, row[1]), scalar(v, row[2])))
              for row in frozen['normalized_C_forms']]
    assert [convert_sqrt_basis(a, delta) for a in saved['C_row_coordinates']] == [c0, c1]
    alpha = plus(plus(scalar(v, 2), scalar(u, -7)), [2, 0])
    beta = plus(plus(scalar(times(c0, c0), 16), scalar(times(c0, c1), 7)), times(c1, c1))
    assert convert_sqrt_basis(saved['alpha_coordinates'], delta) == alpha
    assert convert_sqrt_basis(saved['beta_coordinates'], delta) == beta
    norms = [times(a, conjugate(a)) for a in (alpha, beta)]
    assert all(x[1] == 0 for x in norms)
    assert [read_rat(x) for x in saved['rational_norms']] == [x[0] for x in norms]
    classes = saved['rational_norm_squareclasses']
    assert classes == [2110, 136306]
    for n, e, witness in zip(norms, classes, saved['rational_norm_square_witnesses']):
        assert n[0] == e*read_rat(witness)**2
    supports = saved['squareclass_prime_factors']
    assert supports == {'2110': [2, 5, 211], '136306': [2, 17, 19, 211], '1615': [5, 17, 19]}
    for text, factors in supports.items():
        assert len(factors) == len(set(factors)) and all(trial_prime(p) for p in factors)
        assert prod(factors) == int(text) and isqrt(int(text))**2 != int(text)
    assert classes[0]*classes[1] == 1615*(2*211)**2
    # Independent norm support computation: symmetric differences of prime sets.
    masks = list(product((0, 1), repeat=4))[1:]
    cases = saved['four_squareclasses_independence_cases']
    assert len(cases) == 15
    for bits, record in zip(masks, cases):
        assert list(bits) == record['exponents_alpha_alpha_conjugate_beta_beta_conjugate']
        support = set()
        for bit, factors in zip(bits, (supports['2110'], supports['2110'], supports['136306'], supports['136306'])):
            if bit:
                support.symmetric_difference_update(factors)
        norm_class = prod(support)
        assert norm_class == record['norm_squareclass']
        if support:
            assert record['nonsquare_reason'] == 'nonsquare_rational_norm'
            assert record['rational_squareclass_if_norm_square'] is None
        else:
            assert bits[0] == bits[1] and bits[2] == bits[3]
            rational_support = set()
            if bits[0]:
                rational_support.symmetric_difference_update(supports['2110'])
            if bits[2]:
                rational_support.symmetric_difference_update(supports['136306'])
            rational_class = prod(rational_support)
            assert rational_class == record['rational_squareclass_if_norm_square']
            assert d < 0 < rational_class and isqrt(rational_class)**2 != rational_class
            assert record['nonsquare_reason'] == 'positive_nonsquare_rational_class_in_imaginary_quadratic_field'
    quartic = saved['alpha_square_root_quartic_descending']
    assert quartic == [110624768, 0, -1369668352, 0, 4319742245]
    assert gcd(*quartic) == 1
    assert F(quartic[2], quartic[0]) == -plus(alpha, conjugate(alpha))[0]
    assert F(quartic[4], quartic[0]) == norms[0][0]
    exceptions = saved['exceptional_primes_not_classified']
    assert exceptions == [2, 3, 5, 7, 11, 13, 17, 19, 53, 173, 211]
    assert all(trial_prime(p) for p in exceptions)
    # All field elements are integral units outside this finite set.
    for quantity in [F(d), *[a[0] for a in norms], *[read_rat(x) for x in saved['alpha_coordinates']],
                     *[read_rat(x) for x in saved['beta_coordinates']]]:
        denominator = quantity.denominator
        for p in exceptions:
            while denominator % p == 0:
                denominator //= p
        assert denominator == 1
    for quantity in [F(d), *[a[0] for a in norms]]:
        numerator = abs(quantity.numerator)
        for p in exceptions:
            while numerator % p == 0:
                numerator //= p
        assert numerator == 1
    # Direct rational matrix check of S^2=R and the square trace identity.
    matrix = [[-7, 1], [-16, 0]]
    s = [[F(matrix[i][j]+4*int(i == j), 2) for j in range(2)] for i in range(2)]
    assert s[0][0]*s[1][1]-s[0][1]*s[1][0] == 1
    assert [[sum(s[i][k]*s[k][j] for k in range(2)) for j in range(2)] for i in range(2)] == [[F(x, 4) for x in row] for row in matrix]
    return u, v, alpha, beta


def verify_group(saved):
    labels = [(swap, tuple(bits)) for swap in (0, 1) for bits in product((0, 1), repeat=4)]
    index = {label: i for i, label in enumerate(labels)}

    def multiply(i, j):
        swap, bits = labels[i]
        other_swap, other_bits = labels[j]
        return index[(swap ^ other_swap, tuple(bits[k] ^ other_bits[k ^ swap] for k in range(4)))]

    def invert(i):
        swap, bits = labels[i]
        return index[(swap, tuple(bits[k ^ swap] for k in range(4)))]

    elements = saved['elements']
    assert len(elements) == 32 and saved['degree_over_Q'] == 32 and saved['degree_over_K'] == 16
    permutations, forbidden = [], []
    for (swap, bits), record in zip(labels, elements):
        assert record['conjugates_quadratic_field'] is bool(swap) and record['root_sign_bits'] == list(bits)
        permutation = []
        for signed_root in range(8):
            generator, sign = divmod(signed_root, 2)
            target = generator ^ swap
            permutation.append(2*target+(sign ^ bits[target]))
        assert permutation == record['permutation_of_eight_signed_roots']
        assert sorted(permutation) == list(range(8))
        permutations.append(permutation)
        passing = not swap and any(bits[j] == bits[j+2] == 0 for j in (0, 1))
        n_fails = bool(swap or all(bits[j] for j in (0, 1)))
        assert record['quadratic_obstruction'] is (not passing) and record['n_square_obstruction'] is n_fails
        assert record['abelian_characters_D_E1_E2'] == [1-2*swap, 1-2*(bits[0] ^ bits[1]), 1-2*(bits[2] ^ bits[3])]
        forbidden.append(not passing)
    table = [[multiply(i, j) for j in range(32)] for i in range(32)]
    inverses = [invert(i) for i in range(32)]
    assert table == saved['multiplication_table'] and inverses == saved['inverse_indices']
    for i in range(32):
        assert table[i][inverses[i]] == table[inverses[i]][i] == 0
        for j in range(32):
            assert [permutations[i][permutations[j][k]] for k in range(8)] == permutations[table[i][j]]
            assert all(table[table[i][j]][k] == table[i][table[j][k]] for k in range(32))
    classes, remaining = [], set(range(32))
    while remaining:
        element = min(remaining)
        conjugates = sorted({multiply(multiply(i, element), invert(i)) for i in range(32)})
        assert len({forbidden[i] for i in conjugates}) == 1
        classes.append(conjugates)
        remaining.difference_update(conjugates)
    assert classes == saved['conjugacy_classes']
    commutators = sorted({multiply(multiply(multiply(i, j), invert(i)), invert(j)) for i in range(32) for j in range(32)})
    assert commutators == saved['commutator_subgroup_indices'] == [0, 3, 12, 15]
    assert all(multiply(i, j) in commutators for i in commutators for j in commutators)
    assert {i for i, g in enumerate(elements) if g['abelian_characters_D_E1_E2'] == [1, 1, 1]} == set(commutators)
    cases = saved['four_norm_character_cases']
    for norms, record in zip(product((1, -1), repeat=2), cases):
        assert list(norms) == record['norm_characters_E1_E2']
        subset = [i for i in range(16) if elements[i]['abelian_characters_D_E1_E2'][1:] == list(norms)]
        passing = [i for i in subset if not forbidden[i]]
        failing = [i for i in subset if forbidden[i]]
        assert subset == record['group_elements'] and passing == record['passing_elements'] and failing == record['failing_elements']
        assert len(subset) == 4 and passing and failing
        for i in subset:
            a, _, b, _ = [1-2*x for x in labels[i][1]]
            condition = (a == b == 1 if norms == (1, 1) else a == 1 if norms == (1, -1)
                         else b == 1 if norms == (-1, 1) else a == b)
            assert condition is (not forbidden[i])
    assert len(cases) == 4 and [len(r['failing_elements']) for r in cases] == [3, 2, 2, 2]
    assert sum(forbidden[:16]) == 9 and sum(forbidden[16:]) == 16
    assert saved['forbidden_frobenius_elements'] == sum(forbidden) == 25
    assert saved['quadratic_filter_prime_density'] == [25, 32]
    assert sum(g['n_square_obstruction'] for g in elements) == 20 and saved['n_square_filter_prime_density'] == [5, 8]
    assert saved['same_abelianization_opposite_outcomes'] == [0, 12]
    assert not forbidden[0] and forbidden[12] and 12 in commutators
    i, j, commutator = saved['explicit_commutator_witness_indices']
    assert [i, j, commutator] == [8, 16, 12]
    assert multiply(multiply(multiply(i, j), invert(i)), invert(j)) == commutator
    return len(classes)


def character(value, p):
    residue = pow(value % p, (p-1)//2, p)
    return -1 if residue == p-1 else residue


def mod_fraction(q, p):
    q = F(q)
    return q.numerator*pow(q.denominator, -1, p) % p


def evaluate(poly, u, p):
    value = 0
    for coefficient in reversed(poly):
        value = (value*u+mod_fraction(coefficient, p)) % p
    return value


def verify_control(record, proven, field, polynomials, forms, legacy=None):
    p = record['prime']
    assert p in proven and p not in field['exceptional_primes_not_classified']
    d = field['quadratic_field_radicand']
    d_character = character(d, p)
    assert record['D_character'] == d_character in (-1, 1)
    alpha_poly, beta_poly = polynomials[2:]
    expected_points, branches = [], []
    if d_character == 1:
        delta = record['root_of_D']
        assert isinstance(delta, int) and 0 < delta <= p//2 and delta*delta % p == d % p
        for d_root in (delta, -delta % p):
            # Solve the original eliminated quadratic, then the determinant line.
            u = (-54948608+2347264*d_root)*pow(221249536, -1, p) % p
            v = (20224+36167*u)*pow(9169, -1, p) % p
            assert evaluate(P, u, p) == 0 and (16*u*u-7*u*v+v*v) % p == 1
            c0, c1 = [(r[0]+r[1]*u+r[2]*v) % p for r in forms]
            alpha, beta = evaluate(alpha_poly, u, p), evaluate(beta_poly, u, p)
            assert alpha == (2*v-7*u+2) % p
            assert beta == (16*c0*c0+7*c0*c1+c1*c1) % p
            assert alpha != 0 and beta != 0 and (c0, c1) != (0, 0)
            chars = [character(alpha, p), character(beta, p)]
            branches.append({'D_root': d_root, 'n_coordinates': [u, v], 'alpha_beta': [alpha, beta],
                             'characters_alpha_beta': chars, 'passes': chars == [1, 1]})
            expected_points.append((u, v))
        assert len(set(expected_points)) == 2
        assert branches == record['branches']
        signs = [branches[0]['characters_alpha_beta'][0], branches[1]['characters_alpha_beta'][0],
                 branches[0]['characters_alpha_beta'][1], branches[1]['characters_alpha_beta'][1]]
        norms = [character(e, p) for e in field['rational_norm_squareclasses']]
        assert signs == record['four_signs'] and norms == record['norm_characters']
        assert norms == [signs[0]*signs[1], signs[2]*signs[3]]
        rejected = not any(b['passes'] for b in branches)
        assert record['quadratic_obstruction'] is rejected
        if legacy:
            assert sorted(expected_points) == sorted(tuple(r['coordinates']) for r in legacy['n_candidates'])
            assert rejected is (not legacy['weak_filter_survival']['n_square_and_m_norm'])
            assert not rejected or legacy['globally_forbidden']
    else:
        assert record == {'prime': p, 'D_character': -1, 'quadratic_obstruction': True,
                          'root_of_D': None, 'branches': [], 'four_signs': None, 'norm_characters': None}
    if p < 500:
        # Complete independent enumeration within the unchanged small-prime cap.
        all_points = []
        for u in range(p):
            v = (20224+36167*u)*pow(9169, -1, p) % p
            if (16*u*u-7*u*v+v*v) % p == 1:
                all_points.append((u, v))
        assert sorted(all_points) == sorted(expected_points)
        quartic = list(reversed(field['alpha_square_root_quartic_descending']))
        roots = [z for z in range(p) if evaluate(quartic, z, p) == 0]
        assert len(roots) == 2*sum(b['characters_alpha_beta'][0] == 1 for b in branches)
        assert all(z*z % p in {b['alpha_beta'][0] for b in branches} for z in roots)
        return p, len(all_points), len(roots)
    return 0, 0, 0


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    assert preserved == 829
    data = json.loads((ROOT/INPUT).read_text())
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    for path, expected in data['sources_sha256'].items():
        assert digest(path) == expected, path
    frozen = json.loads((ROOT/'results/joint_torus_annihilators.json').read_text())
    frozen_validation = json.loads((ROOT/'results/joint_torus_annihilators_validation.json').read_text())
    assert frozen_validation['complete_algebraic_n_and_m_candidate_sets_verified'] is True
    assert frozen_validation['exact_determinant_line_and_quadratic_elimination_verified'] is True
    assert frozen_validation['sources_sha256']['results/joint_torus_annihilators.json'] == digest('results/joint_torus_annihilators.json')
    assert data['prime_certificates'] == frozen['prime_certificates']
    proven = prove_primes(data['prime_certificates'])
    field = data['field_certificate']
    polynomials = verify_field(field, frozen)
    conjugacy_count = verify_group(data['galois_group_certificate'])
    small, legacy = data['small_prime_controls'], data['legacy_prime_controls']
    assert [r['prime'] for r in small] == [p for p in range(3, 500) if trial_prime(p) and p not in field['exceptional_primes_not_classified']]
    totals = [0, 0, 0]
    for r in small:
        checked = verify_control(r, proven, field, polynomials, frozen['normalized_C_forms'])
        totals = [a+b for a, b in zip(totals, checked)]
    assert [r['prime'] for r in legacy] == [r['prime'] for r in frozen['uniform_prime_certificates']]
    for r, old in zip(legacy, frozen['uniform_prime_certificates']):
        verify_control(r, proven, field, polynomials, frozen['normalized_C_forms'], old)
    counts = {'good_primes_below_500': len(small), 'inert_K_primes': sum(r['D_character'] == -1 for r in small),
        'split_K_primes_rejected': sum(r['D_character'] == 1 and r['quadratic_obstruction'] for r in small),
        'split_K_primes_passing': sum(not r['quadratic_obstruction'] for r in small),
        'legacy_prime_controls': len(legacy), 'legacy_quadratic_rejections': sum(r['quadratic_obstruction'] for r in legacy)}
    assert counts == data['finite_control_counts'] == {'good_primes_below_500': 84, 'inert_K_primes': 43,
        'split_K_primes_rejected': 24, 'split_K_primes_passing': 17,
        'legacy_prime_controls': 25, 'legacy_quadratic_rejections': 9}
    assert data['budgets'] == {'small_prime_upper_bound_exclusive': 500, 'new_recurrence_orbits': 0,
        'new_offsets': [], 'new_integer_rectangle_scan': False, 'base_1634_trajectory_extended': False}
    assert data['all_joint_pairs_classified'] is False and data['new_complete_offset_exclusions'] == 0
    paths = [INPUT, 'scripts/joint_galois_characters_validate.py', *data['sources_sha256']]
    report = {'status': 'joint_character_field_arithmetic_and_galois_counts_independently_verified',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': preserved,
        'original_u_quadratic_basis_reconstruction_verified': True,
        'exact_alpha_beta_norms_and_squareclasses_verified': True,
        'independent_squareclass_cases_checked': 15,
        'exceptional_prime_support_for_integrality_units_and_ramification_verified': True,
        'group_elements_verified': 32, 'group_products_verified': 1024,
        'group_associativity_triples_verified': 32768, 'conjugacy_classes_verified': conjugacy_count,
        'commutator_subgroup_order': 4, 'four_character_decision_cases_verified': 4,
        'inert_frobenius_rejections': 16, 'split_frobenius_rejections': 9,
        'quadratic_filter_prime_density': [25, 32],
        'density_basis': 'Exact field independence and conjugacy-invariant group count; the documented density deduction invokes Chebotarev.',
        'same_abelianization_opposite_outcomes_and_commutator_witness_verified': True,
        'noncongruence_basis': 'The documented proof applies Chebotarev to the compositum with each cyclotomic field; no claim about the full forbidden-prime set.',
        'recursive_nonleaf_primality_certificates_replayed': 52,
        'finite_control_counts': counts,
        'small_prime_conic_parameters_and_quartic_arguments_checked_each': totals[0],
        'small_prime_conic_points_found': totals[1], 'small_prime_quartic_roots_found': totals[2],
        'new_complete_offset_exclusions': 0, 'all_joint_pairs_classified': False,
        'sources_sha256': {path: digest(path) for path in paths}}
    (ROOT/'results/joint_galois_characters_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'sources_sha256'}))


if __name__ == '__main__':
    main()
