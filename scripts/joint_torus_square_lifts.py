"""Certify both torus square conditions and their degree-256 Galois filter."""

from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKPOINT = 'results/guard_checkpoint_verification.json'
CHECKPOINT_SHA = 'cd8bdb5f31f13395dd0383ea4e4a3b375356f410870701a67b03ce12314beae2'
D = -8151
EXCEPTIONS = [2, 3, 5, 7, 11, 13, 17, 19, 53, 173, 211, 8573]


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def rat(x):
    x = F(x)
    return [x.numerator, x.denominator]


def read_pair(pair):
    return tuple(F(*x) for x in pair)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def scale(x, c):
    return tuple(c*a for a in x)


def mul(x, y):
    return x[0]*y[0]+D*x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def norm(x):
    return x[0]*x[0]-D*x[1]*x[1]


def inverse(x):
    return x[0]/norm(x), -x[1]/norm(x)


def trial_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def prime_proofs(previous):
    records = previous+[{'n': n, 'n_minus_one_factorization': factors, 'witness': witness,
                         'factor_order_gcds': [1]*len(factors)}
                        for n, factors, witness in ((2143, {'2': 1, '3': 2, '7': 1, '17': 1}, 3),
                                                    (8573, {'2': 2, '2143': 1}, 2))]
    records = sorted(records, key=lambda r: r['n'])
    assert len(records) == len({r['n'] for r in records}) == 54
    proved = {p for p in range(2, 1001) if trial_prime(p)}
    for r in records:
        n, w = r['n'], r['witness']
        factors = {int(p): e for p, e in r['n_minus_one_factorization'].items()}
        assert all(p in proved and e > 0 for p, e in factors.items())
        assert prod(p**e for p, e in factors.items()) == n-1
        assert pow(w, n-1, n) == 1
        assert [gcd(pow(w, (n-1)//p, n)-1, n) for p in factors] == r['factor_order_gcds'] == [1]*len(factors)
        proved.add(n)
    return records, proved


def field_certificate(old):
    c0, c1 = map(read_pair, old['C_row_coordinates'])
    alpha, beta = read_pair(old['alpha_coordinates']), read_pair(old['beta_coordinates'])
    trace = add(scale(c0, -7), scale(c1, -2))
    assert trace == (F(24105600, 211), F(-221568, 211))
    assert add(mul(trace, trace), scale(beta, -4)) == scale(mul(c0, c0), -15)
    relative_norm = mul(scale(mul(c0, c0), 15), inverse(beta))
    assert relative_norm == add((4, 0), scale(mul(mul(trace, trace), inverse(beta)), -1))
    assert norm(c0) == F(2**17*3*7*11*13*8573, 211)
    supports = [{2, 5, 211}, {2, 17, 19, 211}, {3, 5}]
    independence = []
    for bits in product((0, 1), repeat=5):
        if not any(bits):
            continue
        support = set()
        for flag, factors in zip((bits[0] ^ bits[1], bits[2] ^ bits[3]), supports[:2]):
            if flag:
                support.symmetric_difference_update(factors)
        norm_class = prod(support)
        rational_class = None
        if norm_class == 1:
            support = set()
            for flag, factors in zip((bits[0], bits[2], bits[4]), supports):
                if flag:
                    support.symmetric_difference_update(factors)
            rational_class = prod(support)
            assert rational_class > 1 and isqrt(rational_class)**2 != rational_class
        independence.append({'exponents_alpha_alpha_conjugate_beta_beta_conjugate_15': bits,
            'norm_squareclass': norm_class, 'positive_rational_class_if_norm_square': rational_class})
    assert len(independence) == 31
    return {'quadratic_field_radicand': D, 'alpha_coordinates': [rat(x) for x in alpha],
        'beta_coordinates': [rat(x) for x in beta], 'c0_coordinates': [rat(x) for x in c0],
        'trace_numerator_coordinates': [rat(x) for x in trace],
        'trace_discriminant_identity': 'T^2-4*beta=-15*c0^2',
        'relative_mu_norm_coordinates': [rat(x) for x in relative_norm],
        'c0_rational_norm': rat(norm(c0)),
        'c0_norm_factorization_numerator': {2: 17, 3: 1, 7: 1, 11: 1, 13: 1, 8573: 1},
        'c0_norm_factorization_denominator': {211: 1},
        'rational_squareclass_generators': [2110, 136306, 15],
        'rational_squareclass_prime_supports': [sorted(s) for s in supports],
        'five_squareclass_independence_cases': independence,
        'mu_squareclass_independence_obstructions': [
            {'element': 'mu', 'relative_norm_squareclass': '15*beta',
             'nonsquare_reason': 'Its rational norm has squareclass 136306.'},
            {'element': 'mu_conjugate', 'relative_norm_squareclass': '15*beta_conjugate',
             'nonsquare_reason': 'Its rational norm has squareclass 136306.'},
            {'element': 'mu*mu_conjugate', 'relative_norm_squareclass': '15*beta_conjugate in K(sqrt(beta))',
             'base_squareclass_test': '15*beta_conjugate has nonsquare rational norm',
             'beta_twisted_rational_squareclass': 2044590}],
        'degree_tower_over_K': [1, 32, 128], 'degree_over_Q': 256,
        'exceptional_primes_not_classified': EXCEPTIONS}


def compose(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def perm_inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def group_certificate():
    labels = list(product(range(2), range(2), range(2), range(2), range(4), range(4)))
    elements, permutations = [], []
    for swap, reflect, a0, a1, k0, k1 in labels:
        signs, rotations = (a0, a1), (k0, k1)
        p = [2*(i ^ swap)+(epsilon ^ signs[i ^ swap]) for i in range(2) for epsilon in range(2)]
        p += [4+4*(i ^ swap)+(rotations[i ^ swap]+(-1)**reflect*j) % 4
              for i in range(2) for j in range(4)]
        passes = not swap and any(signs[i] == 0 and rotations[i] % 2 == 0 and
                                   (reflect == 1 or rotations[i] == 0) for i in range(2))
        old_passes = not swap and any(signs[i] == 0 and rotations[i] % 2 == 0 for i in range(2))
        permutations.append(tuple(p))
        elements.append({'label_swap_reflect_alpha0_alpha1_rotation0_rotation1': [swap, reflect, a0, a1, k0, k1],
            'permutation_of_twelve_radicals': p,
            'quadratic_characters_D_E1_E2_15': [(-1)**swap, (-1)**(a0+a1), (-1)**(k0+k1), (-1)**reflect],
            'old_filter_rejects': not old_passes, 'both_square_filter_rejects': not passes})
    index = {p: i for i, p in enumerate(permutations)}
    assert len(index) == 256
    table = [[index[compose(p, q)] for q in permutations] for p in permutations]
    inverses = [index[perm_inverse(p)] for p in permutations]
    generators = [32, 16, 4, 1, 64, 128]
    edges = [[table[g][i] for g in generators] for i in range(256)]
    reached, pending = {0}, [0]
    while pending:
        for j in edges[pending.pop()]:
            if j not in reached:
                reached.add(j)
                pending.append(j)
    assert len(reached) == 256
    classes, remaining = [], set(range(256))
    while remaining:
        i = min(remaining)
        conjugates = sorted({table[table[g][i]][inverses[g]] for g in range(256)})
        assert len({elements[j]['both_square_filter_rejects'] for j in conjugates}) == 1
        classes.append(conjugates)
        remaining.difference_update(conjugates)
    commutators = sorted({table[table[table[i][j]][inverses[i]]][inverses[j]] for i in range(256) for j in range(256)})
    assert len(commutators) == 16 and all(table[i][j] in commutators for i in commutators for j in commutators)
    passing_counts = []
    for swap, reflect in product(range(2), repeat=2):
        subset = [r for r in elements if r['label_swap_reflect_alpha0_alpha1_rotation0_rotation1'][:2] == [swap, reflect]]
        passing_counts.append({'K_conjugation_bit': swap, 'sqrt15_sign_bit': reflect,
            'elements': len(subset), 'old_passing': sum(not r['old_filter_rejects'] for r in subset),
            'both_square_passing': sum(not r['both_square_filter_rejects'] for r in subset)})
    assert [r['both_square_passing'] for r in passing_counts] == [15, 28, 0, 0]
    assert sum(r['both_square_filter_rejects'] for r in elements) == 213
    assert sum(r['old_filter_rejects'] for r in elements) == 200
    assert all(not r['old_filter_rejects'] or r['both_square_filter_rejects'] for r in elements)
    return {'group_order': 256, 'elements': elements, 'generator_names': ['a0', 'a1', 'r0', 'r1', 's', 'tau'],
        'generator_indices': generators, 'left_generator_edges': edges, 'inverse_indices': inverses,
        'conjugacy_classes': classes, 'commutator_subgroup_indices': commutators,
        'passing_counts_by_K_and_sqrt15': passing_counts,
        'exact_filter_density': [213, 256], 'inherited_filter_density': [25, 32],
        'additional_rejected_density': [13, 256]}


def character(a, p):
    result = pow(a % p, (p-1)//2, p)
    return -1 if result == p-1 else result


def square_root(a, p):
    assert character(a, p) == 1
    q, s = p-1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while character(z, p) != -1:
        z += 1
    c, x, t, m = pow(z, q, p), pow(a, (q+1)//2, p), pow(a, q, p), s
    while t != 1:
        i, y = 0, t
        while y != 1:
            y = y*y % p
            i += 1
        assert i < m
        b = pow(c, 2**(m-i-1), p)
        x, t, c, m = x*b % p, t*b*b % p, b*b % p, i
    assert x*x % p == a % p
    return min(x, p-x)


def control(prior, forms):
    p = prior['prime']
    assert p not in EXCEPTIONS
    if prior['D_character'] == -1:
        return {'prime': p, 'D_character': -1, 'character_15': character(15, p),
                'branches': [], 'old_filter_rejects': True, 'both_square_filter_rejects': True}
    branches = []
    for old in prior['branches']:
        u, v = old['n_coordinates']
        c0, c1 = [(row[0]+row[1]*u+row[2]*v) % p for row in forms]
        alpha, beta = old['alpha_beta']
        assert alpha == (2*v-7*u+2) % p
        assert beta == (16*c0*c0+7*c0*c1+c1*c1) % p and c0
        eta, mus, chars = None, [], []
        if character(beta, p) == 1:
            eta = square_root(beta, p)
            trace = (-7*c0-2*c1)*pow(eta, -1, p) % p
            mus = [(2+trace) % p, (2-trace) % p]
            assert all(mus) and mus[0]*mus[1] % p == 15*c0*c0*pow(beta, -1, p) % p
            chars = [character(mu, p) for mu in mus]
            assert prod(chars) == character(15, p)
        passes = character(alpha, p) == 1 and 1 in chars
        branches.append({'n_coordinates': [u, v], 'C_row': [c0, c1], 'alpha_beta': [alpha, beta],
                         'beta_square_root': eta, 'm_trace_plus_two_values': mus,
                         'm_trace_plus_two_characters': chars, 'passes_both_square_filter': passes})
    return {'prime': p, 'D_character': 1, 'character_15': character(15, p), 'branches': branches,
        'old_filter_rejects': prior['quadratic_obstruction'],
        'both_square_filter_rejects': not any(r['passes_both_square_filter'] for r in branches)}


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    old = json.loads((ROOT/'results/joint_galois_characters.json').read_text())
    torus = json.loads((ROOT/'results/joint_torus_annihilators.json').read_text())
    proofs, proven = prime_proofs(old['prime_certificates'])
    field = field_certificate(old['field_certificate'])
    group = group_certificate()
    small = [control(r, torus['normalized_C_forms']) for r in old['small_prime_controls']]
    legacy = [control(r, torus['normalized_C_forms']) for r in old['legacy_prime_controls']]
    assert all(r['prime'] in proven for r in small+legacy)
    for row, prior in zip(legacy, torus['uniform_prime_certificates']):
        assert row['prime'] == prior['prime']
        assert row['both_square_filter_rejects'] is (not prior['weak_filter_survival']['both_square'])
        assert not row['both_square_filter_rejects'] or prior['globally_forbidden']
    counts = {label: {'primes': len(rows), 'old_rejected': sum(r['old_filter_rejects'] for r in rows),
                      'both_square_rejected': sum(r['both_square_filter_rejects'] for r in rows),
                      'newly_rejected_primes': [r['prime'] for r in rows if r['both_square_filter_rejects'] and not r['old_filter_rejects']]}
              for label, rows in (('inherited_small_controls', small), ('inherited_large_controls', legacy))}
    assert counts['inherited_large_controls']['both_square_rejected'] == 10
    paths = [CHECKPOINT, 'results/joint_galois_characters.json', 'results/joint_galois_characters_validation.json',
             'results/joint_torus_annihilators.json', 'results/joint_torus_annihilators_validation.json',
             'scripts/joint_torus_square_lifts.py', 'docs/joint-torus-square-lifts.md']
    report = {'status': 'both_torus_square_conditions_with_exact_degree_256_galois_density',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'field_certificate': field, 'galois_group_certificate': group,
        'prime_certificates': proofs, 'inherited_small_prime_controls': small,
        'inherited_large_prime_controls': legacy, 'finite_control_counts': counts,
        'density_scope': 'Exactly 213/256 for this necessary both-square filter; the density of all forbidden primes is not asserted.',
        'uniform_consequence': 'Every rejected good prime divides no gcd(C[n,m],D[n,m]); all its powers are removable from every integer-center divisor bound.',
        'budgets': {'new_arbitrary_prime_scan': False, 'small_control_primes_inherited_unchanged': True,
            'new_recurrence_orbits': 0, 'new_offsets': [], 'group_order': 256,
            'new_integer_rectangle_scan': False, 'base_1634_trajectory_extended': False},
        'all_joint_pairs_classified': False, 'new_complete_offset_exclusions': 0,
        'sources_sha256': {path: digest(path) for path in paths}}
    (ROOT/'results/joint_torus_square_lifts.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], 'density': '213/256', 'additional_density': '13/256',
                      'finite_control_counts': counts}))


if __name__ == '__main__':
    main()
