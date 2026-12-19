"""Produce exact joint quadratic-character and degree-32 Galois certificates."""

from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKPOINT = 'results/lattice_checkpoint_verification.json'
CHECKPOINT_SHA = '3448517d3492e81e817cfc0089f34f0a8a03f533d7c839595e05fdac2ed3ad36'
D = -8151
EXCEPTIONS = [2, 3, 5, 7, 11, 13, 17, 19, 53, 173, 211]
ALPHA = (F(5350267, 864256), F(8151, 864256))
BETA = (F(-12439567466496, 211), F(-12079595520, 211))
E1, E2 = 2110, 136306


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def rat(value):
    value = F(value)
    return [value.numerator, value.denominator]


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def scale(a, scalar):
    return tuple(scalar*x for x in a)


def mul(a, b):
    return a[0]*b[0]+D*a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def norm(a):
    return a[0]*a[0]-D*a[1]*a[1]


def trial_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def verify_primes(records):
    proved = {p for p in range(2, 1001) if trial_prime(p)}
    for r in records:
        n, w = r['n'], r['witness']
        factors = {int(p): e for p, e in r['n_minus_one_factorization'].items()}
        assert all(p in proved and e > 0 for p, e in factors.items())
        assert prod(p**e for p, e in factors.items()) == n-1
        assert pow(w, n-1, n) == 1
        gs = [gcd(pow(w, (n-1)//p, n)-1, n) for p in factors]
        assert gs == r['factor_order_gcds'] == [1]*len(factors)
        proved.add(n)
    return proved


def legendre(a, p):
    value = pow(a % p, (p-1)//2, p)
    return -1 if value == p-1 else value


def root(a, p):
    assert legendre(a, p) == 1
    q, s = p-1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    c, x, t, m = pow(z, q, p), pow(a, (q+1)//2, p), pow(a, q, p), s
    while t != 1:
        i, y = 0, t
        while y != 1:
            i += 1
            y = y*y % p
        assert i < m
        b = pow(c, 2**(m-i-1), p)
        x, t, c, m = x*b % p, t*b*b % p, b*b % p, i
    assert x*x % p == a % p
    return min(x, p-x)


def residue(a, delta, p):
    value = a[0]+a[1]*delta
    return value.numerator*pow(value.denominator, -1, p) % p


def field_certificate(forms):
    u = (F(-214643, 864256), F(9169, 864256))
    v = (F(1059627, 864256), F(36167, 864256))
    assert add(add(scale(mul(u, u), 16), scale(mul(u, v), -7)), mul(v, v)) == (1, 0)
    assert add(add(scale(v, 9169), scale(u, -36167)), (-20224, 0)) == (0, 0)
    c0, c1 = [add((row[0], 0), add(scale(u, row[1]), scale(v, row[2]))) for row in forms]
    alpha = add(add(scale(v, 2), scale(u, -7)), (2, 0))
    beta = add(add(scale(mul(c0, c0), 16), scale(mul(c0, c1), 7)), mul(c1, c1))
    assert alpha == ALPHA and beta == BETA
    witnesses = [F(7*13*17*19, 2**10*211), F(2**29*63, 211)]
    assert norm(alpha) == E1*witnesses[0]**2 and norm(beta) == E2*witnesses[1]**2
    independence = []
    classes = {(0, 0): 1, (1, 0): E1, (0, 1): E2, (1, 1): 1615}
    assert E1*E2 == 1615*(2*211)**2
    for bits in product((0, 1), repeat=4):
        if not any(bits):
            continue
        parity = (bits[0] ^ bits[1], bits[2] ^ bits[3])
        norm_class = classes[parity]
        reason = 'nonsquare_rational_norm' if norm_class != 1 else 'positive_nonsquare_rational_class_in_imaginary_quadratic_field'
        rational_class = None if norm_class != 1 else classes[(bits[0], bits[2])]
        assert norm_class != 1 or rational_class in (E1, E2, 1615)
        independence.append({'exponents_alpha_alpha_conjugate_beta_beta_conjugate': bits,
                             'norm_squareclass': norm_class, 'rational_squareclass_if_norm_square': rational_class,
                             'nonsquare_reason': reason})
    return {'quadratic_field_radicand': D, 'radicand_prime_factors': [3, 11, 13, 19],
        'n_coordinates': [[rat(x) for x in a] for a in (u, v)],
        'C_row_coordinates': [[rat(x) for x in a] for a in (c0, c1)],
        'alpha_coordinates': [rat(x) for x in alpha], 'beta_coordinates': [rat(x) for x in beta],
        'rational_norms': [rat(norm(a)) for a in (alpha, beta)],
        'rational_norm_squareclasses': [E1, E2], 'rational_norm_square_witnesses': list(map(rat, witnesses)),
        'squareclass_prime_factors': {'2110': [2, 5, 211], '136306': [2, 17, 19, 211], '1615': [5, 17, 19]},
        'four_squareclasses_independence_cases': independence,
        'alpha_square_root_quartic_descending': [110624768, 0, -1369668352, 0, 4319742245],
        'exceptional_primes_not_classified': EXCEPTIONS}


def compose(left, right):
    return tuple(left[right[i]] for i in range(len(right)))


def inverse(permutation):
    return tuple(permutation.index(i) for i in range(len(permutation)))


def group_certificate():
    group = []
    for swap in (0, 1):
        for bits in product((0, 1), repeat=4):
            permutation = [2*(i ^ swap)+(sign ^ bits[i ^ swap]) for i in range(4) for sign in (0, 1)]
            fail = bool(swap or not ((bits[0] == bits[2] == 0) or (bits[1] == bits[3] == 0)))
            group.append({'conjugates_quadratic_field': bool(swap), 'root_sign_bits': list(bits),
                'permutation_of_eight_signed_roots': permutation,
                'abelian_characters_D_E1_E2': [(-1)**swap, (-1)**(bits[0]+bits[1]), (-1)**(bits[2]+bits[3])],
                'quadratic_obstruction': fail, 'n_square_obstruction': bool(swap or bits[0] == bits[1] == 1)})
    permutations = [tuple(g['permutation_of_eight_signed_roots']) for g in group]
    assert len(set(permutations)) == 32
    index = {p: i for i, p in enumerate(permutations)}
    table = [[index[compose(p, q)] for q in permutations] for p in permutations]
    inverses = [index[inverse(p)] for p in permutations]
    classes, remaining = [], set(range(32))
    while remaining:
        i = min(remaining)
        conjugates = sorted({table[table[j][i]][inverses[j]] for j in range(32)})
        assert len({group[j]['quadratic_obstruction'] for j in conjugates}) == 1
        classes.append(conjugates)
        remaining.difference_update(conjugates)
    commutators = sorted({table[table[table[i][j]][inverses[i]]][inverses[j]] for i in range(32) for j in range(32)})
    assert len(commutators) == 4 and all(table[i][j] in commutators for i in commutators for j in commutators)
    identity, flip_alpha, tau = 0, 12, 16
    assert permutations[identity] == tuple(range(8))
    assert group[flip_alpha]['root_sign_bits'] == [1, 1, 0, 0] and flip_alpha in commutators
    assert group[identity]['abelian_characters_D_E1_E2'] == group[flip_alpha]['abelian_characters_D_E1_E2'] == [1, 1, 1]
    assert not group[identity]['quadratic_obstruction'] and group[flip_alpha]['quadratic_obstruction']
    assert table[table[table[8][tau]][inverses[8]]][inverses[tau]] == flip_alpha
    decision = []
    for norms in product((1, -1), repeat=2):
        subset = [i for i, g in enumerate(group[:16]) if g['abelian_characters_D_E1_E2'][1:] == list(norms)]
        assert len(subset) == 4
        passing = [i for i in subset if not group[i]['quadratic_obstruction']]
        decision.append({'norm_characters_E1_E2': norms, 'group_elements': subset,
                         'passing_elements': passing, 'failing_elements': sorted(set(subset)-set(passing))})
    assert sum(g['quadratic_obstruction'] for g in group) == 25
    assert sum(g['n_square_obstruction'] for g in group) == 20
    return {'degree_over_Q': 32, 'degree_over_K': 16, 'elements': group, 'multiplication_table': table,
        'inverse_indices': inverses, 'conjugacy_classes': classes, 'commutator_subgroup_indices': commutators,
        'four_norm_character_cases': decision, 'forbidden_frobenius_elements': 25,
        'quadratic_filter_prime_density': [25, 32], 'n_square_filter_prime_density': [5, 8],
        'same_abelianization_opposite_outcomes': [identity, flip_alpha],
        'explicit_commutator_witness_indices': [8, tau, flip_alpha]}


def prime_control(p):
    assert p not in EXCEPTIONS and p > 2
    character = legendre(D, p)
    assert character in (-1, 1)
    if character == -1:
        return {'prime': p, 'D_character': -1, 'quadratic_obstruction': True,
                'root_of_D': None, 'branches': [], 'four_signs': None, 'norm_characters': None}
    delta = root(D, p)
    branches = []
    for d in (delta, -delta % p):
        u = (-214643+9169*d)*pow(864256, -1, p) % p
        v = (1059627+36167*d)*pow(864256, -1, p) % p
        alpha, beta = residue(ALPHA, d, p), residue(BETA, d, p)
        assert alpha and beta
        signs = [legendre(alpha, p), legendre(beta, p)]
        branches.append({'D_root': d, 'n_coordinates': [u, v], 'alpha_beta': [alpha, beta],
                         'characters_alpha_beta': signs, 'passes': signs == [1, 1]})
    signs = [branches[0]['characters_alpha_beta'][0], branches[1]['characters_alpha_beta'][0],
             branches[0]['characters_alpha_beta'][1], branches[1]['characters_alpha_beta'][1]]
    norms = [legendre(e, p) for e in (E1, E2)]
    assert norms == [signs[0]*signs[1], signs[2]*signs[3]]
    return {'prime': p, 'D_character': 1, 'root_of_D': delta, 'branches': branches,
            'four_signs': signs, 'norm_characters': norms,
            'quadratic_obstruction': not any(b['passes'] for b in branches)}


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    frozen = json.loads((ROOT/'results/joint_torus_annihilators.json').read_text())
    proofs = frozen['prime_certificates']
    proven = verify_primes(proofs)
    field = field_certificate(frozen['normalized_C_forms'])
    group = group_certificate()
    small = [prime_control(p) for p in range(3, 500) if trial_prime(p) and p not in EXCEPTIONS]
    legacy = [prime_control(r['prime']) for r in frozen['uniform_prime_certificates']]
    assert all(r['prime'] in proven for r in legacy)
    for r, old in zip(legacy, frozen['uniform_prime_certificates']):
        assert r['prime'] == old['prime'] and r['D_character'] == 1
        assert r['quadratic_obstruction'] is (not old['weak_filter_survival']['n_square_and_m_norm'])
        assert not r['quadratic_obstruction'] or old['globally_forbidden']
    counts = {'good_primes_below_500': len(small),
        'inert_K_primes': sum(r['D_character'] == -1 for r in small),
        'split_K_primes_rejected': sum(r['D_character'] == 1 and r['quadratic_obstruction'] for r in small),
        'split_K_primes_passing': sum(not r['quadratic_obstruction'] for r in small),
        'legacy_prime_controls': len(legacy), 'legacy_quadratic_rejections': sum(r['quadratic_obstruction'] for r in legacy)}
    assert counts == {'good_primes_below_500': 84, 'inert_K_primes': 43, 'split_K_primes_rejected': 24,
                      'split_K_primes_passing': 17, 'legacy_prime_controls': 25, 'legacy_quadratic_rejections': 9}
    paths = [CHECKPOINT, 'results/joint_torus_annihilators.json', 'results/joint_torus_annihilators_validation.json',
             'results/joint_five_adic_centers.json', 'results/joint_five_adic_centers_validation.json',
             'scripts/joint_galois_characters.py', 'docs/joint-galois-characters.md']
    report = {'status': 'uniform_quadratic_character_filter_with_degree_32_galois_density_theorem',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'field_certificate': field, 'galois_group_certificate': group,
        'prime_certificates': proofs, 'small_prime_controls': small, 'legacy_prime_controls': legacy,
        'finite_control_counts': counts,
        'density_scope': 'Exactly 25/32 for this sufficient obstruction, by Chebotarev; not an empirical density and not the density of all forbidden primes.',
        'noncongruence_scope': 'This quadratic filter has both outcomes among p=1 mod N for every positive N; the full forbidden-prime set is not classified.',
        'uniform_all_offset_consequence': 'A rejected prime divides no gcd(C[n,m],D[n,m]); all its powers may be removed from every integer-center divisor bound.',
        'budgets': {'small_prime_upper_bound_exclusive': 500, 'new_recurrence_orbits': 0,
            'new_offsets': [], 'new_integer_rectangle_scan': False, 'base_1634_trajectory_extended': False},
        'all_joint_pairs_classified': False, 'new_complete_offset_exclusions': 0,
        'sources_sha256': {path: digest(path) for path in paths}}
    (ROOT/'results/joint_galois_characters.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], 'degree': 32, 'density': '25/32', **counts}))


if __name__ == '__main__':
    main()
