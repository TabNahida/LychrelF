"""Replay the both-square filter using polynomial and semidirect arithmetic.

This validator does not import the producer. Its quadratic field is represented
modulo the original elimination polynomial, and its modular square roots use
Cipolla's construction rather than the producer's Tonelli-Shanks routine.
"""

from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INPUT = 'results/joint_torus_square_lifts.json'
CHECKPOINT = 'results/guard_checkpoint_verification.json'
CHECKPOINT_SHA = 'cd8bdb5f31f13395dd0383ea4e4a3b375356f410870701a67b03ce12314beae2'
P = [F(108313205), F(54948608), F(110624768)]
ZERO, ONE = [F(0), F(0)], [F(1), F(0)]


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


def prove_primes(records, old):
    additions = [r for r in records if r['n'] not in {x['n'] for x in old}]
    assert [r['n'] for r in additions] == [2143, 8573]
    assert [r for r in records if r not in additions] == old
    assert len(records) == 54 and [r['n'] for r in records] == sorted({r['n'] for r in records})
    proven = {n for n in range(2, 1001) if trial_prime(n)}
    for r in records:
        n, w = r['n'], r['witness']
        factors = {int(p): e for p, e in r['n_minus_one_factorization'].items()}
        assert n > 1000 and 1 < w < n
        assert factors and all(p in proven and isinstance(e, int) and e > 0 for p, e in factors.items())
        assert prod(p**e for p, e in factors.items()) == n-1
        assert pow(w, n-1, n) == 1
        assert [gcd(n, pow(w, (n-1)//q, n)-1) for q in factors] == r['factor_order_gcds'] == [1]*len(factors)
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
    return [x+y for x, y in zip(a, b)]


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


def norm(a):
    value = times(a, conjugate(a))
    assert value[1] == 0
    return value[0]


def inverse(a):
    return scalar(conjugate(a), 1/norm(a))


def read_rat(pair):
    assert len(pair) == 2 and all(isinstance(x, int) for x in pair)
    assert pair[1] > 0 and gcd(*pair) == 1
    return F(*pair)


def convert(saved, delta):
    constant, coefficient = map(read_rat, saved)
    return plus([constant, F(0)], scalar(delta, coefficient))


def square_rational(q):
    return q > 0 and isqrt(q.numerator)**2 == q.numerator and isqrt(q.denominator)**2 == q.denominator


def verify_field(saved, old, torus, proven):
    d = saved['quadratic_field_radicand']
    assert d == -8151 and d % 4 == 1 and -prod([3, 11, 13, 19]) == d
    assert list(reversed(P)) == torus['elimination_quadratic_u2_u_1']
    assert P[1]**2-4*P[0]*P[2] == d*2347264**2
    u = [F(0), F(1)]
    v = [F(20224, 9169), F(36167, 9169)]
    delta = [F(214643, 9169), F(864256, 9169)]
    assert times(delta, delta) == [d, 0] and conjugate(delta) == scalar(delta, -1)
    assert [convert(a, delta) for a in old['n_coordinates']] == [u, v]
    assert plus(plus(scalar(times(u, u), 16), scalar(times(u, v), -7)), times(v, v)) == ONE
    c0, c1 = [plus([F(row[0]), F(0)], plus(scalar(u, row[1]), scalar(v, row[2])))
              for row in torus['normalized_C_forms']]
    alpha = plus(plus(scalar(v, 2), scalar(u, -7)), [2, 0])
    beta = plus(plus(scalar(times(c0, c0), 16), scalar(times(c0, c1), 7)), times(c1, c1))
    trace = plus(scalar(c0, -7), scalar(c1, -2))
    for label, actual in [('alpha_coordinates', alpha), ('beta_coordinates', beta),
                          ('c0_coordinates', c0), ('trace_numerator_coordinates', trace)]:
        assert convert(saved[label], delta) == actual
    assert saved['alpha_coordinates'] == old['alpha_coordinates']
    assert saved['beta_coordinates'] == old['beta_coordinates']
    assert [convert(a, delta) for a in old['C_row_coordinates']] == [c0, c1]
    assert trace == plus([F(24105600, 211), 0], scalar(delta, F(-221568, 211)))
    assert plus(times(trace, trace), scalar(beta, -4)) == scalar(times(c0, c0), -15)
    relative_norm = plus([4, 0], scalar(times(times(trace, trace), inverse(beta)), -1))
    assert relative_norm == times(scalar(times(c0, c0), 15), inverse(beta))
    assert relative_norm == convert(saved['relative_mu_norm_coordinates'], delta)
    assert saved['trace_discriminant_identity'] == 'T^2-4*beta=-15*c0^2'
    c0_norm = norm(c0)
    assert c0_norm == read_rat(saved['c0_rational_norm']) == F(3374411808768, 211)
    factorizations = [saved['c0_norm_factorization_numerator'], saved['c0_norm_factorization_denominator']]
    for part, factors in zip((c0_norm.numerator, c0_norm.denominator), factorizations):
        assert all(int(p) in proven and isinstance(e, int) and e > 0 for p, e in factors.items())
        assert prod(int(p)**e for p, e in factors.items()) == part
    assert factorizations == [{'2': 17, '3': 1, '7': 1, '11': 1, '13': 1, '8573': 1}, {'211': 1}]
    classes = saved['rational_squareclass_generators']
    supports = saved['rational_squareclass_prime_supports']
    assert classes == [2110, 136306, 15]
    assert supports == [[2, 5, 211], [2, 17, 19, 211], [3, 5]]
    for value, support in zip(classes, supports):
        assert len(set(support)) == len(support) and all(p in proven for p in support)
        assert prod(support) == value
    assert [norm(alpha), norm(beta)] == list(map(read_rat, old['rational_norms']))
    for value, squareclass in zip((norm(alpha), norm(beta)), classes):
        assert square_rational(value/squareclass)
    # Norm support is computed directly from the five exponent positions.
    cases = saved['five_squareclass_independence_cases']
    masks = list(product((0, 1), repeat=5))[1:]
    assert len(cases) == 31
    norm_obstructions, rational_classes = 0, set()
    for bits, record in zip(masks, cases):
        assert record['exponents_alpha_alpha_conjugate_beta_beta_conjugate_15'] == list(bits)
        support = set()
        for bit, primes in zip(bits, (supports[0], supports[0], supports[1], supports[1], [])):
            if bit:
                support.symmetric_difference_update(primes)
        assert prod(support) == record['norm_squareclass']
        if support:
            norm_obstructions += 1
            assert record['positive_rational_class_if_norm_square'] is None
        else:
            assert bits[0] == bits[1] and bits[2] == bits[3]
            rational_support = set()
            for bit, primes in zip((bits[0], bits[2], bits[4]), supports):
                if bit:
                    rational_support.symmetric_difference_update(primes)
            value = prod(rational_support)
            assert value == record['positive_rational_class_if_norm_square']
            assert d < 0 < value and isqrt(value)**2 != value
            rational_classes.add(value)
    assert norm_obstructions == 24
    assert rational_classes == {2110, 136306, 15, 1615, 1266, 2044590, 969}
    # Four basis monomials 1, eta, eta', eta*eta' over K certify the two
    # relative norms without using the producer's quadratic-pair arithmetic.
    beta_conjugate = conjugate(beta)

    def extension_product(a, b):
        result = [ZERO[:] for _ in range(4)]
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                term = times(x, y)
                if i & j & 1:
                    term = times(term, beta)
                if i & j & 2:
                    term = times(term, beta_conjugate)
                result[i ^ j] = plus(result[i ^ j], term)
        return result

    def flip(a, bit):
        return [scalar(x, -1 if i & bit else 1) for i, x in enumerate(a)]

    mu = [[F(2), F(0)], times(trace, inverse(beta)), ZERO[:], ZERO[:]]
    mu_conjugate = [[F(2), F(0)], ZERO[:], times(conjugate(trace), inverse(beta_conjugate)), ZERO[:]]
    assert extension_product(mu, flip(mu, 1)) == [relative_norm, ZERO, ZERO, ZERO]
    assert extension_product(mu_conjugate, flip(mu_conjugate, 2)) == [conjugate(relative_norm), ZERO, ZERO, ZERO]
    combined = extension_product(mu, mu_conjugate)
    assert extension_product(combined, flip(combined, 2)) == extension_product(
        extension_product(mu, mu), [conjugate(relative_norm), ZERO, ZERO, ZERO])
    # The square-kernel lemma in the document reduces independence to these
    # three nonsquare claims. Rational norms certify the first two; a positive
    # rational nonsquare certifies the beta-twisted third claim.
    for value in (scalar(beta, 15), scalar(beta_conjugate, 15)):
        assert square_rational(norm(value)/136306) and not square_rational(norm(value))
    twisted = times(scalar(beta_conjugate, 15), beta)
    assert twisted[1] == 0 and square_rational(twisted[0]/2044590)
    assert twisted[0] > 0 and not square_rational(twisted[0])
    assert saved['mu_squareclass_independence_obstructions'] == [
        {'element': 'mu', 'relative_norm_squareclass': '15*beta',
         'nonsquare_reason': 'Its rational norm has squareclass 136306.'},
        {'element': 'mu_conjugate', 'relative_norm_squareclass': '15*beta_conjugate',
         'nonsquare_reason': 'Its rational norm has squareclass 136306.'},
        {'element': 'mu*mu_conjugate', 'relative_norm_squareclass': '15*beta_conjugate in K(sqrt(beta))',
         'base_squareclass_test': '15*beta_conjugate has nonsquare rational norm',
         'beta_twisted_rational_squareclass': 2044590}]
    assert saved['degree_tower_over_K'] == [1, 32, 128] and saved['degree_over_Q'] == 256
    exceptions = saved['exceptional_primes_not_classified']
    assert exceptions == [2, 3, 5, 7, 11, 13, 17, 19, 53, 173, 211, 8573]
    assert all(p in proven for p in exceptions)
    for value in [*u, *v, *c0, *c1, *trace, *alpha, *beta, *relative_norm]:
        denominator = F(value).denominator
        for p in exceptions:
            while denominator % p == 0:
                denominator //= p
        assert denominator == 1
    for value in [F(d), norm(alpha), norm(beta), norm(c0), norm(relative_norm)]:
        for part in (abs(value.numerator), value.denominator):
            assert part > 0
            for p in exceptions:
                while part % p == 0:
                    part //= p
            assert part == 1
    s = [[F(-3, 2), F(1, 2)], [F(-8), F(2)]]
    assert s[0][0]*s[1][1]-s[0][1]*s[1][0] == 1
    assert [[sum(s[i][k]*s[k][j] for k in range(2)) for j in range(2)] for i in range(2)] == [[F(-7, 4), F(1, 4)], [-4, 0]]
    return u, v, c0, c1, alpha, beta


def verify_group(saved):
    labels = list(product(range(2), range(2), range(2), range(2), range(4), range(4)))
    index = {g: i for i, g in enumerate(labels)}

    def multiply(i, j):
        t, s, *tail = labels[i]
        u, r, *other = labels[j]
        a, k = tail[:2], tail[2:]
        b, ell = other[:2], other[2:]
        return index[(t ^ u, s ^ r,
                      *(a[h] ^ b[h ^ t] for h in range(2)),
                      *((k[h]+(-1)**s*ell[h ^ t]) % 4 for h in range(2)))]

    def invert(i):
        t, s, a0, a1, k0, k1 = labels[i]
        a, k = (a0, a1), (k0, k1)
        return index[(t, s, *(a[h ^ t] for h in range(2)),
                      *((-(-1)**s*k[h ^ t]) % 4 for h in range(2)))]

    records = saved['elements']
    assert saved['group_order'] == len(records) == len(labels) == 256
    permutations, rejected, old_rejected = [], [], []
    for g, row in zip(labels, records):
        t, s, a0, a1, k0, k1 = g
        a, k = (a0, a1), (k0, k1)
        assert list(g) == row['label_swap_reflect_alpha0_alpha1_rotation0_rotation1']
        permutation = [2*(branch ^ t)+(sign ^ a[branch ^ t]) for branch in range(2) for sign in range(2)]
        permutation += [4+4*(branch ^ t)+(k[branch ^ t]+(-1)**s*j) % 4
                        for branch in range(2) for j in range(4)]
        assert permutation == row['permutation_of_twelve_radicals']
        assert sorted(permutation) == list(range(12))
        permutations.append(permutation)
        # Derive the new predicate from fixed signed roots, not the producer's
        # condition on k: fixing eta requires k even and fixing an m radical
        # witnesses one of the two trace-plus-two squares.
        passing = not t and any(a[b] == 0 and k[b] % 2 == 0 and
            any(permutation[4+4*b+j] == 4+4*b+j for j in range(4)) for b in range(2))
        old_passing = not t and any(a[b] == 0 and k[b] % 2 == 0 for b in range(2))
        assert row['both_square_filter_rejects'] is (not passing)
        assert row['old_filter_rejects'] is (not old_passing)
        assert row['quadratic_characters_D_E1_E2_15'] == [(-1)**t, (-1)**(a0+a1), (-1)**(k0+k1), (-1)**s]
        rejected.append(not passing)
        old_rejected.append(not old_passing)
    table = [[multiply(i, j) for j in range(256)] for i in range(256)]
    inverses = [invert(i) for i in range(256)]
    assert inverses == saved['inverse_indices']
    for i in range(256):
        assert table[i][inverses[i]] == table[inverses[i]][i] == 0
        for j in range(256):
            assert [permutations[i][permutations[j][x]] for x in range(12)] == permutations[table[i][j]]
    # The faithful permutation realization proves associativity for all triples.
    assert len({tuple(p) for p in permutations}) == 256
    generators = saved['generator_indices']
    assert generators == [32, 16, 4, 1, 64, 128]
    assert saved['generator_names'] == ['a0', 'a1', 'r0', 'r1', 's', 'tau']
    edges = [[table[g][i] for g in generators] for i in range(256)]
    assert edges == saved['left_generator_edges']
    reached, pending = {0}, [0]
    while pending:
        for j in edges[pending.pop()]:
            if j not in reached:
                reached.add(j)
                pending.append(j)
    assert len(reached) == 256
    classes, remaining = [], set(range(256))
    while remaining:
        element = min(remaining)
        conjugates = sorted({table[table[g][element]][inverses[g]] for g in range(256)})
        assert len({rejected[j] for j in conjugates}) == len({old_rejected[j] for j in conjugates}) == 1
        classes.append(conjugates)
        remaining.difference_update(conjugates)
    assert classes == saved['conjugacy_classes']
    commutators = sorted({table[table[table[i][j]][inverses[i]]][inverses[j]] for i in range(256) for j in range(256)})
    assert commutators == saved['commutator_subgroup_indices'] and len(commutators) == 16
    assert all(table[i][j] in commutators for i in commutators for j in commutators)
    assert set(commutators) == {i for i, r in enumerate(records) if r['quadratic_characters_D_E1_E2_15'] == [1]*4}
    counts = []
    for t, s in product(range(2), repeat=2):
        indices = [i for i, g in enumerate(labels) if g[:2] == (t, s)]
        counts.append({'K_conjugation_bit': t, 'sqrt15_sign_bit': s, 'elements': len(indices),
                       'old_passing': sum(not old_rejected[i] for i in indices),
                       'both_square_passing': sum(not rejected[i] for i in indices)})
    assert counts == saved['passing_counts_by_K_and_sqrt15']
    assert [r['elements'] for r in counts] == [64]*4
    assert [r['old_passing'] for r in counts] == [28, 28, 0, 0]
    assert [r['both_square_passing'] for r in counts] == [15, 28, 0, 0]
    assert sum(rejected) == 213 and sum(old_rejected) == 200
    assert all(not old or new for old, new in zip(old_rejected, rejected))
    assert saved['exact_filter_density'] == [213, 256]
    assert saved['inherited_filter_density'] == [25, 32]
    assert saved['additional_rejected_density'] == [13, 256]
    return len(classes)


def character(a, p):
    residue = pow(a % p, (p-1)//2, p)
    return -1 if residue == p-1 else residue


def square_root(a, p):
    """Cipolla square root with deterministic choice of the extension."""
    assert character(a, p) == 1
    b = 0
    while character(b*b-a, p) != -1:
        b += 1
    nonsquare = (b*b-a) % p

    def mul(x, y):
        return ((x[0]*y[0]+nonsquare*x[1]*y[1]) % p,
                (x[0]*y[1]+x[1]*y[0]) % p)

    result, current, exponent = (1, 0), (b, 1), (p+1)//2
    while exponent:
        if exponent & 1:
            result = mul(result, current)
        current = mul(current, current)
        exponent //= 2
    assert result[1] == 0 and result[0]**2 % p == a % p
    return min(result[0], p-result[0])


def evaluate(poly, u, p):
    value = 0
    for q in reversed(poly):
        q = F(q)
        value = (value*u+q.numerator*pow(q.denominator, -1, p)) % p
    return value


def matrix_product(a, b, p):
    return [[sum(a[i][k]*b[k][j] for k in range(2)) % p for j in range(2)] for i in range(2)]


def determinant(a, p):
    return (a[0][0]*a[1][1]-a[0][1]*a[1][0]) % p


def square_witness(y, p):
    trace_plus_two = (y[0][0]+y[1][1]+2) % p
    assert determinant(y, p) == 1 and trace_plus_two
    if character(trace_plus_two, p) != 1:
        return 0
    z = square_root(trace_plus_two, p)
    root = [[(y[i][j]+int(i == j))*pow(z, -1, p) % p for j in range(2)] for i in range(2)]
    assert determinant(root, p) == 1 and matrix_product(root, root, p) == y
    return 1


def verify_control(row, prior, proven, polynomials, exceptions, legacy=None):
    p = row['prime']
    assert p == prior['prime'] and p in proven and p not in exceptions
    d_character, fifteen = character(-8151, p), character(15, p)
    assert row['D_character'] == prior['D_character'] == d_character
    assert row['character_15'] == fifteen
    assert row['old_filter_rejects'] is prior['quadratic_obstruction']
    if d_character == -1:
        assert row['branches'] == [] and row['both_square_filter_rejects'] is True
        assert row['old_filter_rejects'] is True
        if legacy:
            assert not legacy['n_candidates']
            assert legacy['weak_filter_survival']['both_square'] is False
            assert legacy['globally_forbidden'] is True
        return 0, 0, 0
    delta = square_root(-8151, p)
    assert delta == prior['root_of_D']
    assert len(row['branches']) == len(prior['branches']) == 2
    _, _, c0_poly, c1_poly, alpha_poly, beta_poly = polynomials
    branches, witnesses, m_signs = [], 0, 0
    points = []
    for d_root, old in zip((delta, -delta % p), prior['branches']):
        u = (-54948608+2347264*d_root)*pow(221249536, -1, p) % p
        v = (20224+36167*u)*pow(9169, -1, p) % p
        assert evaluate(P, u, p) == 0 and old['n_coordinates'] == [u, v]
        c0, c1, alpha, beta = [evaluate(poly, u, p) for poly in (c0_poly, c1_poly, alpha_poly, beta_poly)]
        assert alpha == (2*v-7*u+2) % p and beta == (16*c0*c0+7*c0*c1+c1*c1) % p
        assert c0 and alpha and beta and old['alpha_beta'] == [alpha, beta]
        n_matrix = [[(-7*u+v) % p, u], [-16*u % p, v]]
        witnesses += square_witness(n_matrix, p)
        eta, mus, chars = None, [], []
        if character(beta, p) == 1:
            eta = square_root(beta, p)
            for sign in (1, -1):
                scalar_mod = sign*pow(eta, -1, p)
                y = [[value*scalar_mod % p for value in r]
                     for r in [[-7*c0-c1, c0], [-16*c0, -c1]]]
                assert determinant(y, p) == 1
                mu = (y[0][0]+y[1][1]+2) % p
                assert mu
                mus.append(mu)
                chars.append(character(mu, p))
                witnesses += square_witness(y, p)
                m_signs += 1
            assert prod(chars) == fifteen and prod(mus) % p == 15*c0*c0*pow(beta, -1, p) % p
        passing = character(alpha, p) == 1 and any(c == 1 for c in chars)
        branches.append({'n_coordinates': [u, v], 'C_row': [c0, c1], 'alpha_beta': [alpha, beta],
                         'beta_square_root': eta, 'm_trace_plus_two_values': mus,
                         'm_trace_plus_two_characters': chars, 'passes_both_square_filter': passing})
        points.append((u, v))
    assert row['branches'] == branches and len(set(points)) == 2
    rejected = not any(b['passes_both_square_filter'] for b in branches)
    assert row['both_square_filter_rejects'] is rejected
    assert not row['old_filter_rejects'] or rejected
    if legacy:
        assert sorted(points) == sorted(tuple(r['coordinates']) for r in legacy['n_candidates'])
        assert rejected is (not legacy['weak_filter_survival']['both_square'])
        assert not rejected or legacy['globally_forbidden']
    return 2, m_signs, witnesses


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    assert preserved == 864
    data = json.loads((ROOT/INPUT).read_text())
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    for path, expected in data['sources_sha256'].items():
        assert digest(path) == expected, path
    old = json.loads((ROOT/'results/joint_galois_characters.json').read_text())
    torus = json.loads((ROOT/'results/joint_torus_annihilators.json').read_text())
    validation = json.loads((ROOT/'results/joint_torus_annihilators_validation.json').read_text())
    assert validation['complete_algebraic_n_and_m_candidate_sets_verified'] is True
    assert validation['exact_determinant_line_and_quadratic_elimination_verified'] is True
    assert validation['sources_sha256']['results/joint_torus_annihilators.json'] == digest('results/joint_torus_annihilators.json')
    proven = prove_primes(data['prime_certificates'], old['prime_certificates'])
    field = data['field_certificate']
    polynomials = verify_field(field, old['field_certificate'], torus, proven)
    conjugacy_count = verify_group(data['galois_group_certificate'])
    small, large = data['inherited_small_prime_controls'], data['inherited_large_prime_controls']
    assert [r['prime'] for r in small] == [r['prime'] for r in old['small_prime_controls']]
    assert [r['prime'] for r in large] == [r['prime'] for r in old['legacy_prime_controls']]
    assert [r['prime'] for r in large] == [r['prime'] for r in torus['uniform_prime_certificates']]
    totals = [0, 0, 0]
    for row, prior in zip(small, old['small_prime_controls']):
        totals = [a+b for a, b in zip(totals, verify_control(row, prior, proven, polynomials, field['exceptional_primes_not_classified']))]
    for row, prior, legacy in zip(large, old['legacy_prime_controls'], torus['uniform_prime_certificates']):
        totals = [a+b for a, b in zip(totals, verify_control(row, prior, proven, polynomials, field['exceptional_primes_not_classified'], legacy))]
    counts = {label: {'primes': len(rows), 'old_rejected': sum(r['old_filter_rejects'] for r in rows),
                     'both_square_rejected': sum(r['both_square_filter_rejects'] for r in rows),
                     'newly_rejected_primes': [r['prime'] for r in rows if r['both_square_filter_rejects'] and not r['old_filter_rejects']]}
              for label, rows in (('inherited_small_controls', small), ('inherited_large_controls', large))}
    assert counts == data['finite_control_counts'] == {
        'inherited_small_controls': {'primes': 84, 'old_rejected': 67, 'both_square_rejected': 72,
                                    'newly_rejected_primes': [67, 113, 127, 349, 367]},
        'inherited_large_controls': {'primes': 25, 'old_rejected': 9, 'both_square_rejected': 10,
                                    'newly_rejected_primes': [32938729]}}
    assert data['budgets'] == {'new_arbitrary_prime_scan': False, 'small_control_primes_inherited_unchanged': True,
        'new_recurrence_orbits': 0, 'new_offsets': [], 'group_order': 256,
        'new_integer_rectangle_scan': False, 'base_1634_trajectory_extended': False}
    assert data['all_joint_pairs_classified'] is False and data['new_complete_offset_exclusions'] == 0
    paths = [INPUT, 'scripts/joint_torus_square_lifts_validate.py', *data['sources_sha256']]
    report = {'status': 'both_square_field_arithmetic_galois_counts_and_modular_witnesses_independently_verified',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': preserved,
        'original_u_quadratic_basis_reconstruction_verified': True,
        'trace_discriminant_and_relative_norm_identities_verified': True,
        'five_squareclass_independence_cases_checked': 31,
        'further_squareclass_independence_obstructions_checked': 3,
        'relative_norms_replayed_in_four_monomial_extension_basis': True,
        'exceptional_prime_support_for_integrality_units_and_ramification_verified': True,
        'degree_tower_over_K': [1, 32, 128], 'degree_over_Q': 256,
        'group_elements_verified': 256, 'group_products_verified': 65536,
        'faithful_permutation_action_establishes_associativity': True,
        'generator_edges_verified': 1536, 'conjugacy_classes_verified': conjugacy_count,
        'commutator_subgroup_order': 16,
        'exact_filter_density': [213, 256], 'additional_rejected_density': [13, 256],
        'density_basis': 'The documented Chebotarev deduction uses exact square-class independence and the conjugacy-invariant group count, not finite sampling.',
        'recursive_nonleaf_primality_certificates_replayed': 54,
        'inherited_controls_unchanged': True, 'finite_control_counts': counts,
        'split_branches_replayed': totals[0], 'm_sign_matrices_replayed': totals[1],
        'explicit_norm_one_matrix_square_roots_verified': totals[2],
        'new_complete_offset_exclusions': 0, 'all_joint_pairs_classified': False,
        'sources_sha256': {path: digest(path) for path in paths}}
    (ROOT/'results/joint_torus_square_lifts_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'sources_sha256'}))


if __name__ == '__main__':
    main()
