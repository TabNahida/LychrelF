"""Independent exact algebra controls for the width-fifteen pumping review.

No producer or existing validator arithmetic is imported. The full template
inventory is covered by its separate frozen validator, not rerun here.
"""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import gcd, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
A = [[F(-3, 4), F(-1, 2)], [F(1, 2), F(-1)]]
Q = [[F(4), F(-1)], [F(-1), F(4)]]
QI = [[F(4, 15), F(1, 15)], [F(1, 15), F(4, 15)]]


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, column)) for column in zip(*b)] for row in a]


def tr(a):
    return list(map(list, zip(*a)))


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def linear(*terms):
    return [sum(scale*row[i] for scale, row in terms) for i in range(len(terms[0][1]))]


def product(a, b):
    """Full coefficient map of the product of two homogeneous linear forms."""
    result = {}
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            key = tuple(sorted((i, j)))
            result[key] = result.get(key, F(0)) + x*y
    return result


def quadratic(a, b, c, d, e):
    terms = [product(a, a), product(a, b), product(b, b)]
    return {key: sum(scale*term[key] for scale, term in zip((c, d, e), terms))
            for key in terms[0]}


def fixed_edge(p, t, old, new):
    cl, cr, dl, dr, el, er, hl, hr = old
    nl, nr, ml, mr, kl, kr, jl, jr = new
    base, one = eye(4)[2:]
    sy = linear((1, p), (-hl, one), (jl, base))
    high = linear((1, sy), (jr, one), (-hr, base))
    low = linear((F(1, 4), sy), (-1, high), (F(-1, 2), t),
                 (F(2*(nl+cr+ml)+kl+er, 4), base),
                 (F(-2*(cl+nr+dl)-el-kr, 4), one))
    image = linear((2, low), (2, high), (cl+nr+mr, one), (-(nl+cr+dr), base))
    return low, image, high


def norm_certificates(rows):
    assert mm(mm(tr(A), Q), A) == Q
    assert mm(mm(A, QI), tr(A)) == QI
    assert mm(Q, QI) == eye(2)
    inverse = [[F(8, 15), F(-2, 15)], [F(2, 15), F(7, 15)]]
    assert mm([[eye(2)[i][j]-A[i][j] for j in range(2)] for i in range(2)], inverse) == eye(2)
    bounded = []
    for row in rows:
        p, t, base, one = eye(4)
        bits = row['initial_state']['carries']
        pp, tt, _ = fixed_edge(p, t, bits, bits)
        assert [pp[:2], tt[:2]] == A
        fixed = mm(inverse, [pp[2:], tt[2:]])
        assert fixed == [[F(x) for x in pair] for pair in row['fixed_point_coefficients_b_one']]
        initial = [[F(x[0], x[2]), F(x[1], x[2])] for x in
                   (row['initial_state']['low_digit'], row['initial_state']['high_image_digit'])]
        u, v = [[a-b for a, b in zip(x, y)] for x, y in zip(initial, fixed)]
        q0 = quadratic(u, v, 4, -2, 4)
        keys = [(0, 0), (0, 1), (1, 1)]
        assert [q0[k] for k in keys] == list(map(F, row['initial_norm_coefficients_b2_b_one']))
        x, y = p, t
        for suffix in row['suffix']:
            following = list(map(int, suffix))
            x, y, high = fixed_edge(x, y, bits, following)
            bits = following
        center = (linear((-1, x), (4, y), (2*bits[4]+bits[6], one),
                         (-(2*bits[5]+bits[7]), base)) if row['parity'] == 'odd'
                  else linear((1, x), (-1, high)))
        assert center == list(map(F, row['suffix_center_coefficients_p_t_b_one']))
        offset = linear((center[0], fixed[0]), (center[1], fixed[1]), (1, center[2:]))
        dual = mm(mm([center[:2]], QI), tr([center[:2]]))[0][0]
        ell2 = product(offset, offset)
        coefficients = [ell2[k]-dual*q0[k] for k in keys]
        assert coefficients == list(map(F, row['necessary_nonpositive_polynomial_b2_b_one']))
        bound = row['necessary_maximum_base']
        if bound is not None:
            if row['finite_divisor_identity_375']:
                assert bound == 9 and offset == [0, 0]
                assert [q0[k] for k in keys] == [F(1, 15), F(29, 120), F(19, 60)]
            else:
                a, b, c = coefficients
                first = bound+1
                assert a > 0 and a*first**2+b*first+c > 0 and 2*a*first+b > 0
            domain = row['initial_domain']
            assert [b for b in range(2, bound+1) if b % domain['modulus'] == domain['residue']] == [2]
            bounded.append(row['id'])
    assert len(rows) == 25 and len(bounded) == 16
    assert [32*8-16**2, 32*45-2*16*45, 32*75-45**2] == [0, 0, 375]
    return {'certificates': len(rows), 'bounded_to_base_two_forms': len(bounded),
            'unbounded_forms': len(rows)-len(bounded), 'divisor_orientations': 2}


def recurrence_controls(records):
    operators = {}
    terms = {}
    for name, k, j, denominator, initial, residual in (
        ('51326', 7, 2, 65536,
         [[F(64361, 65536), F(80466, 65536)], [F(16237, 32768), F(8282, 32768)], [1, 0], [0, 1]],
         [-1, 4, -1, 1]),
        ('27026', 2, 4, 16384,
         [[F(1, 16), F(-2, 16)], [F(5, 8), F(-2, 8)], [1, 0], [0, 1]],
         [F(1451, 1024), F(3346, 1024), F(-2182, 1024), F(2707, 1024)])):
        matrix = [[-3, -2, k, -k], [2, -4, j, -j], [0, 0, 4, 0], [0, 0, 0, 4]]
        square, identity = mm(matrix, matrix), eye(4)
        cube = mm(square, matrix)
        assert all(cube[i][j]+3*square[i][j]-12*matrix[i][j]-64*identity[i][j] == 0
                   for i in range(4) for j in range(4))
        if name == '51326':
            poly = [[square[i][j]+7*matrix[i][j]+16*identity[i][j] for j in range(4)] for i in range(4)]
            assert mm([residual], poly) == [[0]*4]
        values, current = [], initial
        for n in range(33):
            numerator = [x*denominator for x in mm([residual], current)[0]]
            assert all(x.denominator == 1 for x in numerator)
            values.append(list(map(int, numerator)))
            current = mm(matrix, current)
        assert values == records[name]['terms_zero_through_32']
        assert [n for n, (c, d) in enumerate(values) if d % c == 0] == [0]
        assert all(c % 8 == 7 for c, _ in values)
        operators[name], terms[name] = matrix, values
    large = records['51326']
    (c0, d0), (c1, d1) = terms['51326'][:2]
    assert c0*d1-c1*d0 == -2**19*5*11*101 == large['wronskian_at_zero']
    assert c1*c1+7*c0*c1+16*c0*c0 == 2**19*6137 == large['quadratic_norm_at_zero']
    # Symbolic identities, independent of any finite recurrence prefix.
    x, y = [F(1), F(0)], [F(0), F(1)]
    z = linear((-16, x), (-7, y))
    before, after = quadratic(x, y, 16, 7, 1), quadratic(y, z, 16, 7, 1)
    assert after == {k: 16*v for k, v in before.items()}
    assert 0*(-7)-1*(-16) == 16  # Determinant of the recurrence transfer.
    assert (2**19*6137) % 101 == 72 and pow(72, 50, 101) == 100
    assert sorted(d for d in range(-55, 56) if d and 55 % d == 0 and d % 8 == 7) == [-1, 55]
    return {'all_index_operator_identities': 2, 'exact_terms_per_sequence': 33,
            'integer_center_indices': {'27026': [0], '51326': [0]},
            'wronskian_multiplier': 16, 'norm_multiplier': 16}


def conic_control(record):
    t0 = [[F(-17, 240), F(1, 120)], [F(11, 120), F(17, 60)]]
    determinant = t0[0][0]*t0[1][1]-t0[0][1]*t0[1][0]
    inverse = [[t0[1][1]/determinant, -t0[0][1]/determinant],
               [-t0[1][0]/determinant, t0[0][0]/determinant]]
    assert mm(t0, inverse) == eye(2)
    left = [F(1451, 1024), F(1673, 512)]
    assert mm(mm([left], QI), tr([left])) == [[4]]
    transformed = mm([[1, 0], [0, 1], [3264, -11664]], inverse)
    u, v = tr(transformed)
    expanded = quadratic(u, v, F(4, 15), F(2, 15), F(4, 15))
    expanded[(2, 2)] -= 4*16384**2
    keys = [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2)]
    denominator = lcm(*(expanded[k].denominator for k in keys))
    integers = [int(denominator*expanded[k]) for k in keys]
    common = gcd(*integers)
    assert [x//common for x in integers] == record['conic_coefficients'] == [38, -29, 8, 586320, -281280, 1758438400]
    assert 1758438400 == 2**10*5**2*149*461
    assert 586320 % 5 == 281280 % 5 == 0 and 1758438400 % 125 != 0
    initial, seen, orbit = (23216 % 149, 53536 % 149), set(), []
    current = initial
    while current not in seen:
        seen.add(current)
        residue = (current[0]*(-17)*pow(240, -1, 149)+current[1]*11*pow(120, -1, 149)-3264) % 149
        assert residue != 0
        orbit.append({'dual_row': list(current), 'normalized_C': residue})
        current = tuple(sum(current[i]*int(4*A[i][j]) for i in range(2))*pow(4, -1, 149) % 149 for j in range(2))
    assert current == initial and len(orbit) == 25
    assert orbit == record['normalized_dual_row_mod149_period']
    assert sorted(d for d in range(-2305, 2306) if d and 2305 % d == 0 and d % 8 == 7) == [-2305, -1]
    return {'conic_coefficients': [x//common for x in integers],
            'complete_mod149_orbit': 25, 'integer_base_numerator_targets': [-1, -2305]}


def main():
    owner_files = ['docs/width15-carry-pumping.md', 'scripts/probe_width15_carry_pumping.py',
                   'scripts/validate_width15_carry_pumping.py', 'results/width15_carry_pumping.json',
                   'results/width15_carry_pumping_audit.json.gz', 'results/width15_carry_pumping_validation.json']
    report = json.loads((ROOT/owner_files[3]).read_text())
    validation = json.loads((ROOT/owner_files[5]).read_text())
    for source in (report, validation):
        for path, digest in source['source_sha256'].items():
            assert sha256((ROOT/path).read_bytes()).hexdigest() == digest, path
    assert report['proved_and_unresolved_status_counts'] == validation['proved_and_unresolved_status_counts']
    assert report['template_count'] == 245322
    assert sum(report['proved_and_unresolved_status_counts'].values()) == 245322
    sources = owner_files + ['docs/width15-carry-pumping-review.md', 'scripts/review_width15_carry_pumping.py']
    result = {'status': 'independent_conceptual_review_and_exact_algebra_controls_passed',
              'conceptual_defects_found': [], 'owner_files_modified': False,
              'norm_controls': norm_certificates(report['norm_certificates']),
              'recurrence_controls': recurrence_controls(report['new_base_recurrences']),
              'conic_controls': conic_control(report['new_base_recurrences']['27026']),
              'quantifier_review': {'all_repetition_conclusions': 245307, 'unresolved_templates': 15,
                  'finite_repetition_budget': 32, 'arbitrary_excursions_classified': False,
                  'target_recurrence_equations_solved': False},
              'sources_and_artifacts_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
              'scope': 'Independent proof review and exact algebra controls. The frozen full inventory validator is not rerun or replaced.'}
    (ROOT/'results/width15_carry_pumping_review.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'sources_and_artifacts_sha256'}))


if __name__ == '__main__':
    main()
