"""Independent Fraction-domain and algebra audit of the dyadic hierarchy."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

from validate_base2906_carry_structure import affine, edge, record, restrict, saved_domain

ROOT = Path(__file__).resolve().parents[1]


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, column)) for column in zip(*b)] for row in a]


def transpose(a):
    return list(map(list, zip(*a)))


def scalar_product(a, b):
    return [a[0]*b[0], a[0]*b[1]+a[1]*b[0], a[1]*b[1]]


def algebra_controls(report):
    a = [[F(-3, 4), F(-1, 2)], [F(1, 2), F(-1)]]
    q = [[F(4), F(-1)], [F(-1), F(4)]]
    inv = [[F(4, 15), F(1, 15)], [F(1, 15), F(4, 15)]]
    assert mm(mm(transpose(a), q), a) == q
    assert mm(q, inv) == [[1, 0], [0, 1]]
    z = [F(-17, 240), F(11, 120)]
    assert mm(mm([z], q), transpose([z])) == [[F(1, 15)]]
    for row, desired in (([F(1), F(0)], F(4, 225)),
                         ([F(0), F(1)], F(4, 225)),
                         ([F(1, 4), F(-1, 2)], F(1, 225))):
        assert mm(mm([row], inv), transpose([row]))[0][0]/15 == desired
    identity = [[int(i == j) for j in range(3)] for i in range(3)]
    for name in ('coefficient_operator', 'lucas_square_operator'):
        matrix = report[name]
        square = mm(matrix, matrix)
        cube = mm(square, matrix)
        assert all(cube[i][j]+3*square[i][j]-12*matrix[i][j]-64*identity[i][j] == 0
                   for i in range(3) for j in range(3))
    u, v = [16, 104], [11, 34]
    uu, uv, vv = scalar_product(u, u), scalar_product(u, v), scalar_product(v, v)
    assert [uu[i]-7*uv[i]+16*vv[i] for i in range(3)] == [120*x for x in (8, 29, 38)]
    # Multiplication in Z[lambda]/(lambda^2+7lambda+16) confirms
    # (2,lambda+3)*[[ -3,-2],[2,-4]]=lambda*(2,lambda+3).
    assert [-3*2+2*3, 2] == [0, 2]
    assert [-2*2-4*3, -4] == [-16, -4]
    return {'real_norm_invariance': True, 'dual_bounds_checked': 3,
            'cubic_operator_identities': 2, 'quadratic_elimination_identity': True,
            '2adic_eigenfunctional_identity': True}


def exact_domains(rows):
    bits = tuple(map(int, '00001100'))
    original = tuple(map(int, '10001110'))
    initial_digits = edge((F(1, 4), F(1, 2)), (F(1, 2), F(-1)), original, bits)
    domain = restrict((2, 4, 2, None), list(initial_digits.values()))
    p, t = initial_digits['low_core_digit'], initial_digits['f_high']
    assert p == (F(1, 16), F(-2, 16)) and t == (F(5, 8), F(-2, 8))
    assert domain == (2, 16, 2, None)
    hensel, modulus = 0, 1
    q0, q1 = 1, -3
    for n, row in enumerate(rows):
        assert row['repetitions'] == n
        assert affine(row['p']) == p and affine(row['t']) == t
        assert saved_domain(row['domain']) == domain
        assert p[0].denominator == 2**(2*n+4) and p[0].numerator == q0*q0
        assert row['square_root_of_p_numerator'] == q0
        while modulus < 2**(2*n+4):
            candidates = [hensel, hensel+modulus]
            good = [candidate for candidate in candidates
                    if (8*candidate*candidate+29*candidate+38) % (2*modulus) == 0]
            assert len(good) == 1
            hensel, modulus = good[0], 2*modulus
        assert hensel == domain[0] and modulus == domain[1]
        assert domain[3] is None
        if n == len(rows)-1:
            break
        digits = edge(p, t, bits, bits)
        domain = restrict(domain, list(digits.values()))
        assert domain is not None
        p, t = digits['low_core_digit'], digits['f_high']
        q0, q1 = q1, q1-4*q0
    return {'boundary_prefix_edges': 1, 'exact_self_loop_edges': len(rows)-1,
            'saved_domains_checked': len(rows), 'root_exponent_through': 2*(len(rows)-1)+4}


def numerical_controls(rows):
    bases, decisions, histogram = 0, 0, Counter()
    for base in range(2, 4097, 16):
        p, t = F(base-2, 16), F(5*base-2, 8)
        alive, first_failure = True, None
        for n, row in enumerate(rows):
            dom = row['domain']
            predicted = base >= dom['minimum_base'] and base % dom['modulus'] == dom['residue']
            assert alive == predicted
            decisions += 1
            if n == len(rows)-1:
                break
            if alive:
                pp = (-3*p-2*t+2*base-2)/4
                tt = (p-2*t+2*base-2)/2
                digits = [p, pp, p+pp, tt, p/2]
                alive = all(d.denominator == 1 and 0 <= d < base for d in digits)
                if not alive:
                    first_failure = n+1
                p, t = pp, tt
        assert first_failure is not None
        histogram[first_failure] += 1
        bases += 1
    return {'bases_checked': bases, 'maximum_base': 4096, 'repetition_cap': len(rows)-1,
            'base_phase_membership_checks': decisions, 'first_failed_repetition_counts': dict(sorted(histogram.items()))}


def main():
    path = 'results/dyadic_hierarchy.json'
    report = json.loads((ROOT/path).read_text())
    for p, digest in report['sources_and_artifacts_sha256'].items():
        assert sha256((ROOT/p).read_bytes()).hexdigest() == digest, p
    rows = report['bounded_controls']['profiles']
    assert len(rows) == 65 and report['bounded_controls']['maximum_repetitions'] == 64
    sources = [path, 'scripts/validate_dyadic_hierarchy.py', 'scripts/validate_base2906_carry_structure.py',
               'docs/dyadic-hierarchy.md']
    result = {'status': 'independent_exact_domain_and_structural_identity_checks_passed',
        'algebra': algebra_controls(report), 'exact_domains': exact_domains(rows),
        'numeric_controls': numerical_controls(rows),
        'sources_and_artifacts_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
        'scope': 'Finite certificate controls support the separately documented all-index hierarchy and graph-closure obstruction. No new global core rejection or density bound is inferred.'}
    (ROOT/'results/dyadic_hierarchy_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'sources_and_artifacts_sha256'}))


if __name__ == '__main__':
    main()
