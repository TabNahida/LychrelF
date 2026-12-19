"""Independent carry-column, polynomial, divisor, and closed-orbit validation."""

from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INPUT = 'results/joint_core_insertions.json'


def add(*rows):
    return tuple(sum(x) for x in zip(*rows))


def scale(k, row):
    return tuple(k*x for x in row)


def columns(p, t, old, new):
    cl, cr, dl, dr, el, er, hl, hr = old
    cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
    base, one = (F(0), F(0), F(1), F(0)), (F(0), F(0), F(0), F(1))
    sy = add(p, scale(hnl, base), scale(-hl, one))
    high = add(sy, scale(-hr, base), scale(hnr, one))
    low = scale(F(1, 4), add(sy, scale(-4, high), scale(-2, t),
        scale(2*(cnl+cr+dnl)+enl+er, base), scale(-2*(cl+cnr+dl)-el-enr, one)))
    zl = add(low, high, scale(cl, one), scale(-cnl, base))
    zr = add(low, high, scale(cnr, one), scale(-cr, base))
    fl = add(zl, zr, scale(dl, one), scale(-dnl, base))
    fr = add(zl, zr, scale(dnr, one), scale(-dr, base))
    yl = add(fl, t, scale(el, one), scale(-enl, base))
    yr = add(fl, t, scale(enr, one), scale(-er, base))
    assert add(yl, yr, scale(hl, one), scale(-hnl, base)) == p
    assert add(yl, yr, scale(hnr, one), scale(-hr, base)) == high
    return low, fr, high


def mm(a, b):
    return [[sum(a[i][k]*b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def transpose(a):
    return list(map(list, zip(*a)))


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mpow(a, n):
    out = eye(len(a))
    while n:
        if n & 1:
            out = mm(out, a)
        a = mm(a, a)
        n //= 2
    return out


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p)+1))


def val(x, p):
    assert x
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def quadratic(terms):
    coefficients = defaultdict(F)
    for weight, a, b in terms:
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                coefficients[tuple(sorted((i, j)))] += weight*x*y
    return [coefficients[key] for key in ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))]


def orbit(group, initial, saved):
    size, mod, rec = len(initial), saved['modulus'], group['recurrence']
    states = saved['states']
    assert states[0] == [x % mod for x in initial]
    assert len(states) == len(set(map(tuple, states))) == saved['period']
    assert saved['closing_state'] == states[0]
    assert saved['recurrence_newest_first'] == rec
    for before, after in zip(states, states[1:]+states[:1]):
        following = sum(rec[i]*before[-1-i] for i in range(size)) % mod
        assert after == before[1:]+[following]
    for target, hits in saved['target_indices'].items():
        assert hits == [i for i, state in enumerate(states) if state[0] == int(target) % mod]


def fixed_m(group, count, backbone):
    assert group['recurrence'] == [-3, 12, 64]
    path = [tuple(row['carries']) for row in backbone['symbolic_state_path']]
    p, t = (F(1), F(0), F(0), F(0)), (F(0), F(1), F(0), F(0))
    old = path[1]
    for new in path[2:8]+[path[7]]*count+[path[8]]:
        p, t, high = columns(p, t, old, new)
        old = new
    ell = add(p, scale(-1, high))
    assert list(map(str, ell)) == group['suffix_functional_p_t_b_one']
    fixed = [[F(2, 15), F(-2, 15)], [F(8, 15), F(-8, 15)]]
    freep, freet = (F(1), F(0), F(0), F(0)), (F(0), F(1), F(0), F(0))
    ap, at, _ = columns(freep, freet, path[1], path[1])
    linear_map = [list(ap[:2]), list(at[:2])]
    assert linear_map == [[F(-3, 4), F(-1, 2)], [F(1, 2), F(-1)]]
    norm_matrix = [[4, -1], [-1, 4]]
    assert mm(transpose(linear_map), mm(norm_matrix, linear_map)) == norm_matrix
    fixed_vectors = [(F(0), F(0), *row) for row in fixed]
    assert columns(*fixed_vectors, path[1], path[1])[:2] == tuple(fixed_vectors)
    raw = backbone['symbolic_state_path'][1]
    center = [[F(raw[field][j], raw[field][2])-fixed[i][j] for j in (0, 1)]
              for i, field in enumerate(('low_digit', 'high_image_digit'))]
    (a, b), (c, d) = center
    determinant = a*d-b*c
    inv = [[d/determinant, -b/determinant], [-c/determinant, a/determinant]]
    assert inv == [[F(-68, 5), F(2, 5)], [F(22, 5), F(17, 5)]]
    qinv = [[F(4, 15), F(1, 15)], [F(1, 15), F(4, 15)]]
    norm = mm(mm([list(ell[:2])], qinv), [[x] for x in ell[:2]])[0][0]
    assert norm == 1
    offset = [sum(ell[k]*fixed[k][j] for k in (0, 1))+ell[2+j] for j in (0, 1)]
    factor = 262144*4**count
    forms = [[inv[0][i], inv[1][i], -factor*sum(offset[j]*inv[j][i] for j in (0, 1))]
             for i in (0, 1)]
    poly = quadratic([(4, forms[0], forms[0]), (2, forms[0], forms[1]), (4, forms[1], forms[1])])
    poly[-1] -= 15*factor*factor
    den = lcm(*(x.denominator for x in poly))
    ints = [int(x*den) for x in poly]
    divisor = gcd(*ints)
    # Reorder C^2,CD,CE,D^2,DE,E^2 into the documented conic order.
    got = [ints[i]//divisor for i in (0, 1, 3, 2, 4, 5)]
    assert got == group['conic']
    initial = []
    pp = (F(0), F(0), F(raw['low_digit'][0], raw['low_digit'][2]), F(raw['low_digit'][1], raw['low_digit'][2]))
    tt = (F(0), F(0), F(raw['high_image_digit'][0], raw['high_image_digit'][2]), F(raw['high_image_digit'][1], raw['high_image_digit'][2]))
    for n in range(3):
        residual = add(scale(ell[0], pp), scale(ell[1], tt), (0, 0, ell[2], ell[3]))
        pair = [x*factor*4**n for x in residual[2:]]
        assert all(x.denominator == 1 for x in pair)
        initial.append(list(map(int, pair)))
        pp, tt, _ = columns(pp, tt, path[1], path[1])
    assert initial == group['initial_pairs']
    constant, factors = group['conic'][-1], group['constant_factorization']
    reconstructed = 1
    for rawp, exponent in factors.items():
        p = int(rawp)
        assert prime(p)
        reconstructed *= p**exponent
    assert reconstructed == constant
    bound = group['maximum_five_adic_valuation_of_C_for_integer_center']
    vconstant = val(constant, 5)
    vmixed = min(val(x, 5) for x in group['conic'][3:5])
    assert min(2*(bound+1), vmixed+bound+1) > vconstant
    assert val(constant, 5) == bound+1
    divisors = [1]
    for rawp, exponent in factors.items():
        p = int(rawp)
        if p == 2:
            continue
        if p == 5:
            exponent = bound
        divisors = [d*p**e for d in divisors for e in range(exponent+1)]
    targets = sorted(x for d in divisors for x in (-d, d) if x % 8 == 5)
    assert targets == group['necessary_targets']
    orbits = group.get('closed_excluding_orbits', [group.get('closed_excluding_orbit')])
    for saved in orbits:
        orbit(group, [pair[0] for pair in initial], saved)
    assert all(any(not saved['target_indices'][str(target)] for saved in orbits) for target in targets)
    return len(orbits), sum(saved['period'] for saved in orbits)


def main():
    data = json.loads((ROOT/INPUT).read_text())
    for name, expected in data['sources_sha256'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    source = json.loads((ROOT/'results/new_core_excursions.json').read_text())
    seeds = source['two_anchor_reduction']['seed_rectangle_n_0_to_2_m_0_to_1']
    assert seeds == data['seed_rectangle_n0_to2_m0_to1']
    assert all(pair[0] % 8 == 5 for row in seeds for pair in row)
    assert sum((-3, 12, 64)) % 8 == sum((-7, -16)) % 8 == 1
    g = data['general_reduction']
    basis = [[4, 0, 0], [0, -7, 1], [0, -16, 0]]
    powers = [mpow(basis, n) for n in range(4)]
    assert all(powers[3][i][j]+3*powers[2][i][j]-12*powers[1][i][j]-64*powers[0][i][j] == 0
               for i in range(3) for j in range(3))
    form = [[F(16), F(-7, 2)], [F(-7, 2), F(1)]]
    ab = [[-7, 1], [-16, 0]]
    assert mm(transpose(ab), mm(form, ab)) == [[16*x for x in row] for row in form]
    inverse = [[F(4, 15), F(14, 15)], [F(14, 15), F(64, 15)]]
    assert mm(form, inverse) == eye(2)
    linear = g['m0_m1_coefficient_forms']
    for n in range(3):
        vector = [x[0] for x in mm(powers[n], [[1], [0], [1]])]
        assert [[sum(a*b for a, b in zip(row, vector)) for row in pair] for pair in linear] == seeds[n]
    c, d = linear[0]
    cn, dn = linear[1]
    wpoly = quadratic([(1, c, dn), (-1, cn, d)])
    qpoly = quadratic([(1, cn, cn), (7, c, cn), (16, c, c)])
    assert wpoly == g['wronskian_quadratic'] and qpoly == g['norm_quadratic']
    for i, (poly, factor, key) in enumerate(((wpoly, 2**20, 'normalized_wronskian_form'),
                                           (qpoly, 2**21, 'normalized_norm_form'))):
        assert poly[3] == 16*poly[5] and poly[4] == -7*poly[5]
        reduced = [(poly[0]+poly[5])/factor, poly[1]/factor, poly[2]/factor]
        assert reduced == g[key]
        constant, *row = reduced
        dual = mm(mm([row], inverse), [[x] for x in row])[0][0]
        saved = g['strict_sign_margins'][i]
        assert dual == saved['dual_norm']
        assert constant*constant == saved['constant_squared']
        assert constant*constant-dual == saved['positive_margin'] > 0
        assert (constant < 0) if i == 0 else (constant > 0)
    t = [[0, 1], [-16, -7]]
    terminal_form = [[F(16), F(7, 2)], [F(7, 2), F(1)]]
    assert t[0][0]*t[1][1]-t[0][1]*t[1][0] == 16
    assert mm(transpose(t), mm(terminal_form, t)) == [[16*x for x in row] for row in terminal_form]
    backbone = json.loads((ROOT/'results/terminal_core_layers_width17.json').read_text())['accepting_paths'][268]
    orbit_count, orbit_states = 0, 0
    for key, count in (('m_equals_one', 1), ('m_equals_two', 2)):
        a, b = fixed_m(data[key], count, backbone)
        orbit_count += a
        orbit_states += b
    n2 = data['n_equals_two']
    assert n2['recurrence'] == [-7, -16]
    assert n2['initial_pairs'] == seeds[2]
    (c, d), (cn, dn) = n2['initial_pairs']
    w, q = c*dn-cn*d, cn*cn+7*c*cn+16*c*c
    assert w == n2['wronskian'] == -2**24*3*5*7**3*211
    assert q == n2['norm'] == 2**25*3*71899
    assert c % 3 == cn % 3 == 2 and (-7-16) % 3 == 1
    assert [saved['prime'] for saved in n2['norm_nonresidues']] == [7, 211]
    assert n2['C_modulo_3'] == 2 and n2['C_modulo_8'] == 5
    for saved in n2['norm_nonresidues']:
        p = saved['prime']
        assert prime(p) and saved['norm_residue'] == q % p
        assert saved['exponent'] == (p-1)//2
        assert pow(q, saved['exponent'], p) == saved['power'] == p-1
    assert [x for x in (-5, -1, 1, 5) if x % 8 == 5] == n2['necessary_targets'] == [5]
    orbit(n2, [c, cn], n2['closed_excluding_orbit'])
    assert not n2['closed_excluding_orbit']['target_indices']['5']
    orbit_count += 1
    orbit_states += n2['closed_excluding_orbit']['period']
    controls = data['bounded_controls']
    maximum = controls['maximum_index']
    by_n = [[pair[:] for pair in row] for row in seeds]
    while len(by_n) <= maximum:
        by_n.append([[sum(coef*by_n[-1-i][m][j] for i, coef in enumerate((-3, 12, 64)))
                      for j in (0, 1)] for m in (0, 1)])
    saved_controls = controls['general_n_and_fixed_m_controls']
    assert len(saved_controls) == maximum+1 == 65
    for n, saved in enumerate(saved_controls):
        assert saved['n'] == n and saved['m0_m1_pairs'] == by_n[n]
        vector = [x[0] for x in mm(mpow(basis, n), [[1], [0], [1]])]
        assert vector == saved['S_a_b']
        (c, d), (cn, dn) = by_n[n]
        assert c*dn-cn*d == 2**20*4**n*saved['normalized_wronskian']
        assert cn*cn+7*c*cn+16*c*c == 2**21*4**n*saved['normalized_norm']
        c2, d2 = -7*cn-16*c, -7*dn-16*d
        assert [c2, d2] == saved['m2_pair'] and dn % cn != 0 and d2 % c2 != 0
    pairs = [row[:] for row in seeds[2]]
    while len(pairs) <= maximum:
        pairs.append([-7*pairs[-1][j]-16*pairs[-2][j] for j in (0, 1)])
    assert pairs == controls['n2_pairs_through_m64']
    assert all(d % c for c, d in pairs)
    assert not data['all_joint_pairs_classified']
    sources = [INPUT, 'docs/joint-core-insertions.md', 'scripts/joint_core_insertions_validate.py',
               'results/terminal_core_layers_width17.json']
    result = {'status': 'independent_all_index_joint_slice_and_uniform_reduction_controls_passed',
        'all_index_excluded_slices': ['m=1, all n>=0', 'm=2, all n>=0', 'n=2, all m>=0'],
        'independently_rebuilt_suffixes_and_conics': 2,
        'complete_modular_orbits': orbit_count, 'complete_modular_states': orbit_states,
        'determinant_and_norm_operator_checks': True, 'strict_dual_norm_margins': 2,
        'finite_control_indices_per_slice': maximum+1,
        'all_joint_pairs_classified': False,
        'sources_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
        'scope': 'The proof covers three infinite slices and an all-parameter determinant/norm reduction. The remaining two-dimensional region is not classified.'}
    (ROOT/'results/joint_core_insertions_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'sources_sha256'}))


if __name__ == '__main__':
    main()
