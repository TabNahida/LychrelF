"""All-index arithmetic reductions and three excluded joint-insertion slices."""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import gcd, isqrt, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = 'results/new_core_excursions.json'
CONTROL = 64


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, column)) for column in zip(*b)] for row in a]


def product3(a, b):
    return [a[i]*b[j]+(a[j]*b[i] if i != j else 0)
            for i, j in ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))]


def conic(offset, scale):
    inverse = [[F(-68, 5), F(2, 5)], [F(22, 5), F(17, 5)]]
    forms = [[inverse[0][i], inverse[1][i], -sum(offset[j]*inverse[j][i] for j in (0, 1))]
             for i in (0, 1)]
    coefficients = [4*x+2*y+4*z for x, y, z in
                    zip(product3(forms[0], forms[0]), product3(forms[0], forms[1]),
                        product3(forms[1], forms[1]))]
    coefficients[-1] -= 15*scale**2
    denominator = lcm(*(x.denominator for x in coefficients))
    integers = [int(x*denominator) for x in coefficients]
    divisor = gcd(*integers)
    return [integers[i]//divisor for i in (0, 1, 3, 2, 4, 5)]


def closed_orbit(initial, recurrence, modulus, targets):
    current = start = tuple(x % modulus for x in initial)
    states = []
    for _ in range(10000):
        states.append(list(current))
        following = sum(a*b for a, b in zip(recurrence, reversed(current))) % modulus
        current = current[1:]+(following,)
        if current == start:
            break
    else:
        raise AssertionError('proof orbit cap reached')
    assert len(states) == len(set(map(tuple, states)))
    hits = {str(target): [i for i, state in enumerate(states) if state[0] == target % modulus]
            for target in targets}
    return {'modulus': modulus, 'recurrence_newest_first': recurrence, 'states': states,
            'closing_state': list(current), 'period': len(states), 'target_indices': hits}


def main():
    source = json.loads((ROOT/SOURCE).read_text())
    for name, expected in source['source_sha256'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    seeds = source['two_anchor_reduction']['seed_rectangle_n_0_to_2_m_0_to_1']
    forms = []
    for m in (0, 1):
        pair = []
        for j in (0, 1):
            x0, x1, x2 = [seeds[n][m][j] for n in range(3)]
            s = F(x2+7*x1+16*x0, 60)
            assert s.denominator == 1
            pair.append([int(s), int(x1-4*s), int(x0-s)])
        forms.append(pair)
    c, d = forms[0]
    cn, dn = forms[1]
    wpoly = [x-y for x, y in zip(product3(c, dn), product3(cn, d))]
    qpoly = [x+7*y+16*z for x, y, z in
             zip(product3(cn, cn), product3(c, cn), product3(c, c))]
    reduced = []
    for poly, scale in ((wpoly, 2**20), (qpoly, 2**21)):
        k = poly[-1]
        assert poly[3:5] == [16*k, -7*k]
        assert all(x % scale == 0 for x in (poly[0]+k, poly[1], poly[2]))
        reduced.append([(poly[0]+k)//scale, poly[1]//scale, poly[2]//scale])
    assert reduced == [[-101120, -180835, 45845], [32512, 106985, -27775]]
    wform, qform = reduced
    margins = []
    for constant, x, y in reduced:
        dual = F(4*x*x+28*x*y+64*y*y, 15)
        assert dual.denominator == 1 and constant*constant > dual
        margins.append({'dual_norm': int(dual), 'constant_squared': constant*constant,
                        'positive_margin': int(constant*constant-dual)})
    saved_conic = conic([123648, -1751808], 1048576)
    assert saved_conic == [38, -29, 8, -60199680, 31614720, 30554251264000]
    prime = 3729767
    assert all(prime % d for d in range(2, isqrt(prime)+1))
    assert saved_conic[-1] == 2**16*5**3*prime
    divs = [5**a*prime**b for a in range(3) for b in range(2)]
    m1_targets = sorted(x for d in divs for x in (-d, d) if x % 8 == 5)
    assert m1_targets == [-18648835, 5]
    m1_orbit = closed_orbit([seeds[n][1][0] for n in range(3)], [-3, 12, 64], 19, m1_targets)
    assert m1_orbit['period'] == 9 and not any(m1_orbit['target_indices'].values())
    m2_pairs = [[-7*y-16*x for x, y in zip(row[0], row[1])] for row in seeds]
    m2_conic = conic([-1303808, 3362048], 4194304)
    assert m2_conic == [38, -29, 8, 196588800, -91603200, 268400307404800]
    assert m2_conic[-1] == 2**16*5**2*47*97*35933
    m2_divs = [1]
    for p in (5, 47, 97, 35933):
        assert all(p % d for d in range(2, isqrt(p)+1))
        m2_divs += [p*d for d in m2_divs]
    m2_targets = sorted(x for d in m2_divs for x in (-d, d) if x % 8 == 5)
    assert m2_targets == [-163818547, -1688851, -22795, -235, 5, 485, 35933, 3485501]
    m2_orbits = [closed_orbit([pair[0] for pair in m2_pairs], [-3, 12, 64], p, m2_targets)
                 for p in (17, 19, 23)]
    assert [item['period'] for item in m2_orbits] == [8, 9, 11]
    assert all(any(not item['target_indices'][str(t)] for item in m2_orbits) for t in m2_targets)
    (c, d), (cn, dn) = seeds[2]
    wn2, qn2 = c*dn-cn*d, cn*cn+7*c*cn+16*c*c
    assert wn2 == -2**24*3*5*7**3*211
    assert qn2 == 2**25*3*71899
    nonresidues = []
    for p in (7, 211):
        assert all(p % d for d in range(2, isqrt(p)+1))
        value = qn2 % p
        assert pow(value, (p-1)//2, p) == p-1
        nonresidues.append({'prime': p, 'norm_residue': value,
                            'exponent': (p-1)//2, 'power': p-1})
    n2_orbit = closed_orbit([c, cn], [-7, -16], 17, [5])
    assert n2_orbit['period'] == 8 and not n2_orbit['target_indices']['5']
    controls, s, a, b = [], 1, 0, 1
    for n in range(CONTROL+1):
        vector = [s, a, b]
        pairs = [[sum(x*y for x, y in zip(row, vector)) for row in pair] for pair in forms]
        (c, d), (cn, dn) = pairs
        w = sum(x*y for x, y in zip(wform, vector))
        q = sum(x*y for x, y in zip(qform, vector))
        assert b*b-7*a*b+16*a*a == s*s
        assert w < 0 and q > 0
        assert c*dn-cn*d == 2**20*s*w
        assert cn*cn+7*c*cn+16*c*c == 2**21*s*q
        # The m=1 conic uses n as the variable and E=4**n.
        assert sum(x*y for x, y in zip(saved_conic, (cn*cn, cn*dn, dn*dn, cn*s, dn*s, s*s))) == 0
        assert dn % cn != 0
        c2, d2 = -7*cn-16*c, -7*dn-16*d
        assert sum(x*y for x, y in zip(m2_conic, (c2*c2, c2*d2, d2*d2, c2*s, d2*s, s*s))) == 0
        assert d2 % c2 != 0
        controls.append({'n': n, 'S_a_b': vector, 'm0_m1_pairs': pairs,
                         'm2_pair': [c2, d2], 'normalized_wronskian': w, 'normalized_norm': q})
        s, a, b = 4*s, b-7*a, -16*a
    n2_controls, c, d, cn, dn = [], *seeds[2][0], *seeds[2][1]
    for m in range(CONTROL+1):
        assert d % c != 0 and c % 8 == 5 and c % 3 == 2
        assert c*dn-cn*d == wn2*16**m
        assert cn*cn+7*c*cn+16*c*c == qn2*16**m
        n2_controls.append([c, d])
        c, d, cn, dn = cn, dn, -7*cn-16*c, -7*dn-16*d
    sources = [SOURCE, 'results/new_core_excursions_validation.json', 'docs/new_core_excursions.md',
               'docs/joint-core-insertions.md', 'scripts/joint_core_insertions.py']
    result = {'status': 'three_joint_slices_excluded_for_all_indices_with_uniform_determinant_reduction',
        'seed_rectangle_n0_to2_m0_to1': seeds,
        'general_reduction': {'basis': ['S=4**n', 'a_n', 'b_n'],
            'a_b_initial': [0, 1], 'a_b_transfer': [[-7, 1], [-16, 0]],
            'determinant_identity': 'b_n**2-7*a_n*b_n+16*a_n**2=S**2',
            'm0_m1_coefficient_forms': forms, 'wronskian_quadratic': wpoly, 'norm_quadratic': qpoly,
            'normalized_wronskian_form': wform, 'normalized_norm_form': qform,
            'wronskian_scale': '2**20 * 4**n', 'norm_scale': '2**21 * 4**n',
            'strict_sign_margins': margins, 'all_n_wronskian_strictly_negative': True,
            'all_n_norm_strictly_positive': True,
            'necessary_integer_center_condition': 'C[n,m] divides normalized_wronskian[n]',
            'necessary_prime_divisor_condition': 'For odd p dividing C[n,m], 2*normalized_norm[n] is a square or zero modulo p.'},
        'm_equals_one': {'initial_pairs': [seeds[n][1] for n in range(3)],
            'recurrence': [-3, 12, 64], 'center_denominator': '1048576 * 4**n',
            'suffix_functional_p_t_b_one': ['-81343/65536', '-39589/32768', '30401/32768', '-81281/32768'],
            'conic': saved_conic, 'constant_factorization': {'2': 16, '5': 3, str(prime): 1},
            'maximum_five_adic_valuation_of_C_for_integer_center': 2,
            'necessary_targets': m1_targets, 'closed_excluding_orbit': m1_orbit,
            'all_nonnegative_n_excluded': True},
        'm_equals_two': {'initial_pairs': m2_pairs, 'recurrence': [-3, 12, 64],
            'center_denominator': '4194304 * 4**n',
            'suffix_functional_p_t_b_one': ['85673/262144', '239699/131072', '-174295/131072', '238615/131072'],
            'conic': m2_conic, 'constant_factorization': {'2': 16, '5': 2, '47': 1, '97': 1, '35933': 1},
            'maximum_five_adic_valuation_of_C_for_integer_center': 1,
            'necessary_targets': m2_targets, 'closed_excluding_orbits': m2_orbits,
            'all_nonnegative_n_excluded': True},
        'n_equals_two': {'initial_pairs': seeds[2], 'recurrence': [-7, -16],
            'wronskian': wn2, 'norm': qn2, 'norm_nonresidues': nonresidues,
            'C_modulo_3': 2, 'C_modulo_8': 5, 'necessary_targets': [5],
            'closed_excluding_orbit': n2_orbit, 'all_nonnegative_m_excluded': True},
        'bounded_controls': {'maximum_index': CONTROL, 'general_n_and_fixed_m_controls': controls,
                             'n2_pairs_through_m64': n2_controls},
        'budgets': {'determinant_reconnaissance_n_range': [0, 8],
            'modular_discovery_primes': [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
                                        53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
            'discovery_transition_cap_n2_per_modulus': 100000,
            'discovery_transition_cap_m1_per_modulus': 10000,
            'discovery_transition_cap_m2_per_modulus': 10000,
            'saved_proof_orbit_lengths': [9, 8, 8, 9, 11], 'larger_joint_grid_run': False},
        'remaining_region': 'Any new accepting pair must have n>=3, m>=3, n=0 or2 mod3, with b=n mod3; these are only necessary conditions.',
        'all_joint_pairs_classified': False,
        'sources_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources}}
    (ROOT/'results/joint_core_insertions.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'all_index_excluded_slices': ['m=1', 'm=2', 'n=2'],
                      'saved_orbit_states': 45, 'remaining_region': result['remaining_region']}))


if __name__ == '__main__':
    main()
