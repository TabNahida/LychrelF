"""Certify all-index dyadic suffix classification through four carry edges.

Independent carry bits are compressed by an exact affine subset-sum count.
The proof certificate retains every resulting form and every used full orbit.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
import gzip
import json
from math import gcd, isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.dyadic_chain_acceleration import max_loop_repetitions, rational_state
from certify_dyadic_suffix_nondegeneracy import center_numerator, conic_data
from certify_dyadic_short_suffixes import numeric_case

BITS = tuple(product((0, 1), repeat=8))
FIRST = tuple(s for s in BITS if s[::2] == (0, 0, 1, 0))
LOOP = tuple(map(int, '00001100'))
MODULI = (8, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
          53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
          113, 127, 131, 137, 139)
ORBIT_CAP = 10000


def compact(value):
    return json.dumps(value, separators=(',', ':'))


def variables(length, parity):
    out = [[(0, j)] for j in (1, 3, 5, 7)]
    out += [[(i, j)] for i in range(1, length-1) for j in range(8)]
    terminal = ((0, 1), (2, 3), (4,), (5,), (6,), (7,)) if parity == 'odd' else ((4, 5), (6, 7))
    out += [[(length-1, j) for j in group] for group in terminal]
    return out


def word(length, parity, selected):
    path = [[0]*8 for _ in range(length)]
    path[0][4] = 1
    for index, cells in enumerate(variables(length, parity)):
        if (selected >> index) & 1:
            for i, j in cells:
                path[i][j] = 1
    if parity == 'even':
        path[-1][:4] = [path[-2][j] for j in (1, 0, 3, 2)]
    return tuple(map(tuple, path))


def compressed_forms(length, parity):
    base = center_numerator(word(length, parity, 0), parity)
    increments = []
    for i in range(len(variables(length, parity))):
        value = center_numerator(word(length, parity, 1 << i), parity)
        assert value[:2] == base[:2]
        increments.append((value[2]-base[2], value[3]-base[3]))
    counts, sizes = {base[2:]: 1}, []
    for u, v in increments:
        following = counts.copy()
        for (d, e), count in counts.items():
            key = (d+u, e+v)
            following[key] = following.get(key, 0)+count
        counts = following
        sizes.append(len(counts))
    assert sum(counts.values()) == 1 << len(increments)
    ordered = [[d, e, count] for (d, e), count in sorted(counts.items())]
    digest = sha256((compact(ordered)+'\n').encode()).hexdigest()
    return {'length': length, 'parity': parity, 'free_bit_groups': variables(length, parity),
            'baseline_form': list(base), 'offset_increments': increments,
            'prefix_distinct_form_counts': sizes, 'distinct_forms': len(counts),
            'word_parity_cases': sum(counts.values()), 'ordered_forms_sha256': digest}, ordered


def canonical_pairs(form, maximum_index):
    a, c, d, e = form
    p, q, r, s, scale = 1, -2, 5, -2, 1
    out = []
    for _ in range(maximum_index+1):
        out.append([a*p+2*c*r+16*d*scale, a*q+2*c*s+16*e*scale])
        p, q, r, s, scale = (-3*p-4*r+32*scale, -3*q-4*s-32*scale,
                            p-4*r+32*scale, q-4*s-32*scale, 4*scale)
    return out


def normalized(form):
    pairs = canonical_pairs(form, 2)
    common = gcd(*(value for pair in pairs for value in pair))
    assert common % 2 and common % 3
    pairs = [[value//common for value in pair] for pair in pairs]
    raw = conic_data(form)['raw_conic_coefficients']
    coefficients = [raw[i]*(common**2 if i < 3 else common if i < 5 else 1) for i in range(6)]
    content = gcd(*coefficients)
    coefficients = [value//content for value in coefficients]
    z = abs(coefficients[-1])
    assert z
    while z % 2 == 0:
        z //= 2
    return pairs, common, z


def norm_polynomial(form):
    a, c, d, e = form
    h, j, k = 4*a*a+2*a*c+4*c*c, 15*d+2*a+8*c, 15*e-2*a-8*c
    return 8*j*j-8*h, 16*j*k-29*h, 8*k*k-38*h


def norm_bound(form):
    a, b, c = norm_polynomial(form)
    if a <= 0:
        return None
    discriminant = b*b-4*a*c
    boundary = max(2, -b//(2*a)+1, (-b+isqrt(max(0, discriminant)))//(2*a)+1)
    assert a*boundary**2+b*boundary+c > 0 and 2*a*boundary+b > 0
    return boundary-1


@lru_cache(None)
def divisors(z):
    assert z > 0 and z % 2
    return tuple(sorted({s*t for k in range(1, isqrt(z)+1) if z % k == 0
                         for t in (k, z//k) for s in (-1, 1)}))


@lru_cache(None)
def full_orbit(initial, modulus):
    start = state = tuple(x % modulus for x in initial)
    states = []
    for _ in range(ORBIT_CAP):
        states.append(list(state))
        a, b, c = state
        state = b, c, (64*a+12*b-3*c) % modulus
        if state == start:
            assert len(states) == len(set(map(tuple, states)))
            return {'modulus': modulus, 'states': states, 'closing_state': list(start)}
    raise RuntimeError('full modular orbit exceeds the declared cap')


@lru_cache(None)
def anchors(initial):
    values = {i: F(x) for i, x in enumerate(initial)}
    for i in range(3, 9):
        values[i] = -3*values[i-1]+12*values[i-2]+64*values[i-3]
    for i in range(-1, -6, -1):
        values[i] = (values[i+3]+3*values[i+2]-12*values[i+1])/64
    result = {}
    for i, value in values.items():
        if i+2 not in values or any(values[i+j].denominator != 1 for j in range(3)):
            continue
        derivative = 21*values[i]+4*values[i+1]-values[i+2]
        assert derivative.denominator == 1 and derivative % 3
        if value.denominator == 1:
            assert int(value) not in result
            result[int(value)] = i
    return result


def candidate(form, n, bound=None):
    c, d = canonical_pairs(form, n)[n]
    if d % c:
        return None
    base = -d//c
    if base < 2 or (bound is not None and base > bound):
        return None
    maximum = max_loop_repetitions(base)
    return [n, base] if maximum is not None and n <= maximum else None


def legal_edges(p, t, old, base, first):
    cl, cr, dl, dr, el, er, hl, hr = old
    for new in FIRST if first else BITS:
        a, b, c, d, e, f, g, h = new
        sy = p-hl+base*g
        high = sy+h-base*hr
        if not 0 <= high < base:
            continue
        low4 = sy-2*(2*high+cl+b+dl-base*(a+cr+c)+t)-el-f+base*(e+er)
        if low4 % 4:
            continue
        low = low4//4
        if not 0 <= low < base:
            continue
        zl, zr = low+high+cl-base*a, low+high+b-base*cr
        fl, fr = zl+zr+dl-base*c, zl+zr+d-base*dr
        yl, yr = fl+t+el-base*e, fl+t+f-base*er
        if not all(0 <= v < base for v in (zl, zr, fl, fr, yl, yr)):
            continue
        even = (new[:2] == old[1::-1] and new[2:4] == old[3:1:-1]
                and new[4] == new[5] and new[6] == new[7] and low == high)
        yield (low, fr, new), even


def numeric_frontier(length, n, base):
    p, t = rational_state(base, n)
    assert p.denominator == t.denominator == 1
    frontier = {(int(p), int(t), LOOP): ()}
    layers, accepted = [], []
    for depth in range(1, length+1):
        following, edges = {}, 0
        for (p, t, old), path in sorted(frontier.items()):
            for state, even in legal_edges(p, t, old, base, depth == 1):
                edges += 1
                new_path = path+(''.join(map(str, state[2])),)
                following.setdefault(state, new_path)
                if depth != length:
                    continue
                low, tnew, bits = state
                middle = 2*tnew+bits[4]-base*bits[5]
                odd = (bits[0] == bits[1] and bits[2] == bits[3] and 0 <= middle < base
                       and 2*middle+bits[6]-base*bits[7] == low)
                for parity, ok in (('odd', odd), ('even', even)):
                    if ok:
                        case = {'suffix': list(new_path), 'parity': parity}
                        check = numeric_case(n, base, case)
                        assert check['accepted']
                        accepted.append({'length': length, 'n': n, 'base': base, **case, **check})
        records = [[p, t, list(bits)] for p, t, bits in sorted(following)]
        layers.append({'depth': depth, 'states': len(following), 'edges': edges,
                       'frontier_sha256': sha256((compact(records)+'\n').encode()).hexdigest()})
        frontier = following
    return {'length': length, 'n': n, 'base': base, 'layers': layers, 'accepted': accepted}


def main():
    batches, orbit_catalogue, orbit_ids, numeric_pairs, candidates = [], [], {}, set(), []
    for length in (3, 4):
        for parity in ('odd', 'even'):
            meta, forms = compressed_forms(length, parity)
            a, c = meta['baseline_form'][:2]
            bounded, conic = [], []
            for d, e, count in forms:
                form = (a, c, d, e)
                maximum = norm_bound(form)
                if maximum is not None:
                    bounded.append([d, e, count, maximum])
                    continue
                pairs, common, z = normalized(form)
                initial = tuple(pair[0] for pair in pairs)
                remaining, used = list(divisors(z)), []
                for modulus in MODULI:
                    orbit = full_orbit(initial, modulus)
                    residues = {state[0] for state in orbit['states']}
                    following = [v for v in remaining if v % modulus in residues]
                    if len(following) != len(remaining):
                        key = (modulus, tuple(orbit['states'][0]))
                        if key not in orbit_ids:
                            orbit_ids[key] = len(orbit_catalogue)
                            orbit_catalogue.append(orbit)
                        used.append(orbit_ids[key])
                    remaining = following
                    if not remaining:
                        break
                anchored = anchors(initial)
                assert all(value in anchored for value in remaining), (form, remaining)
                hits = [[value, anchored[value]] for value in remaining]
                conic.append([d, e, count, common, z, used, hits])
                for _, n in hits:
                    if n >= 0 and (pair := candidate(form, n)) is not None:
                        numeric_pairs.add((length, *pair))
                        candidates.append([length, parity, d, e, count, *pair])
            bound = max(row[3] for row in bounded)
            base_limits = [[b, max_loop_repetitions(b)] for b in range(2, bound+1, 16)]
            max_n = max(n for _, n in base_limits)
            for d, e, count, maximum in bounded:
                form = (a, c, d, e)
                for n in range(max_n+1):
                    if (pair := candidate(form, n, maximum)) is not None:
                        numeric_pairs.add((length, *pair))
                        candidates.append([length, parity, d, e, count, *pair])
            batches.append({**meta, 'norm_bound_rows': bounded, 'conic_rows': conic,
                            'maximum_norm_base': bound, 'norm_base_chain_limits': base_limits,
                            'maximum_norm_hierarchy_index': max_n})
            print(compact({'length': length, 'parity': parity, 'forms': len(forms),
                           'norm': len(bounded), 'conic': len(conic), 'numeric_pairs_so_far': len(numeric_pairs)}), flush=True)
    numeric = [numeric_frontier(*row) for row in sorted(numeric_pairs)]
    accepted = [a for row in numeric for a in row['accepted']]
    assert [(a['length'], a['n'], a['base'], a['parity']) for a in accepted] == [
        (4, 0, 2, 'even'), (4, 1, 2, 'odd')]
    five = numeric_case(0, 27026, {'suffix': ['01001001', '11010010', '10110001', '00110111', '00111111'], 'parity': 'odd'})
    assert five['accepted']
    sources = [
        'docs/dyadic-four-suffixes.md', 'scripts/certify_dyadic_four_suffixes.py',
        'tests/test_dyadic_four_suffixes.py',
        'scripts/certify_dyadic_suffix_nondegeneracy.py', 'scripts/certify_dyadic_short_suffixes.py',
        'scripts/probe_dyadic_exits.py', 'scripts/probe_core_carry_pumping.py',
        'scripts/parametric_core_bases.py', 'lychrelf/dyadic_chain_acceleration.py',
        'results/dyadic_short_suffixes.json', 'results/dyadic_short_suffixes_validation.json',
        'results/dyadic_suffix_nondegeneracy.json', 'results/dyadic_suffix_nondegeneracy_validation.json',
        'results/dyadic_exits.json', 'results/dyadic_chain_acceleration_validation.json',
    ]
    report = {
        'status': 'all_index_four_edge_suffix_classification_certified',
        'scope': 'All integer bases and all legal hierarchy indices, for suffixes of length at most four after the fixed boundary and early loop prefix. Only four binary fixed-width cores accept in total. No ordinary Lychrel seed is inferred from a fixed-width core.',
        'new_suffix_lengths': [3, 4], 'hierarchy_index_cutoff': None, 'base_cutoff': None,
        'norm_row_order': ['d', 'e', 'word_count', 'maximum_base'],
        'conic_row_order': ['d', 'e', 'word_count', 'canonical_pair_common_factor', 'primitive_odd_constant', 'excluding_orbit_ids', 'target_anchor_pairs'],
        'candidate_row_order': ['length', 'parity', 'd', 'e', 'word_count', 'n', 'base'],
        'batches': batches, 'complete_modular_orbits': orbit_catalogue,
        'numeric_candidate_forms': sorted(candidates), 'numeric_frontiers': numeric, 'new_accepted': accepted,
        'sharp_nonbinary_suffix_lower_bound': {'minimum_edges': 5, 'achieving_n': 0, 'achieving_base': 27026, 'witness': five},
        'budgets': {'maximum_suffix_edges': 4, 'all_carry_words_enumerated_individually': False,
                    'modular_orbit_cap': ORBIT_CAP, 'attempted_moduli': list(MODULI),
                    'integer_anchor_range': [-5, 6], 'no_incomplete_orbit_used': True},
        'sources_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
    }
    output = ROOT/'results/dyadic_four_suffixes.json.gz'
    output.write_bytes(gzip.compress((compact(report)+'\n').encode(), mtime=0))
    print(compact({'status': report['status'], 'word_parity_cases': sum(b['word_parity_cases'] for b in batches),
                   'distinct_forms': sum(b['distinct_forms'] for b in batches),
                   'orbits': len(orbit_catalogue), 'orbit_states': sum(len(o['states']) for o in orbit_catalogue),
                   'candidate_forms': len(candidates), 'numeric_frontiers': len(numeric),
                   'new_accepted': len(accepted), 'compressed_bytes': output.stat().st_size}))


if __name__ == '__main__':
    main()
