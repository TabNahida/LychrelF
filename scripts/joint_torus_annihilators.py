"""Certify uniform joint-prime obstructions and offset lines 13 through 16."""

from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKPOINT = 'results/resolution_checkpoint_verification.json'
CHECKPOINT_SHA = 'a4c3fbd3b4ea9b0b521c777ee9eeafef507928d35541f44f866bc3ea7464a2ec'
REC = [-11, -36, -2816, -65536]
FACTORS = {
    ('terminal', 13): {5: 2, 315540937: 1, 9595255099: 1},
    ('terminal', 14): {5: 1, 13: 1, 131: 1, 98429: 1, 1353455767949: 1},
    ('terminal', 15): {5: 1, 11: 1, 73: 1, 541: 1, 13512539: 1, 579336827: 1},
    ('terminal', 16): {5: 1, 157: 1, 19801: 1, 32938729: 1, 531696251: 1},
    ('early', 13): {5: 1, 37691: 1, 97879: 1, 6749136113911: 1},
    ('early', 14): {5: 1, 13: 1, 5662637: 1, 25438889027225711: 1},
    ('early', 15): {5: 1, 11: 1, 119173: 1, 837531649: 1, 25481701409: 1},
    ('early', 16): {5: 1, 47: 1, 4001: 1, 2189491: 1, 1079344395173203: 1}}
PRIME_DATA = {
    1193: ({2: 3, 149: 1}, 3),
    1237: ({2: 2, 3: 1, 103: 1}, 2),
    1289: ({2: 3, 7: 1, 23: 1}, 6),
    1483: ({2: 1, 3: 1, 13: 1, 19: 1}, 2),
    1583: ({2: 1, 7: 1, 113: 1}, 5),
    1787: ({2: 1, 19: 1, 47: 1}, 2),
    2003: ({2: 1, 7: 1, 11: 1, 13: 1}, 5),
    2237: ({2: 2, 13: 1, 43: 1}, 2),
    3769: ({2: 3, 3: 1, 157: 1}, 7),
    4001: ({2: 5, 5: 3}, 3),
    5081: ({2: 3, 5: 1, 127: 1}, 3),
    7573: ({2: 2, 3: 1, 631: 1}, 2),
    8999: ({2: 1, 11: 1, 409: 1}, 7),
    9931: ({2: 1, 3: 1, 5: 1, 331: 1}, 10),
    16319: ({2: 1, 41: 1, 199: 1}, 7),
    19801: ({2: 3, 3: 2, 5: 2, 11: 1}, 13),
    27791: ({2: 1, 5: 1, 7: 1, 397: 1}, 7),
    29201: ({2: 4, 5: 2, 73: 1}, 3),
    37691: ({2: 1, 5: 1, 3769: 1}, 6),
    45439: ({2: 1, 3: 1, 7573: 1}, 3),
    66809: ({2: 3, 7: 1, 1193: 1}, 6),
    97879: ({2: 1, 3: 1, 11: 1, 1483: 1}, 6),
    98429: ({2: 2, 11: 1, 2237: 1}, 2),
    105253: ({2: 2, 3: 1, 7: 2, 179: 1}, 6),
    119173: ({2: 2, 3: 1, 9931: 1}, 2),
    130553: ({2: 3, 16319: 1}, 3),
    177929: ({2: 3, 23: 1, 967: 1}, 3),
    519713: ({2: 5, 109: 1, 149: 1}, 3),
    801709: ({2: 2, 3: 1, 66809: 1}, 2),
    1696417: ({2: 5, 3: 1, 41: 1, 431: 1}, 11),
    2189491: ({2: 1, 3: 1, 5: 1, 59: 1, 1237: 1}, 3),
    5662637: ({2: 2, 7: 2, 167: 1, 173: 1}, 3),
    6421799: ({2: 1, 47: 1, 53: 1, 1289: 1}, 13),
    12843599: ({2: 1, 6421799: 1}, 13),
    13512539: ({2: 1, 13: 1, 519713: 1}, 6),
    25687199: ({2: 1, 12843599: 1}, 13),
    32938729: ({2: 3, 3: 1, 47: 1, 29201: 1}, 11),
    70550393: ({2: 3, 11: 1, 801709: 1}, 3),
    125893231: ({2: 1, 3: 1, 5: 1, 151: 1, 27791: 1}, 6),
    289668413: ({2: 2, 11: 1, 37: 1, 177929: 1}, 2),
    315540937: ({2: 3, 3: 2, 487: 1, 8999: 1}, 5),
    531696251: ({2: 1, 5: 4, 17: 1, 131: 1, 191: 1}, 2),
    579336827: ({2: 1, 289668413: 1}, 2),
    837531649: ({2: 11, 3: 2, 45439: 1}, 7),
    1146205171: ({2: 1, 3: 2, 5: 1, 11: 2, 105253: 1}, 2),
    9595255099: ({2: 1, 3: 1, 11: 1, 13: 1, 31: 1, 71: 1, 5081: 1}, 2),
    25481701409: ({2: 5, 31: 1, 25687199: 1}, 3),
    338363941987: ({2: 1, 3: 2, 7: 1, 1583: 1, 1696417: 1}, 3),
    1353455767949: ({2: 2, 338363941987: 1}, 2),
    6749136113911: ({2: 1, 3: 1, 5: 1, 1787: 1, 125893231: 1}, 3),
    1079344395173203: ({2: 1, 3: 1, 19: 1, 67: 1, 2003: 1, 70550393: 1}, 2),
    25438889027225711: ({2: 1, 5: 1, 17: 1, 130553: 1, 1146205171: 1}, 7)}


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def prime_certificates():
    proven = {n for n in range(2, 1001) if trial_prime(n)}
    records = []
    for n, (factors, witness) in sorted(PRIME_DATA.items()):
        assert all(p in proven and e > 0 for p, e in factors.items())
        assert prod(p**e for p, e in factors.items()) == n-1
        assert pow(witness, n-1, n) == 1
        gcds = [gcd(pow(witness, (n-1)//p, n)-1, n) for p in factors]
        assert gcds == [1]*len(factors)
        records.append({'n': n, 'n_minus_one_factorization': factors,
                        'witness': witness, 'factor_order_gcds': gcds})
        proven.add(n)
    return records, proven


def mul(z, w, modulus=None):
    a, b = z
    c, d = w
    out = (-7*a*c+a*d+b*c, b*d-16*a*c)
    return tuple(x % modulus for x in out) if modulus else out


def power(z, n, modulus=None):
    out = (0, 1)
    while n:
        if n & 1:
            out = mul(out, z, modulus)
        z = mul(z, z, modulus)
        n //= 2
    return out


def norm(z):
    a, b = z
    return 16*a*a-7*a*b+b*b


def euler(a, p):
    return pow(a % p, (p-1)//2, p)


def square_root(a, p):
    """Tonelli-Shanks, used only after exact primality certification."""
    a %= p
    if a == 0:
        return 0
    assert euler(a, p) == 1
    q, s = p-1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while euler(z, p) != p-1:
        z += 1
    c, x, t, m = pow(z, q, p), pow(a, (q+1)//2, p), pow(a, q, p), s
    while t != 1:
        i, tt = 0, t
        while tt != 1:
            tt = tt*tt % p
            i += 1
        assert i < m
        b = pow(c, 2**(m-i-1), p)
        x, t, c, m = x*b % p, t*b*b % p, b*b % p, i
    assert x*x % p == a
    return min(x, p-x)


def form(row, u, v):
    return (row[0]+row[1]*u+row[2]*v)


def product_coefficients(a, b):
    return [a[0]*b[0], a[0]*b[1]+a[1]*b[0], a[0]*b[2]+a[2]*b[0],
            a[1]*b[1], a[1]*b[2]+a[2]*b[1], a[2]*b[2]]


def torus_certificate(p, cforms, eforms):
    assert gcd(p, 2*3*5*11*13*19*53*173*211*2347264) == 1
    generator = (pow(4, -1, p), 0)
    symbol = euler(-15, p)
    symbol = -1 if symbol == p-1 else symbol
    assert symbol in (-1, 1)
    initial = p-symbol
    assert power(generator, initial, p) == (0, 1)
    exponent, chain = initial, []
    for q in range(2, 500):
        if not trial_prime(q):
            continue
        while exponent % q == 0 and power(generator, exponent//q, p) == (0, 1):
            chain.append({'divisor': q, 'before': exponent, 'after': exponent//q})
            exponent //= q
    assert power(generator, exponent, p) == (0, 1)
    radical = square_root(-8151, p)
    roots = sorted({(-54948608+sign*2347264*radical)*pow(221249536, -1, p) % p
                    for sign in (-1, 1)})
    assert len(roots) == 2
    points = []
    for u in roots:
        v = (20224+36167*u)*pow(9169, -1, p) % p
        assert (110624768*u*u+54948608*u+108313205) % p == 0
        assert norm((u, v)) % p == 1
        c0, c1 = [form(row, u, v) % p for row in cforms]
        e0, e1 = [form(row, u, v) % p for row in eforms]
        assert (c0, c1) != (0, 0) and (c0*e1-c1*e0) % p == 0
        a = norm((c0, -c1)) % p
        legendre = euler(a, p)
        ms, aradical = [], None
        if legendre == 1:
            aradical = square_root(a, p)
            for sign in (-1, 1):
                t = sign*pow(aradical, -1, p) % p
                x, y = t*c0 % p, -t*c1 % p
                assert norm((x, y)) % p == 1
                assert (x*c1+y*c0) % p == (x*e1+y*e0) % p == 0
                ms.append({'coordinates': [x, y], 'trace_plus_two_euler': euler(2*y-7*x+2, p),
                           'annihilator_power': list(power((x, y), exponent, p))})
        points.append({'coordinates': [u, v], 'C_row': [c0, c1], 'E_row': [e0, e1],
            'kernel_norm': a, 'kernel_norm_euler': legendre, 'kernel_norm_square_root': aradical,
            'trace_plus_two_euler': euler(2*v-7*u+2, p),
            'annihilator_power': list(power((u, v), exponent, p)), 'm_candidates': ms})
    weak_n = any(r['trace_plus_two_euler'] in (0, 1) for r in points)
    weak_norm = any(r['trace_plus_two_euler'] in (0, 1) and r['m_candidates'] for r in points)
    weak_both = any(r['trace_plus_two_euler'] in (0, 1) and
                    any(m['trace_plus_two_euler'] in (0, 1) for m in r['m_candidates']) for r in points)
    survivors = [[r['coordinates'], m['coordinates']] for r in points for m in r['m_candidates']
                 if r['annihilator_power'] == m['annihilator_power'] == [0, 1]]
    return {'prime': p, 'minus_15_legendre': symbol, 'initial_exponent': initial,
        'annihilator_reduction_chain': chain, 'annihilator': exponent,
        'generator_annihilator_power': list(power(generator, exponent, p)),
        'minus_8151_square_root': radical, 'n_candidates': points,
        'weak_filter_survival': {'n_square': weak_n, 'n_square_and_m_norm': weak_norm,
                                 'both_square': weak_both},
        'annihilator_surviving_pairs': survivors, 'globally_forbidden': not survivors}


def joint_value(forms, n, m):
    a, b = power((1, 0), n)
    x, y = power((1, 0), m)
    z = (4**n, a, b)
    return [sum(z[i]*(x*forms[1][j][i]+y*forms[0][j][i]) for i in range(3)) for j in range(2)]


def targets(factors):
    positive = [1]
    for p, e in factors.items():
        positive = [d*p**i for d in positive for i in range(e+1)]
    return sorted(t for d in positive for t in (d, -d) if t % 8 == 5)


def orbit(initial, modulus):
    state = start = tuple(x % modulus for x in initial)
    seen, states = set(), []
    while state not in seen:
        assert len(states) < 1000000
        seen.add(state)
        states.append(list(state))
        state = (*state[1:], sum(c*x for c, x in zip(REC, state[::-1])) % modulus)
    assert state == start
    return states


def scan(initial, candidates):
    remaining, scanned, excluding = set(candidates), [], []
    for p in range(3, 500):
        if not trial_prime(p):
            continue
        states = orbit(initial, p)
        scanned.append({'modulus': p, 'period': len(states)})
        residues = {s[0] for s in states}
        after = {t for t in remaining if t % p in residues}
        if after != remaining:
            excluding.append({'modulus': p, 'states': states,
                              'eliminated_targets': sorted(remaining-after), 'remaining_targets': sorted(after)})
        remaining = after
        if not remaining:
            break
    return {'scanned_primes_and_periods': scanned, 'excluding_orbits': excluding,
            'remaining_targets': sorted(remaining)}


def valuation(n, p):
    assert n
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    core = json.loads((ROOT/'results/joint_core_offsets.json').read_text())
    prior = json.loads((ROOT/'results/joint_offset_resultants.json').read_text())
    five = json.loads((ROOT/'results/joint_five_adic_centers.json').read_text())
    forms = core['m0_m1_forms']
    cforms, eforms = five['normalized_C_forms'], five['integral_E_forms']
    assert cforms == [row[0] for row in forms]
    assert all(5*eforms[j][i] == forms[j][1][i]-4*cforms[j][i] for i in range(3) for j in range(2))
    det = [a-b for a, b in zip(product_coefficients(cforms[0], eforms[1]),
                               product_coefficients(cforms[1], eforms[0]))]
    assert det == [-23353884672, -37923848192, 9614393344,
                   34359738368, -15032385536, 2147483648]
    assert [x//2**20 for x in det] == [-22272, -36167, 9169, 32768, -14336, 2048]
    assert all(x % 2**20 == 0 for x in det)
    assert 54948608**2-4*110624768*108313205 == -8151*2347264**2
    proofs, proven = prime_certificates()
    primes = sorted({p for factors in FACTORS.values() for p in factors}-{5, 11, 13})
    assert set(primes) <= proven and len(primes) == 25
    certificates = [torus_certificate(p, cforms, eforms) for p in primes]
    forbidden = {r['prime'] for r in certificates if r['globally_forbidden']}
    assert len(forbidden) == 16
    lines = []
    for (direction, h), factors in FACTORS.items():
        row = next(r['V_row_a2_ab_b2'] for r in prior['directions'] if r['direction'] == direction)
        a, b = power((1, 0), h)
        v = row[0]*a*a+row[1]*a*b+row[2]*b*b
        cap = 1+valuation(v, 5) if h % 5 == (3 if direction == 'terminal' else 2) else 1
        bound = 5*abs(v)
        removals = {p: valuation(bound, p) for p in (2, 3)}
        bound //= prod(p**e for p, e in removals.items())
        bound //= 5**max(0, valuation(bound, 5)-cap)
        assert prod(p**e for p, e in factors.items()) == bound and set(factors) <= proven
        reduced = {p: e for p, e in factors.items() if p not in forbidden}
        old_targets, candidates = targets(factors), targets(reduced)
        controls = [joint_value(forms, k, k+h) if direction == 'terminal' else joint_value(forms, k+h, k)
                    for k in range(33)]
        assert all(c % 8 == 5 and d % c for c, d in controls)
        assert all(controls[k][j] == sum(REC[i]*controls[k-i-1][j] for i in range(4))
                   for k in range(4, 33) for j in range(2))
        scan_report = scan([r[0] for r in controls[:4]], candidates)
        assert not scan_report['remaining_targets']
        lines.append({'direction': direction, 'offset': h, 'V': v,
            'V_valuation_at_five': valuation(v, 5), 'five_valuation_cap': cap,
            'removed_two_three_valuations_from_5V': removals,
            'sharp_bound_before_torus': bound, 'sharp_factorization_before_torus': factors,
            'targets_before_torus': old_targets, 'globally_removed_prime_powers': {p: e for p, e in factors.items() if p in forbidden},
            'reduced_bound': prod(p**e for p, e in reduced.items()), 'reduced_factorization': reduced,
            'targets_after_torus': candidates, 'finite_controls_k0_to32': controls,
            'complete_C_only_scan': scan_report, 'all_k_excluded': True})
    weak_counts = {key: sum(not c['weak_filter_survival'][key] for c in certificates)
                   for key in ('n_square', 'n_square_and_m_norm', 'both_square')}
    paths = [CHECKPOINT, 'results/joint_core_offsets.json', 'results/joint_core_insertions.json',
             'results/joint_offset_resultants.json', 'results/joint_offset_resultants_validation.json',
             'results/joint_offset_arithmetic.json', 'results/joint_offset_arithmetic_validation.json',
             'results/joint_five_adic_centers.json', 'results/joint_five_adic_centers_validation.json',
             'scripts/joint_torus_annihilators.py', 'docs/joint-torus-annihilators.md']
    report = {'status': 'uniform_joint_torus_prime_obstructions_and_eight_complete_offset_exclusions',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'normalized_C_forms': cforms, 'normalized_E_forms': eforms,
        'determinant_coefficients_s2_su_sv_u2_uv_v2': det,
        'determinant_over_2_to20_on_norm_conic': [-20224, -36167, 9169],
        'elimination_quadratic_u2_u_1': [110624768, 54948608, 108313205],
        'quadratic_discriminant': -8151*2347264**2,
        'square_root_of_generator_coordinates': ['1/2', '2'],
        'prime_certificates': proofs, 'uniform_prime_certificates': certificates,
        'globally_forbidden_primes': sorted(forbidden),
        'primes_unresolved_by_annihilator': sorted(set(primes)-forbidden),
        'weak_filter_exclusion_counts': weak_counts, 'eight_offset_exclusions': lines,
        'budgets': {'new_offsets': [13, 14, 15, 16], 'odd_prime_upper_bound_exclusive': 500,
            'orbit_transition_cap': 1000000, 'annihilator_trial_divisor_upper_bound_exclusive': 500,
            'finite_running_index_control_maximum': 32, 'new_integer_rectangle_scan': False,
            'base_1634_trajectory_extended': False, 'exact_group_orders_required': False},
        'all_joint_pairs_classified': False,
        'remaining_region': 'Any additional accepting pair has n,m>=3, abs(n-m)>=17, n=0 or2 mod3, and numeral base=n mod3. These are necessary conditions only.',
        'sources_sha256': {path: digest(path) for path in paths}}
    (ROOT/'results/joint_torus_annihilators.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], 'global_prime_exclusions': len(forbidden),
        'weak_filter_exclusion_counts': weak_counts, 'complete_lines': len(lines),
        'targets_before_torus': sum(len(r['targets_before_torus']) for r in lines),
        'targets_after_torus': sum(len(r['targets_after_torus']) for r in lines),
        'excluding_orbits': sum(len(r['complete_C_only_scan']['excluding_orbits']) for r in lines),
        'excluding_states': sum(len(o['states']) for r in lines for o in r['complete_C_only_scan']['excluding_orbits'])}))


if __name__ == '__main__':
    main()
