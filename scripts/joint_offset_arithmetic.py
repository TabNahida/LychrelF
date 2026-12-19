"""Certify arithmetic restrictions for every offset and eight further lines."""

from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKPOINT = 'results/frontier_checkpoint_verification.json'
CHECKPOINT_SHA = '9ba53290d8cd0243bb136b26055c046fcad92251ef6ee878e71df782b5f73454'
M = [[-7, 1], [-16, 0]]
U = [[4, 0, 0], [0, -7, 1], [0, -16, 0]]
W = [[0, 1], [-16, -7]]
REC = [-11, -36, -2816, -65536]
V = {'terminal': [430260736, -194976496, 27908023],
     'early': [432918391, -195735826, 27908023]}
FACTORS = {
    ('terminal', 9): {5: 7, 11: 1, 18301737381373: 1},
    ('terminal', 10): {5: 5, 199: 1, 16478603517881: 1},
    ('terminal', 11): {5: 5, 31: 1, 47: 1, 1033: 1, 6907: 1, 5423989: 1},
    ('terminal', 12): {5: 6, 11: 1, 790417: 1, 21942105401: 1},
    ('early', 9): {5: 7, 11: 1, 911: 1, 5381: 1, 30665025071: 1},
    ('early', 10): {5: 5, 113: 1, 936119: 1, 252668090209: 1},
    ('early', 11): {5: 5, 458487448269492360151: 1},
    ('early', 12): {5: 6, 11: 1, 37: 1, 47: 1, 1439: 1, 504787: 1, 112138303: 1}}
PRIME_DATA = {
    1033: ({2: 3, 3: 1, 43: 1}, 5), 1151: ({2: 1, 5: 2, 23: 1}, 17),
    1427: ({2: 1, 23: 1, 31: 1}, 2), 1439: ({2: 1, 719: 1}, 7),
    2393: ({2: 3, 13: 1, 23: 1}, 3), 2591: ({2: 1, 5: 1, 7: 1, 37: 1}, 7),
    3299: ({2: 1, 17: 1, 97: 1}, 2), 3329: ({2: 8, 13: 1}, 3),
    4787: ({2: 1, 2393: 1}, 2), 5381: ({2: 2, 5: 1, 269: 1}, 3),
    6521: ({2: 3, 5: 1, 163: 1}, 6), 6907: ({2: 1, 3: 1, 1151: 1}, 2),
    7541: ({2: 2, 5: 1, 13: 1, 29: 1}, 2), 9619: ({2: 1, 3: 1, 7: 1, 229: 1}, 2),
    84131: ({2: 1, 5: 1, 47: 1, 179: 1}, 2), 171617: ({2: 5, 31: 1, 173: 1}, 3),
    234029: ({2: 2, 41: 1, 1427: 1}, 2), 468059: ({2: 1, 234029: 1}, 2),
    504787: ({2: 1, 3: 1, 84131: 1}, 2), 790417: ({2: 4, 3: 2, 11: 1, 499: 1}, 5),
    936119: ({2: 1, 468059: 1}, 7), 2402639: ({2: 1, 7: 1, 171617: 1}, 7),
    5306369: ({2: 11, 2591: 1}, 3), 5423989: ({2: 2, 3: 1, 47: 1, 59: 1, 163: 1}, 6),
    10167589: ({2: 2, 3: 2, 59: 1, 4787: 1}, 7), 10612739: ({2: 1, 5306369: 1}, 2),
    29771869: ({2: 2, 3: 1, 7: 1, 47: 1, 7541: 1}, 2),
    54855263: ({2: 1, 7: 1, 11: 1, 107: 1, 3329: 1}, 5),
    109710527: ({2: 1, 54855263: 1}, 5), 112138303: ({2: 1, 3: 1, 29: 1, 67: 1, 9619: 1}, 3),
    2631959273: ({2: 3, 31: 1, 10612739: 1}, 3), 21942105401: ({2: 3, 5: 2, 109710527: 1}, 3),
    30665025071: ({2: 1, 5: 1, 103: 1, 29771869: 1}, 7),
    58852155421: ({2: 2, 3: 6, 5: 1, 619: 1, 6521: 1}, 2),
    252668090209: ({2: 5, 3: 1, 2631959273: 1}, 7),
    7263725581601: ({2: 5, 5: 2, 19: 1, 47: 1, 10167589: 1}, 3),
    16478603517881: ({2: 3, 5: 1, 7: 1, 58852155421: 1}, 3),
    18301737381373: ({2: 2, 3: 3, 251: 1, 281: 1, 2402639: 1}, 2),
    458487448269492360151: ({2: 1, 3: 2, 5: 2, 17: 1, 37: 1, 223: 1, 7263725581601: 1}, 15)}


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def mm(a, b, modulus=None):
    out = [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]
    return [[x % modulus for x in row] for row in out] if modulus else out


def power(a, n, modulus=None):
    result = [[int(i == j) for j in range(len(a))] for i in range(len(a))]
    while n:
        if n & 1:
            result = mm(result, a, modulus)
        a = mm(a, a, modulus)
        n //= 2
    return result


def coordinates(h, modulus=None):
    matrix = power(M, h, modulus)
    return matrix[0][1], matrix[1][1]


def value(row, a, b):
    return row[0]*a*a+row[1]*a*b+row[2]*b*b


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def prime_certificates():
    proven = set()
    records = []
    for n, (factors, witness) in sorted(PRIME_DATA.items()):
        assert prod(p**e for p, e in factors.items()) == n-1
        assert all((p in proven or p <= 1000 and prime(p)) and e > 0 for p, e in factors.items())
        assert pow(witness, n-1, n) == 1
        gcds = [gcd(pow(witness, (n-1)//p, n)-1, n) for p in factors]
        assert gcds == [1]*len(factors)
        records.append({'n': n, 'n_minus_one_factorization': factors, 'witness': witness,
                        'factor_order_gcds': gcds})
        proven.add(n)
    return records


def quotient(seeds, exponent):
    modulus, period = 5**exponent, 2*5**exponent
    for matrix in (U, W):
        assert power(matrix, period, modulus) == [[int(i == j) for j in range(len(matrix))] for i in range(len(matrix))]
    rows = [[[x % modulus for x in pair] for pair in row] for row in seeds]
    for n in range(3, period):
        rows.append([[sum(c*rows[n-j-1][m][z] for j, c in enumerate((-3, 12, 64))) % modulus
                      for z in range(2)] for m in range(2)])
    hits, raw = [], bytearray()
    for n, row in enumerate(rows):
        for m in range(2, period):
            row.append([(-7*row[-1][z]-16*row[-2][z]) % modulus for z in range(2)])
        for m, pair in enumerate(row):
            raw.extend(pair)
            if pair == [0, 0]:
                hits.append([n, m])
    assert len(hits) == 20
    n_residue, sum_residue = [(0, 3), (0, 23), (10, 48)][exponent-1]
    assert hits == [[n, m] for n in range(period) for m in range(period)
                    if n % (modulus//5) == n_residue and (n+m) % modulus == sum_residue]
    return {'exponent': exponent, 'modulus': modulus, 'basis_period': period,
            'complete_index_pairs': period**2, 'common_zero_pairs': hits,
            'n_residue_mod_5_to_e_minus1': n_residue, 'n_plus_m_residue_mod_5_to_e': sum_residue,
            'coefficient_table_bytes_sha256': sha256(raw).hexdigest()}


def offset_rows(forms, direction, h):
    if direction == 'early':
        shifted = [mm(pair, power(U, h)) for pair in forms]
    else:
        shift = power(W, h)
        shifted = [[[sum(shift[i][k]*forms[k][j][z] for k in range(2))
                     for z in range(3)] for j in range(2)] for i in range(2)]
    return [[0, shifted[1][j][0], shifted[0][j][0], shifted[1][j][1],
             shifted[1][j][2]+shifted[0][j][1], shifted[0][j][2]] for j in range(2)]


def controls(rows):
    output = []
    for k in range(33):
        a, b = coordinates(k)
        s = 4**k
        vector = [s*s, s*a, s*b, a*a, a*b, b*b]
        output.append([sum(x*y for x, y in zip(row, vector)) for row in rows])
    return output


def orbit(initial, modulus):
    start = tuple(tuple(x % modulus for x in seq) for seq in initial)
    state, visited, states = start, set(), []
    while state not in visited:
        assert len(states) < 1000000
        visited.add(state)
        states.append([list(seq) for seq in state])
        state = tuple((*seq[1:], sum(c*x for c, x in zip(REC, seq[::-1])) % modulus) for seq in state)
    assert state == start
    return states


def targets(factors):
    positive = [1]
    for p, exponent in factors.items():
        positive = [d*p**e for d in positive for e in range(exponent+1)]
    return sorted(x for d in positive for x in (-d, d) if x % 8 == 5)


def scan(initial, candidates):
    remaining, scanned, excluding = set(candidates), [], []
    for p in range(3, 500):
        if not prime(p):
            continue
        states = orbit([initial], p)
        scanned.append({'modulus': p, 'period': len(states)})
        residues = {state[0][0] for state in states}
        after = {candidate for candidate in remaining if candidate % p in residues}
        if after != remaining:
            excluding.append({'modulus': p, 'states': [state[0] for state in states],
                              'eliminated_targets': sorted(remaining-after), 'remaining_targets': sorted(after)})
        remaining = after
        if not remaining:
            break
    return {'scanned_primes_and_periods': scanned, 'excluding_orbits': excluding,
            'remaining_targets': sorted(remaining)}


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    prior = json.loads((ROOT/'results/joint_offset_resultants.json').read_text())
    forms, seeds = prior['m0_m1_forms'], prior['joint_seed_rectangle']
    prime_proofs = prime_certificates()
    quotients = [quotient(seeds, exponent) for exponent in (1, 2, 3)]
    structures = []
    for direction, row in V.items():
        assert row[1]**2-4*row[0]*row[2] == -8151*1108464**2
        assert gcd(*row) == 1
        exceptions = []
        for p in (3, 7, 19, 3299):
            assert prime(p) if p <= 1000 else p in PRIME_DATA
            roots = [t for t in range(p) if value(row, 1, t) % p == 0]
            assert len(roots) == 1 and row[2] % p
            q = (16-7*roots[0]+roots[0]**2) % p
            symbol = pow(q, (p-1)//2, p)
            assert symbol in (0, p-1)
            exceptions.append({'prime': p, 'unique_projective_root_b_over_a': roots[0],
                               'Q_at_root': q, 'Q_euler_value': symbol})
        ramified = []
        for p, period in ((11, 3), (13, 7)):
            cycle = [list(coordinates(h, p)) for h in range(period)]
            assert [h for h, (a, b) in enumerate(cycle) if not a] == [0]
            end = power(M, period, p)
            assert end[0][1] == end[1][0] == 0 and end[0][0] == end[1][1] != 0
            assert row[0] % p and row[1] % p == 0 and row[2] % p == 0 and row[2] % (p*p)
            ramified.append({'prime': p, 'projective_period': period, 'representatives': cycle,
                             'closing_scalar': end[0][0], 'valuation_when_divisible': 1})
        roots, lifts = [2, 3], []
        base = [value(row, *coordinates(h, 5)) % 5 for h in range(5)]
        assert [h for h, v in enumerate(base) if v == 0] == roots
        for exponent in range(1, 9):
            modulus = 5**exponent
            lift_candidates = []
            if exponent > 1:
                lift_candidates = [r+j*(modulus//5) for r in roots for j in range(5)]
                roots = sorted(h for h in lift_candidates if value(row, *coordinates(h, modulus)) % modulus == 0)
                assert len(roots) == 2
            lifts.append({'exponent': exponent, 'modulus': modulus, 'roots': roots[:],
                          'tested_lift_candidates': lift_candidates})
        derivatives = []
        for h in (2, 3):
            a, b = coordinates(h, 5)
            da, db = (b-7*a) % 5, -16*a % 5
            derivative = ((2*row[0]*a+row[1]*b)*da+(row[1]*a+2*row[2]*b)*db) % 5
            assert derivative in (2, 3)
            derivatives.append({'h': h, 'coordinates_mod5': [a, b], 'directional_derivative_mod5': derivative})
        structures.append({'direction': direction, 'V_row': row, 'excluded_prime_certificates': exceptions,
                           'ramified_prime_valuation_certificates': ramified,
                           'V_residues_h0_to4_mod5': base, 'five_adic_directional_derivatives': derivatives,
                           'five_adic_unique_lift_controls': lifts})
    for terminal, early in zip(structures[0]['five_adic_unique_lift_controls'], structures[1]['five_adic_unique_lift_controls']):
        assert sorted(-h % terminal['modulus'] for h in terminal['roots']) == early['roots']

    lines = []
    for direction in V:
        for h in range(9, 13):
            a, b = coordinates(h)
            v = value(V[direction], a, b)
            bound = v*5**(5+2*(h % 5 == 4))
            for p in (2, 3):
                while bound % p == 0:
                    bound //= p
            factors = FACTORS[direction, h]
            assert prod(p**e for p, e in factors.items()) == bound
            assert all(p in PRIME_DATA or p <= 1000 and prime(p) for p in factors)
            old_targets = targets(factors)
            desired5, desired25 = ((3, 3) if direction == 'terminal' else (2, 22))
            cap = 1 if h % 5 != desired5 else 2 if h % 25 != desired25 else None
            assert cap is not None
            reduced = dict(factors)
            reduced[5] = min(cap, reduced[5])
            candidates = targets(reduced)
            rows = offset_rows(forms, direction, h)
            exact = controls(rows)
            assert all(c % 8 == 5 and d % c for c, d in exact)
            initial = [pair[0] for pair in exact[:4]]
            final_scan = scan(initial, candidates)
            assert not final_scan['remaining_targets']
            old_scan = scan(initial, old_targets)
            assert old_scan['remaining_targets'] == ([125] if (direction, h) == ('early', 12) else [])
            lines.append({'direction': direction, 'offset': h, 'V': v, 'original_bound': bound,
                          'original_bound_factorization': factors, 'original_targets': old_targets,
                          'five_valuation_cap': cap, 'refined_bound': prod(p**e for p, e in reduced.items()),
                          'refined_bound_factorization': reduced, 'refined_targets': candidates,
                          'coefficient_rows': rows, 'finite_controls_k0_to32': exact,
                          'original_C_only_scan': old_scan, 'refined_C_only_scan': final_scan,
                          'all_k_excluded': True})
    last = lines[-1]
    backward = {k: [Fraction(x) for x in pair] for k, pair in enumerate(last['finite_controls_k0_to32'][:4])}
    for k in range(-1, -8, -1):
        backward[k] = [(-backward[k+4][z]-11*backward[k+3][z]-36*backward[k+2][z]-2816*backward[k+1][z])/65536
                       for z in range(2)]
        assert all(x.denominator == 1 for x in backward[k])
    assert backward[-7] == [125, 27650]
    paired = orbit([[pair[z] for pair in last['finite_controls_k0_to32'][:4]] for z in range(2)], 125)
    assert len(paired) == 125 and not any(state[0][0] == state[1][0] == 0 for state in paired)
    paths = [CHECKPOINT, 'results/joint_offset_resultants.json', 'results/joint_offset_resultants_validation.json',
             'results/joint_core_offsets.json', 'scripts/joint_offset_arithmetic.py', 'docs/joint-offset-arithmetic.md']
    report = {'status': 'all_offset_prime_and_five_adic_restrictions_with_eight_further_exclusions',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'discriminant': -8151*1108464**2, 'squarefree_field_discriminant': -8151,
        'discriminant_square_multiplier': 1108464, 'coordinate_transfer': M,
        'fifth_coordinate_transfer': power(M, 5), 'M_fifth_as_bI_plus_aM': [1904, 305],
        'prime_certificates': prime_proofs, 'directions': structures,
        'complete_five_adic_joint_quotients': quotients,
        'conditional_C_five_valuation_caps': {'terminal': {'exception_mod5': 3, 'exception_mod25': 3},
                                             'early': {'exception_mod5': 2, 'exception_mod25': 22}},
        'eight_offset_exclusions': lines,
        'negative_index_obstruction': {'direction': 'early', 'offset': 12, 'index': -7,
            'C_D': [125, 27650], 'backward_control_pairs': [{'k': k, 'C_D': list(map(int, backward[k]))} for k in range(-7, 4)],
            'C_only_survivor_for_every_odd_modulus': 125,
            'joint_mod125_orbit': paired, 'joint_mod125_common_zero_count': 0},
        'budgets': {'new_offsets': [9, 10, 11, 12], 'odd_prime_upper_bound_exclusive': 500,
                    'orbit_transition_cap': 1000000, 'joint_quotient_maximum_modulus': 125,
                    'five_adic_lift_control_maximum_exponent': 8, 'finite_running_index_control_maximum': 32,
                    'larger_integer_rectangle_run': False, 'base_1634_trajectory_extended': False},
        'all_joint_pairs_classified': False,
        'remaining_region': 'Any additional accepting pair has n,m>=3, abs(n-m)>=13, n=0 or2 mod3, and numeral base=n mod3. These are necessary conditions only.',
        'sources_sha256': {path: digest(path) for path in paths}}
    (ROOT/'results/joint_offset_arithmetic.json').write_text(json.dumps(report, indent=2)+'\n')
    summary = {'status': report['status'], 'complete_lines': len(lines),
               'original_targets': sum(len(line['original_targets']) for line in lines),
               'refined_targets': sum(len(line['refined_targets']) for line in lines),
               'final_excluding_orbits': sum(len(line['refined_C_only_scan']['excluding_orbits']) for line in lines),
               'final_excluding_states': sum(len(orbit['states']) for line in lines for orbit in line['refined_C_only_scan']['excluding_orbits'])}
    print(json.dumps(summary))


if __name__ == '__main__':
    main()
