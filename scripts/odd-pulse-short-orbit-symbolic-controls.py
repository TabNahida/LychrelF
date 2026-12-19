"""Exact controls for selected limiting branches and odd-root coset packing.

This script does not run finite-base pulse dynamics or an archived test suite.
The unbounded statements are proved in the accompanying English note.
"""

from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import json


ROOT = Path(__file__).resolve().parents[1]
BASELINE = 'results/character_pulse_checkpoint_verification.json'
BASELINE_SHA = '967fba9402a0fd7a2e5f1845a8cd446596677dd1ca221d0acce9765ab70f94a7'
NOTE = 'docs/odd-pulse-short-orbit-symbolic-obstructions.md'
SCRIPT = 'scripts/odd-pulse-short-orbit-symbolic-controls.py'
OUTPUT = 'results/odd-pulse-short-orbit-symbolic-controls.json'
LEGAL = (frozenset((1, 3)), frozenset((-1, 1)),
         frozenset((-1, 1)), frozenset((-3, -1)))
INTERVAL = (Fraction(1), Fraction(3, 2))
BRANCHES = {
    'A': {
        'constant': 80,
        'cells': (2, 2, 2, 3, 0, 2, 2),
        'heights': ((-1, 1), (-1,), (1,), (-3,), (3,), (-1, 1), (-1, 1)),
        'expected_ranges': (('81/64', '163/128'), ('93/64', '47/32'),
                            ('17/16', '35/32'), ('29/16', '15/8'),
                            ('1/4', '3/8'), ('5/4', '3/2'), ('1', '3/2')),
    },
    'B': {
        'constant': 64,
        'cells': (2, 3, 0, 3, 0, 2, 2),
        'heights': ((-1, 1), (-3, -1), (1, 3), (-1,), (1, 3), (-1, 1), (-1, 1)),
        'expected_ranges': (('65/64', '131/128'), ('125/64', '63/32'),
                            ('1/16', '3/32'), ('29/16', '15/8'),
                            ('1/4', '3/8'), ('5/4', '3/2'), ('1', '3/2')),
    },
}


def cell(u):
    """Require an interior point of exactly one open half-unit cell."""
    assert 0 < u < 2 and (2*u).denominator != 1
    return int(2*u)


def reference_step(u):
    return 2*(1+int(u))-2*u


def occupancy_step(parity, source_cell, heights, target_cell):
    d = source_cell//2
    coefficient = 1-3*d if parity == 0 else d-1
    return frozenset(2*coefficient+2*beta-height
                     for height in heights for beta in (0, 1)) & LEGAL[target_cell]


def branch_control(name):
    branch = BRANCHES[name]
    a, c = Fraction(1, 64), Fraction(branch['constant'], 64)
    rows = []
    for j, source_cell in enumerate(branch['cells']):
        bounds = tuple(sorted(a*v+c for v in INTERVAL))
        assert bounds == tuple(map(Fraction, branch['expected_ranges'][j]))
        assert Fraction(source_cell, 2) <= bounds[0] < bounds[1] <= Fraction(source_cell+1, 2)
        heights = frozenset(branch['heights'][j])
        assert heights and heights <= LEGAL[source_cell]
        rows.append({'step': j, 'phase_parity': j % 2, 'cell': source_cell,
                     'heights': sorted(heights), 'open_range': list(map(str, bounds)),
                     'affine_slope_in_return_coordinate': str(a),
                     'affine_constant_in_return_coordinate': str(c)})
        if j < 6:
            assert occupancy_step(j % 2, source_cell, heights, branch['cells'][j+1]) == frozenset(branch['heights'][j+1])
            a, c = -2*a, 2*(1+source_cell//2)-2*c
    assert (a, c) == (1, 0)
    assert branch['heights'][0] == branch['heights'][-1]
    attractor = (Fraction(64, 63), Fraction(80, 63))
    image = tuple((v+branch['constant'])/64 for v in attractor)
    assert attractor[0] <= image[0] < image[1] <= attractor[1]
    return {'name': name, 'rows': rows, 'attractor_image': list(map(str, image)),
            'all_open_interval_cells_verified': True}


def periodic_control(word):
    value = 0
    for letter in word:
        value = 64*value+({'A': 5, 'B': 4}[letter])
    denominator = 64**len(word)-1
    start = Fraction(16*value, denominator)
    x = start/4
    assert x.denominator == denominator//gcd(value, denominator)
    u, heights = start, frozenset((-1, 1))
    trajectory = []
    for letter in word:
        branch = BRANCHES[letter]
        for j in range(6):
            assert cell(u) == branch['cells'][j]
            assert heights == frozenset(branch['heights'][j])
            trajectory.append(u)
            target = reference_step(u)
            heights = occupancy_step(j % 2, cell(u), heights, cell(target))
            u = target
        assert cell(u) == 2 and heights == frozenset((-1, 1))
    assert u == start
    assert {cell(v) for v in trajectory} <= {0, 2, 3}
    assert all(2-start != v for v in trajectory)
    # At each return the reference is class D, so the modular limit is u/4.
    assert pow(-2, 6*len(word), x.denominator) == 1
    return {'word': word, 'u_at_return': str(start), 'x_at_return': str(x),
            'reduced_denominator': x.denominator,
            'verified_period_divisor': 6*len(word),
            'antipodal': False}


def antipodal_cycle_control():
    values = [Fraction(v, 13) for v in (8, 10, 6, 14, 24, 4, 18, 16, 20, 12, 2, 22)]
    heights = [frozenset(v) for v in
               ((-1, 1), (-1, 1), (1, 3), (-1,), (-3, -1), (1, 3),
                (-1, 1), (-1, 1), (-3, -1), (1,), (1, 3), (-3, -1))]
    assert len(set(values)) == 12
    rows = []
    for j, u in enumerate(values):
        nxt = (j+1) % 12
        assert reference_step(u) == values[nxt]
        assert values[(j+6) % 12] == 2-u
        assert occupancy_step((j+1) % 2, cell(u), heights[j], cell(values[nxt])) == heights[nxt]
        rows.append({'step': j, 'phase_parity': (j+1) % 2,
                     'u': str(u), 'cell': cell(u), 'heights': sorted(heights[j])})
    assert gcd(13, 15) == 1 and 13 % 16 != 5
    order_values = {str(e): pow(-2, e, 13) for e in (12, 6, 4, 3)}
    assert order_values == {'12': 1, '6': 12, '4': 3, '3': 5}
    subgroup = {pow(4, j, 13) for j in range(6)}
    assert subgroup == {1, 3, 4, 9, 10, 12}
    assert 3*pow(5, -1, 13) % 13 == 11 and 11 not in subgroup
    return {'rows': rows, 'least_reference_period': 12, 'antipodal_offset': 6,
            'denominator_coprime_to_15': True, 'order_certificate_modulo_13': order_values,
            'qualifying_finite_base_example': False,
            'failed_hypotheses_if_N_equals_13': ['N is not 5 modulo 16', '5 belongs to <-2>',
                                               '3/5 does not belong to <4>']}


def packing_control():
    modulus, order_k = 6661, 1110
    # This is one known modulus, not a search over bases or raw pulse tails.
    subgroup = {pow(4, j, modulus) for j in range(order_k)}
    assert len(subgroup) == order_k and pow(4, order_k, modulus) == 1
    ratio = 3*pow(5, -1, modulus) % modulus
    assert modulus-1 in subgroup and ratio in subgroup and gcd(modulus, 15) == 1
    b_max = 3
    rows, positive = [], []
    for b in range(b_max+1):
        a, n = 0, 3**b*5**(b_max-b)
        retained = []
        while 2*n < modulus:
            retained.append(n)
            positive.append(n)
            assert n % modulus == pow(5, b_max, modulus)*pow(4, a, modulus)*pow(ratio, b, modulus) % modulus
            a, n = a+1, 4*n
        rows.append({'b': b, 'positive_integers': retained, 'count': len(retained)})
    assert [row['count'] for row in rows] == [3, 3, 4, 4]
    assert len(positive) == len(set(positive)) == 14
    signed = {(sign*n) % modulus for n in positive for sign in (-1, 1)}
    assert len(signed) == 28
    coset = {pow(5, b_max, modulus)*k % modulus for k in subgroup}
    assert signed <= coset and len(signed) <= order_k
    assert 2*4**2*5**3 < modulus and 2*(2+1)*(3+1) == 24
    r = isqrt(order_k//2)
    assert 2*r*r <= order_k < 2*(r+1)**2
    assert modulus <= 2*20**r

    h = order_k//2
    assert h % 2 == 1 and pow(4, h, modulus) == modulus-1
    j = next(j for j in range(order_k) if 3*pow(4, j, modulus) % modulus == 5)
    assert ((-1)**j*pow(3, h, modulus)-pow(5, h, modulus)) % modulus == 0
    return {'modulus': modulus, 'K_order': order_k, 'weighted_B': b_max,
            'rows': rows, 'weighted_lower_bound_for_P': 28,
            'rectangular_A': 2, 'rectangular_B': 3, 'rectangular_lower_bound_for_P': 24,
            'all_signed_residues_distinct_in_one_coset': True,
            'diagonal_bound_R': r,
            'gcd_relation_control': {'h': h, 'j': j, 'epsilon': 1}}


def main():
    baseline_before = sha256((ROOT/BASELINE).read_bytes()).hexdigest()
    assert baseline_before == BASELINE_SHA
    branches = [branch_control(name) for name in ('A', 'B')]
    assert Fraction(BRANCHES['B']['expected_ranges'][0][1]) < Fraction(BRANCHES['A']['expected_ranges'][0][0])
    # Seven selected words include constant, mixed, and repeated itineraries.
    periodic_words = [periodic_control(word) for word in ('A', 'B', 'AB', 'BA', 'ABA', 'BAB', 'ABAB')]
    cycle = antipodal_cycle_control()
    packing = packing_control()
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    sources = (BASELINE, NOTE, SCRIPT, 'docs/odd-pulse-lifted-memory.md',
               'docs/odd-pulse-root-arithmetic-cocycle.md',
               'docs/odd-pulse-root-window.md', 'docs/odd-pulse-long-orbit-extinction.md')
    report = {
        'status': 'short_orbit_symbolic_and_packing_controls_passed',
        'baseline_sha256': BASELINE_SHA,
        'affine_return_branches': branches,
        'selected_periodic_word_controls': periodic_words,
        'antipodal_cycle': cycle,
        'signed_coset_packing': packing,
        'infinite_branch_language_proved_in_note': True,
        'unbounded_packing_proved_in_note': True,
        'finite_base_raw_path_constructed': False,
        'critical_seed_reachability_proved': False,
        'uniform_extinction_proved_or_disproved': False,
        'ordinary_lychrel_existence_asserted': False,
        'archived_suites_rerun': False,
        'base_scan_performed': False,
        'source_sha256': {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources},
    }
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], 'affine_return_branches_checked': len(branches),
                      'selected_periodic_words_checked': len(periodic_words),
                      'antipodal_cycle_columns_checked': len(cycle['rows']),
                      'signed_residues_checked': packing['weighted_lower_bound_for_P']}))


if __name__ == '__main__':
    main()
