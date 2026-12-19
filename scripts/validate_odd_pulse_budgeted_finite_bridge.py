"""Verify the general balanced memory budget and nine complete raw tails.

Direct Boolean inversion is compared on every source/output pair with
the frozen sum-and-difference solver. No broad scan or old suite is run.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_pulse_root_window import decode_reference
from scripts.validate_odd_single_critical_depth import integer_columns
from scripts.validate_odd_pulse_tail_range_controls import classify_root
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/balanced_pulse_checkpoint_verification.json'
BASELINE_SHA = '4ebf9a1dc4286607ffb21bc8c1eacbcb0926771698e9bfb8684ac1d12c8f9b18'
NOTE = 'docs/odd-pulse-budgeted-finite-bridge.md'
SCRIPT = 'scripts/validate_odd_pulse_budgeted_finite_bridge.py'
REPORT = 'results/odd_pulse_budgeted_finite_bridge.json'
CASES = ((6661, 13, 136), (8389, 14, 176), (9829, 33, 616),
         (11701, 25, 688), (20101, 14, 120), (23269, 14, 120),
         (57781, 18, 168), (82021, 16, 144), (484069, 23, 272))


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def budget_controls():
    # The two other margins follow symbolically from the first inequality.
    assert Q(1, 2)*1281-88 > 0
    assert Q(5, 2)*1281+21 > 0
    assert Q(1, 32)-Q(1, 36) == Q(1, 288)
    assert Q(328, 32)-Q(105, 36) == Q(2112, 288)
    rows = []
    for N in (1281, 1285, 2111, 2112, 2113, 4096, 2**30, 2**44):
        S = min(Q(N-328, 32), Q(N-105, 36))
        margins = [N-32*S-328, N-16*S-252, N-36*S-105, 3*N-16*S-143]
        assert S >= 1 and min(margins) >= 0
        assert S >= Q(N-328, 36)
        rows.append({'N': N, 'maximal_budget': str(S), 'four_margins': list(map(str, margins))})
    return rows


def direct_columns(base, row, output):
    a, d, e, f, pending = row
    low = output-pending
    if not 0 <= pending < base or not 0 <= low < base:
        return set()
    result = set()
    for A, D, E, F in product((0, 1), repeat=4):
        twice = low-a-D-e+base*(A+d+E)
        if twice % 2:
            continue
        x = twice//2
        u, v = x+a-base*A, x+D-base*d
        target_pending = u+v+F-base*f
        if not 0 <= x <= 2*base-2 or not all(0 <= z < base for z in (u, v, target_pending)):
            continue
        assert u+v+e-base*E == low
        result.add((x, (A, D, E, F, target_pending)))
    return result


def raw_case(N, expected_phase, expected_edges):
    m, base = (N-9)//4, (N-7)//2
    assert N == 4*m+9 and m >= 27 and m % 4 == 3
    powers, w = [], 1
    while not powers or w != 1:
        powers.append(w)
        w = -2*w % N
        assert len(powers) <= N
    L = len(powers)
    assert L % 8 == 4 and L <= 8004
    assert 5 not in powers and powers[L//2] == N-1
    root_ratio_index = powers.index(3*pow(5, -1, N) % N)
    assert root_ratio_index % 2 == 0
    root = classify_root(base)
    assert root['stationary_positive'] and root['critical_count'] == 2
    assert root['period'] == L
    assert root['critical_phases'][1]-root['critical_phases'][0] == L//2
    J = L//2-2
    frontier = {(1, 0, e, f, (m-1)//2-e+f) for e, f in product((0, 1), repeat=2)}
    w, layers, edges, comparisons, maximum = -3 % N, [], 0, 0, len(frontier)
    for phase in range(2, J):
        refs = decode_reference(m, w)
        c, d, r = refs
        next_w = -2*w % N
        next_refs = decode_reference(m, next_w)
        D = next_refs[1]
        assert 1 <= r < 2*m and 1 <= next_refs[2] < 2*m
        C = 3*m+1-m*d-r-c-D if phase % 2 == 0 else m-1-r+(3*m+2)*d
        following, edge_rows = set(), []
        states = sorted(frontier)
        for source_index, source in enumerate(states):
            for beta, output in enumerate((C, C+m)):
                assert 0 <= output <= 4*m and output != 2*m
                local = direct_columns(base, source, output)
                assert local == set(integer_columns(base, source, output))
                comparisons += 1
                for x, target in sorted(local):
                    following.add(target)
                    edge_rows.append((source_index, beta, x, target))
        targets = sorted(following)
        target_index = {row: i for i, row in enumerate(targets)}
        encoded = [[i, beta, x, target_index[target]] for i, beta, x, target in edge_rows]
        boundary = [row for row in states if row[4]+row[2]-row[3] in (-1, 0, 2*m, base)]
        assert not boundary
        layers.append({'phase': phase, 'coordinate': w, 'reference': refs,
                       'outputs': [C, C+m], 'states': states,
                       'target_states': targets, 'edges': encoded})
        edges += len(encoded)
        maximum = max(maximum, len(following))
        frontier, w = following, next_w
        integer_columns.cache_clear()
        if not frontier:
            assert phase+1 == expected_phase and phase+1 <= J-1
            break
    assert not frontier and edges == expected_edges
    assert all(layer['states'] for layer in layers)
    return {'N': N, 'base': base, 'L': L, 'J_minus_1': J-1,
            'odd_root_ratio_logarithm': root_ratio_index,
            'stationary_classification': root, 'first_empty_phase': phase+1,
            'raw_edges': edges, 'source_output_comparisons': comparisons,
            'maximum_frontier_rows': maximum, 'layers': layers,
            'boundary_frontiers_observed': 0,
            'complete_seed_superset_enumerated': True,
            'boundary_rows_excluded_by_assumption': False}


def main():
    assert digest(BASELINE) == BASELINE_SHA
    assert preserve(json.loads((ROOT/BASELINE).read_text())) == 2189
    budgets = budget_controls()
    cases = [raw_case(*case) for case in CASES]
    assert sum(row['raw_edges'] for row in cases) == 2440
    assert max(row['maximum_frontier_rows'] for row in cases) == 32
    sources = (NOTE, SCRIPT, BASELINE, 'docs/odd-pulse-balanced-orbit-cover.md',
               'docs/odd-pulse-balanced-orbit-cover-review.md',
               'docs/odd-pulse-same-orbit-arithmetic-balanced-review.md',
               'docs/odd-pulse-memory.md', 'docs/odd-pulse-lifted-memory.md',
               'docs/odd-two-critical-reset.md', 'lychrelf/odd_pulse_root_window.py',
               'scripts/validate_odd_single_critical_depth.py',
               'scripts/validate_odd_pulse_tail_range_controls.py')
    report = {
        'status': 'general_budget_and_nine_complete_raw_bridges_verified',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'budget_controls': budgets, 'finite_cases': cases,
        'summary': {'finite_moduli': len(cases), 'raw_edges': 2440,
                    'source_output_pairs_compared': sum(r['source_output_comparisons'] for r in cases),
                    'maximum_frontier_rows': 32, 'latest_empty_phase': 33},
        'general_all_history_budget_theorem_proved_in_note': True,
        'finite_cases_exhaustive_by_this_script_alone': False,
        'bounded_order_exhaustiveness_requires_separate_arithmetic_classification': True,
        'new_targeted_raw_replays_performed': True,
        'historical_census_or_broad_scan_rerun': False,
        'historical_test_suites_rerun': False,
        'ordinary_lychrel_existence_asserted': False,
        'source_sha256': {p: digest(p) for p in sources}}
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    assert preserve(json.loads((ROOT/BASELINE).read_text())) == 2189
    print(json.dumps({'status': report['status'], **report['summary']}))


if __name__ == '__main__':
    main()
