"""Exact controls for the all-length occupancy recurrence and its limits.

Only new finite transition, rational, and selected raw controls are run.
No historical suite or broad scan over bases is invoked.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import floor, gcd
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_pulse_root_window import decode_reference
from scripts.validate_odd_single_critical_depth import integer_columns

BASELINE = 'results/short_orbit_pulse_checkpoint_verification.json'
BASELINE_SHA = 'f29d549c844fd99ff49e829c715bba5ad60acd1ebf3360076b24649a3ec9061e'
NOTE = 'docs/odd-pulse-longer-fatal-language.md'
SCRIPT = 'scripts/validate_odd_pulse_longer_fatal_language.py'
REPORT = 'results/odd_pulse_longer_fatal_language.json'
G = (frozenset((1, 3)), frozenset((-1, 1)),
     frozenset((-1, 1)), frozenset((-3, -1)))
TYPES = ((0, (1,)), (0, (3,)), (0, (1, 3)),
         (1, (-1,)), (1, (1,)), (1, (-1, 1)))
NAMES = ('A', 'B', 'BF', 'D', 'C', 'CF')
MATRIX = ((1, 0, 0, 1), (1, 1, 0, 2), (0, 1, 0, 0), (0, 1, 1, 1))
PREFIX = (1, 0)
BLOCK = (2, 2, 2, 2, 3, 0)
SUFFIX = (3, 1, 0, 3, 1, 0, 2, 2, 3, 0, 3, 0)


def occupancy(parity, cell, heights, next_cell):
    K = 1-3*(cell//2) if parity == 0 else cell//2-1
    return frozenset(2*K+2*beta-h for h in heights for beta in (0, 1)) & G[next_cell]


def reference_step(u):
    return 2*(1+floor(u))-2*u


def cell(u):
    assert 0 < u < 2 and (2*u).denominator != 1
    return floor(2*u)


def reflect_type(i, H):
    if i > 1:
        i, H = 3-i, tuple(sorted(-h for h in H))
    return i, tuple(sorted(H))


def mul(A, B):
    return [[sum(a*b for a, b in zip(row, column)) for column in zip(*B)] for row in A]


def matvec(A, v):
    return [sum(a*b for a, b in zip(row, v)) for row in A]


def transition_controls():
    expected = {
        'even': [['D'], ['A', 'CF'], ['A', 'CF'], ['B'], ['BF', 'C'], ['BF', 'C']],
        'odd': [['BF', 'C'], ['B'], ['BF', 'C'], ['A', 'CF'], ['D'], ['A', 'CF']],
    }
    index = {kind: j for j, kind in enumerate(TYPES)}
    transition_matrices = []
    table = {}
    for parity, label in enumerate(('even', 'odd')):
        rows, A = [], [[0]*6 for _ in range(6)]
        for row, (i, H) in enumerate(TYPES):
            targets = []
            for j in ((2, 3) if i % 2 == 0 else (0, 1)):
                target = occupancy(parity, i, H, j)
                # Check complementation before taking the quotient.
                reflected = occupancy(parity, 3-i, {-h for h in H}, 3-j)
                assert reflected == {-h for h in target}
                if target:
                    column = index[reflect_type(j, target)]
                    A[row][column] += 1
                    targets.append(NAMES[column])
            assert sorted(targets) == sorted(expected[label][row])
            rows.append({'type': NAMES[row], 'targets': targets})
        table[label] = rows
        transition_matrices.append(A)
    two_step = mul(*transition_matrices)
    assert two_step == [[1, 0, 0, 0, 0, 1], [1, 0, 1, 0, 1, 1],
                        [1, 0, 1, 0, 1, 1], [0, 1, 0, 0, 0, 0],
                        [0, 0, 1, 1, 1, 0], [0, 0, 1, 1, 1, 0]]
    reduction = (0, 1, 1, 2, 3, 3)
    for source in range(6):
        reduced = [sum(two_step[source][j] for j in range(6) if reduction[j] == k)
                   for k in range(4)]
        assert reduced == list(MATRIX[reduction[source]])

    identity = [[int(i == j) for j in range(4)] for i in range(4)]
    powers = [identity]
    for _ in range(4):
        powers.append(mul(powers[-1], MATRIX))
    assert all(powers[4][i][j]-3*powers[3][i][j]+powers[2][i][j]
               -2*powers[1][i][j]+identity[i][j] == 0 for i in range(4) for j in range(4))
    # Newton identities independently recover the characteristic polynomial.
    coefficients = [1]
    traces = [sum(powers[k][i][i] for i in range(4)) for k in range(1, 5)]
    for k in range(1, 5):
        numerator = -sum(coefficients[k-j]*traces[j-1] for j in range(1, k+1))
        assert numerator % k == 0
        coefficients.append(numerator//k)
    assert coefficients == [1, -3, 1, -2, 1]
    vector = [19, 48, 17, 35]
    image = matvec(MATRIX, vector)
    assert image == [54, 137, 48, 100]
    assert all(7*a <= 20*b for a, b in zip(image, vector))

    states = []
    for p in (0, 1):
        for i, legal in enumerate(G):
            ordered = sorted(legal)
            states.extend((p, i, H) for H in ((ordered[0],), (ordered[1],), tuple(ordered)))
    counts = {state: 1 for state in states}
    reduced_counts = [1, 1, 1, 1]
    rows, U = [], []
    for depth in range(25):
        if depth % 2 == 0:
            q = depth//2
            total = sum(counts[0, i, tuple(sorted(G[i]))] for i in range(4))
            value = reduced_counts[1]+reduced_counts[3]
            assert total == 2*value
            assert 17*value*7**q <= 83*20**q
            rows.append({'q': q, 'depth': depth, 'counts_A_B_D_C': reduced_counts[:],
                         'U_q': value, 'surviving_cylinders': total,
                         'surviving_u_measure': str(Fraction(value, 4**q))})
            U.append(value)
            reduced_counts = matvec(MATRIX, reduced_counts)
        following = {}
        for state in states:
            p, i, H = state
            count = 0
            for j in ((2, 3) if i % 2 == 0 else (0, 1)):
                nxt = occupancy(p, i, H, j)
                if nxt:
                    count += counts[1-p, j, tuple(sorted(nxt))]
            following[state] = count
        counts = following
    assert U[:7] == [2, 7, 20, 57, 163, 465, 1326]
    for q in range(len(U)-4):
        assert U[q+4] == 3*U[q+3]-U[q+2]+2*U[q+1]-U[q]
    return {'one_column_table': table, 'two_column_six_state_matrix': two_step,
            'four_state_matrix': MATRIX, 'characteristic_coefficients': coefficients,
            'positive_vector': vector, 'positive_vector_image': image,
            'selected_all_length_counts': rows}


def half_grid_distance(u):
    lo = floor(2*u)
    return min(u-Fraction(lo, 2), Fraction(lo+1, 2)-u)


def grid_controls(counts):
    rows = []
    U = {row['q']: row['U_q'] for row in counts['selected_all_length_counts']}
    for m, S, depth in ((2047, 3, 4), (4095, 7, 6), (16383, 7, 8)):
        bad = safe_survivors = 0
        for r in range(1, 2*m):
            u = Fraction(r, m)
            H = G[min(3, floor(2*u))]
            guard_failed = False
            for j in range(depth+1):
                epsilon = Fraction(S+2*j+2+4*(2**j-1), 2*m)
                if half_grid_distance(u) <= epsilon:
                    guard_failed = True
                    break
                if j < depth:
                    nxt = reference_step(u)
                    H = occupancy(j % 2, cell(u), H, min(3, floor(2*nxt)))
                    u = nxt
            bad += guard_failed
            safe_survivors += not guard_failed and bool(H)
        bad_bound = 5*(depth+1)*(S+depth-2)+50*2**depth-25
        survivor_bound = 2*U[depth//2]*(m//2**(depth+1)+1)
        assert bad <= bad_bound
        assert safe_survivors <= survivor_bound
        assert bad+safe_survivors <= bad_bound+survivor_bound
        assert bad_bound+survivor_bound < 2*m-1
        rows.append({'m': m, 'memory_budget': S, 'depth': depth,
                     'failed_guard_grid_points': bad,
                     'safe_limiting_survivor_grid_points': safe_survivors,
                     'guard_bound': bad_bound, 'cylinder_bound': survivor_bound,
                     'sum_bound': bad_bound+survivor_bound,
                     'actual_raw_frontier_scan_performed': False})
    return rows


def fatal_hierarchy_controls():
    rows = []
    for a in range(5):
        u = Fraction(9, 64*4**a)
        H = G[0]
        trajectory = []
        for j in range(2*a+5):
            trajectory.append({'phase': j, 'u': str(u), 'cell': cell(u), 'heights': sorted(H)})
            if j == 2*a+4:
                assert not H
                break
            assert H
            nxt = reference_step(u)
            H = occupancy(j % 2, cell(u), H, cell(nxt))
            u = nxt
        rows.append({'a': a, 'first_empty_phase': 2*a+4, 'trajectory': trajectory})
    return rows


def raw_fatal_controls():
    m, S = 65535, 7
    base, N = 2*m+1, 4*m+9
    rows, edge_count = [], 0
    for a in (1, 2):
        depth = 2*a+4
        r = round(Fraction(9*m, 64*4**a))
        for c in (0, 1):
            w = r+(2*m+6 if c == 0 else 2)
            refs = [decode_reference(m, w*pow(-2, j, N) % N) for j in range(depth+1)]
            limiting = Fraction(r, m)
            margins = []
            for j, (_, _, rr) in enumerate(refs):
                epsilon = Fraction(S+2*j+2+4*(2**j-1), 2*m)
                margin = half_grid_distance(limiting)-epsilon
                assert margin > 0
                assert floor(2*limiting) == floor(Fraction(2*rr, m))
                margins.append(str(margin))
                limiting = reference_step(limiting)
            constants = []
            for j in range(depth):
                cc, d, rr = refs[j]
                D = refs[j+1][1]
                constants.append(3*m+1-m*d-rr-cc-D if j % 2 == 0
                                 else m-1-rr+(3*m+2)*d)
            for s in range(-S, S+1, 2):
                values = {r+(s+h*m)//2 for h in G[0]}
                frontier = {(aa, dd, e, f, value-e+f) for value in values
                            for aa, dd, e, f in product((0, 1), repeat=4)
                            if 0 <= value-e+f < base}
                sizes = [len(frontier)]
                for j, C in enumerate(constants):
                    assert frontier
                    following = set()
                    for source in frontier:
                        for y in (C, C+m):
                            for _, target in integer_columns(base, source, y):
                                assert 1 <= target[4]+target[2]-target[3] < 2*m
                                following.add(target)
                                edge_count += 1
                    frontier = following
                    sizes.append(len(frontier))
                assert not frontier
                rows.append({'m': m, 'c': c, 'r': r, 'incoming_memory': s,
                             'depth': depth, 'clearance_margins': margins,
                             'raw_frontier_sizes': sizes, 'first_empty_phase': depth})
            integer_columns.cache_clear()
    return {'cases': rows, 'raw_edges': edge_count,
            'ordinary_or_exceptional_boundary_rows': 0}


def affine_branch(source_cells, final_cell, initial_heights):
    slope, constant = 1, 0
    for i in source_cells:
        slope, constant = -2*slope, 2*(1+i//2)-2*constant
    # Propagate the entire inverse image of the final open half-cell.
    a, c = Fraction(1, slope), Fraction(-constant, slope)
    interval = (Fraction(final_cell, 2), Fraction(final_cell+1, 2))
    H, rows = frozenset(initial_heights), []
    cells = tuple(source_cells)+(final_cell,)
    for j, i in enumerate(cells):
        lo, hi = sorted(a*v+c for v in interval)
        assert Fraction(i, 2) <= lo < hi <= Fraction(i+1, 2)
        assert H and H <= G[i]
        rows.append({'phase': j, 'cell': i, 'heights': sorted(H),
                     'whole_open_range': [str(lo), str(hi)]})
        if j < len(source_cells):
            H = occupancy((1+j) % 2, i, H, cells[j+1])
            a, c = -2*a, 2*(1+i//2)-2*c
    assert (a, c) == (1, 0)
    return {'source_cells': source_cells, 'final_cell': final_cell,
            'initial_heights': sorted(initial_heights), 'final_heights': sorted(H),
            'affine_slope': slope, 'affine_constant': constant, 'rows': rows}


def surviving_branches():
    prefix = affine_branch(PREFIX, 2, G[1])
    assert prefix['final_heights'] == [1]
    assert (prefix['affine_slope'], prefix['affine_constant']) == (4, -2)
    blocks = [affine_branch(BLOCK, target, incoming)
              for target in (2, 3) for incoming in (frozenset((1,)), G[2])]
    for branch in blocks:
        assert (branch['affine_slope'], branch['affine_constant']) == (64, -86)
        assert branch['final_heights'] == ([-1, 1] if branch['final_cell'] == 2 else [-1])
    suffix = affine_branch(SUFFIX, 2, frozenset((-1,)))
    assert suffix['final_heights'] == [-1, 1]
    assert (suffix['affine_slope'], suffix['affine_constant']) == (4096, -6366)
    assert 217088+12232 == 63*3640
    assert 48875 == 125*17*23
    return {'prefix': prefix, 'blocks': blocks, 'suffix': suffix}


def surviving_family_control(k):
    assert k >= 0 and k % 5 != 4
    a = 6+50*k
    Horder = 7+3*a
    half_length = 14+6*a
    assert Horder == 25+150*k and half_length == 2*Horder
    M = 4**Horder+1
    assert M % 125 == 0 and M % 625 != 0
    N = M//125
    numerator = 217088*64**a+12232
    assert numerator % 63 == 0
    assert 4*numerator == 53*M+48875
    assert gcd(M, 63*17*23) == 1
    assert gcd(numerator//63, M) == 125
    x = Fraction(numerator, 63*M)
    assert x.denominator == N
    n = x.numerator
    assert 252*n == 53*N+391 and gcd(n, N) == 1
    assert N % 16 == 5 and gcd(N, 15) == 1
    cells = PREFIX+BLOCK*a+SUFFIX+(2,)
    assert len(cells) == half_length+1
    u = 4*x
    initial = u
    heights = G[1]
    half_rows = []
    for j, expected in enumerate(cells):
        assert cell(u) == expected and heights
        half_rows.append({'phase': j, 'cell': expected, 'heights': sorted(heights)})
        if j < half_length:
            following = reference_step(u)
            heights = occupancy((1+j) % 2, expected, heights, cell(following))
            u = following
    assert u == 2-initial and heights == G[2]
    # Verify the complete periodic occupancy, rather than one selected path.
    period_points = []
    u, heights = initial, G[1]
    minimum_clearance = Fraction(1)
    for j in range(2*half_length):
        period_points.append(u)
        minimum_clearance = min(minimum_clearance, half_grid_distance(u))
        following = reference_step(u)
        heights = occupancy((1+j) % 2, cell(u), heights, cell(following))
        assert heights
        u = following
    assert u == initial and heights == G[1]
    assert len(set(period_points)) == 2*half_length
    assert all(period_points[(j+half_length) % (2*half_length)] == 2-v
               for j, v in enumerate(period_points))
    K = {pow(4, j, N) for j in range(2*Horder)}
    group = {pow(-2, j, N) for j in range(4*Horder)}
    assert len(K) == 2*Horder and len(group) == 4*Horder
    assert pow(4, Horder, N) == N-1
    assert 5 not in group and 3*pow(5, -1, N) % N not in K
    return {'k': k, 'block_repetitions': a, 'H': Horder, 'N': N, 'numerator': n,
            'initial_u': str(initial), 'half_period': half_length,
            'least_full_period': 2*half_length,
            'full_occupancy_half_rows': half_rows,
            'minimum_half_grid_clearance': str(minimum_clearance),
            'positivity_5_absent': True, 'actual_odd_root_ratio_absent': True,
            'finite_base_raw_survival_asserted': False}


def main():
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    transitions = transition_controls()
    grids = grid_controls(transitions)
    hierarchy = fatal_hierarchy_controls()
    raw = raw_fatal_controls()
    branches = surviving_branches()
    families = [surviving_family_control(k) for k in (0, 1, 2)]
    sources = (NOTE, SCRIPT, BASELINE,
               'docs/odd-pulse-short-memory-fatal-words.md',
               'docs/odd-pulse-short-memory-fatal-words-review.md',
               'docs/odd-pulse-lifted-memory.md',
               'docs/odd-pulse-critical-root-cocycle.md',
               'docs/odd-pulse-short-orbit-paired-avoidance.md',
               'docs/odd-pulse-short-orbit-paired-avoidance-review.md',
               'lychrelf/odd_pulse_root_window.py',
               'scripts/validate_odd_single_critical_depth.py')
    summary = {'unreduced_occupancy_states': 24,
               'recurrence_prefix_lengths_checked': len(transitions['selected_all_length_counts']),
               'fixed_rational_grid_controls': len(grids),
               'longer_raw_fatal_cases': len(raw['cases']), 'longer_raw_edges': raw['raw_edges'],
               'whole_affine_branch_controls': 6,
               'selected_surviving_family_members': len(families),
               'full_occupancy_cycle_columns_checked': sum(f['least_full_period'] for f in families)}
    report = {'status': 'longer_fatal_language_decay_and_antipodal_family_verified',
              'summary': summary, 'baseline_sha256': BASELINE_SHA,
              'transition_and_recurrence_controls': transitions,
              'finite_base_clearance_grid_controls': grids,
              'fatal_hierarchy_controls': hierarchy,
              'selected_longer_raw_extinction_controls': raw,
              'full_survival_affine_branches': branches,
              'selected_antipodal_family_controls': families,
              'all_length_decay_proved_in_note': True,
              'all_history_finite_base_count_proved_in_note': True,
              'unbounded_full_occupancy_antipodal_family_proved_in_note': True,
              'limiting_survivors_asserted_seed_reachable': False,
              'actual_odd_root_counterexample_asserted': False,
              'ordinary_lychrel_existence_asserted': False,
              'historical_suites_or_broad_base_scans_rerun': False,
              'independent_review_of_new_package_recorded': False,
              'source_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources}}
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], **summary}))


if __name__ == '__main__':
    main()
