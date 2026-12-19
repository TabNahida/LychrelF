"""Independent exact controls for the longer fatal language review.

No author implementation, old graph, historical suite, or raw frontier
runner is imported. Only this reviewer's report is written.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations
from math import gcd, prod
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
AUTHOR_REPORT = 'results/odd_pulse_longer_fatal_language.json'
REVIEW_NOTE = 'docs/odd-pulse-longer-fatal-language-review.md'
REVIEW_SCRIPT = 'scripts/odd-pulse-longer-fatal-language-review.py'
REVIEW_REPORT = 'results/odd-pulse-longer-fatal-language-review.json'
BASELINE = 'results/short_orbit_pulse_checkpoint_verification.json'
BASELINE_HASH = 'f29d549c844fd99ff49e829c715bba5ad60acd1ebf3360076b24649a3ec9061e'
G = ({1, 3}, {-1, 1}, {-1, 1}, {-3, -1})
M = ((1, 0, 0, 1), (1, 1, 0, 2), (0, 1, 0, 0), (0, 1, 1, 1))


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def next_heights(parity, i, heights, j):
    constant = 2*(1-3*(i//2) if parity == 0 else i//2-1)
    return {constant+offset-h for h in heights for offset in (0, 2)} & G[j]


def verify_counts(saved):
    # Keep all 24 states; do not use the author's symmetry reduction.
    states = [(p, i, tuple(sorted(H))) for p in (0, 1) for i in range(4)
              for size in (1, 2) for H in combinations(sorted(G[i]), size)]
    types = [(0, (1,)), (0, (3,)), (0, (1, 3)),
             (1, (-1,)), (1, (1,)), (1, (-1, 1))]
    reduced = [0, 1, 1, 2, 3, 3]
    for index, (i, H) in enumerate(types):
        row = [0]*4
        for j in ((2, 3) if i % 2 == 0 else (0, 1)):
            middle = next_heights(0, i, H, j)
            for target in ((2, 3) if j % 2 == 0 else (0, 1)):
                result = next_heights(1, j, middle, target)
                if result:
                    if target > 1:
                        result, target = {-h for h in result}, 3-target
                    row[reduced[types.index((target, tuple(sorted(result))))]] += 1
        assert row == list(M[reduced[index]])
    for z in range(5):
        characteristic = sum(
            (-1)**sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4))
            * prod((z if i == p[i] else 0)-M[i][p[i]] for i in range(4))
            for p in permutations(range(4)))
        assert characteristic == z**4-3*z**3+z**2-2*z+1
    count = {state: 1 for state in states}
    values = [1, 1, 1, 1]
    compared = 0
    for depth in range(25):
        if depth % 2 == 0:
            row = saved[depth//2]
            full = sum(count[0, i, tuple(sorted(G[i]))] for i in range(4))
            assert row['counts_A_B_D_C'] == values
            assert full == 2*(values[1]+values[3]) == row['surviving_cylinders']
            assert Q(full, 2**(depth+1)) == Q(row['surviving_u_measure'])
            values = [sum(a*b for a, b in zip(row, values)) for row in M]
            compared += 1
        count = {
            (p, i, H): sum(
                count[1-p, j, tuple(sorted(result))]
                for j in ((2, 3) if i % 2 == 0 else (0, 1))
                if (result := next_heights(p, i, H, j)))
            for p, i, H in states
        }
    vector = [19, 48, 17, 35]
    image = [sum(a*b for a, b in zip(row, vector)) for row in M]
    assert image == [54, 137, 48, 100]
    assert all(7*x <= 20*y for x, y in zip(image, vector))
    return {'unreduced_states': len(states), 'even_depth_counts_checked': compared,
            'positive_vector_inequality_checked': True}


def verify_grids(rows):
    checked = []
    for row in rows:
        m, budget, depth = row['m'], row['memory_budget'], row['depth']
        totals = Counter()
        for r in range(1, 2*m):
            numerator = r
            heights = G[2*r//m]
            for j in range(depth+1):
                residue = 2*numerator % m
                threshold = budget+2*j+2+4*(2**j-1)
                if min(residue, m-residue) <= threshold:
                    totals['bad'] += 1
                    break
                if j == depth:
                    totals['safe_survivor'] += bool(heights)
                    break
                following = -2*numerator % (2*m)
                heights = next_heights(j % 2, 2*numerator//m, heights, 2*following//m)
                numerator = following
        assert totals['bad'] == row['failed_guard_grid_points']
        assert totals['safe_survivor'] == row['safe_limiting_survivor_grid_points']
        direct_bound = sum(5*2**j*(Q(budget+2*j+2+4*(2**j-1), 2**j)+1)
                           for j in range(depth+1))
        assert direct_bound == 5*(depth+1)*(budget+depth-2)+50*2**depth-25
        assert direct_bound == row['guard_bound']
        checked.append({'m': m, 'depth': depth, **totals})
    return checked


def verify_hierarchy(rows):
    for row in rows:
        a = row['a']
        value = Q(9, 64*4**a)
        heights = G[0]
        for j, phase in enumerate(row['trajectory']):
            i = int(2*value)
            assert phase == {'phase': j, 'u': str(value), 'cell': i, 'heights': sorted(heights)}
            if j == 2*a+4:
                assert not heights
                break
            assert heights
            following = (-2*value) % 2
            heights = next_heights(j % 2, i, heights, int(2*following))
            value = following
    return len(rows)


def verify_branch(branch):
    cells = branch['source_cells']+[branch['final_cell']]
    target = branch['final_cell']
    intervals = [(Q(target, 2), Q(target+1, 2))]
    for i in reversed(cells[:-1]):
        lo, hi = intervals[-1]
        constant = 2*(1+i//2)
        source = ((constant-hi)/2, (constant-lo)/2)
        assert Q(i, 2) <= source[0] < source[1] <= Q(i+1, 2)
        intervals.append(source)
    intervals.reverse()
    heights = set(branch['initial_heights'])
    slope, constant = 1, 0
    for j, (i, interval) in enumerate(zip(cells, intervals)):
        row = branch['rows'][j]
        assert row['whole_open_range'] == list(map(str, interval))
        assert row['heights'] == sorted(heights) and heights <= G[i]
        if j < len(cells)-1:
            heights = next_heights((1+j) % 2, i, heights, cells[j+1])
            slope, constant = -2*slope, 2*(1+i//2)-2*constant
    assert branch['affine_slope'] == slope and branch['affine_constant'] == constant
    assert branch['final_heights'] == sorted(heights)


def verify_family(rows):
    total = 0
    for row in rows:
        k = row['k']
        repetitions = 6+50*k
        order_half = 25+150*k
        modulus = (4**order_half+1)//125
        numerator = (53*modulus+391)//252
        assert k % 5 != 4
        assert (modulus, numerator) == (row['N'], row['numerator'])
        assert 252*numerator == 53*modulus+391 and gcd(numerator, modulus) == 1
        assert modulus % 16 == 5 and gcd(modulus, 15) == 1
        slope = 16384*64**repetitions
        constant = -Q(868352*64**repetitions+48802, 63)
        initial = Q(4*numerator, modulus)
        assert slope*initial+constant == 2-initial
        value, heights = initial, G[1]
        seen = set()
        for j in range(4*order_half):
            assert value not in seen and heights
            seen.add(value)
            if j == 2*order_half:
                assert value == 2-initial and heights == G[2]
            following = (-2*value) % 2
            assert (2*following).denominator != 1
            heights = next_heights((1+j) % 2, int(2*value), heights, int(2*following))
            value = following
        assert value == initial and heights == G[1]
        total += len(seen)
    return {'selected_family_members': len(rows), 'complete_occupancy_columns_checked': total}


def verify_raw_saved_guards(raw):
    # Recheck recorded guards and terminal counts without replaying raw frontiers.
    for row in raw['cases']:
        m, r, depth = row['m'], row['r'], row['depth']
        value = Q(r, m)
        for j, recorded in enumerate(row['clearance_margins']):
            fractional_half = value-Q(int(2*value), 2)
            distance = min(fractional_half, Q(1, 2)-fractional_half)
            epsilon = Q(7+2*j+2+4*(2**j-1), 2*m)
            assert distance-epsilon == Q(recorded) > 0
            value = (-2*value) % 2
        assert len(row['raw_frontier_sizes']) == depth+1
        assert all(row['raw_frontier_sizes'][:-1]) and row['raw_frontier_sizes'][-1] == 0
        assert row['first_empty_phase'] == depth
    return {'saved_case_guards_checked': len(raw['cases']), 'raw_frontiers_replayed': False}


def main():
    assert digest(BASELINE) == BASELINE_HASH

    authored = json.loads((ROOT/AUTHOR_REPORT).read_text())
    for source, expected in authored['source_sha256'].items():
        assert digest(source) == expected, source
    counts = verify_counts(authored['transition_and_recurrence_controls']['selected_all_length_counts'])
    grids = verify_grids(authored['finite_base_clearance_grid_controls'])
    hierarchy = verify_hierarchy(authored['fatal_hierarchy_controls'])
    branches = authored['full_survival_affine_branches']
    for branch in [branches['prefix'], *branches['blocks'], branches['suffix']]:
        verify_branch(branch)
    family = verify_family(authored['selected_antipodal_family_controls'])
    raw = verify_raw_saved_guards(authored['selected_longer_raw_extinction_controls'])
    sources = [AUTHOR_REPORT, REVIEW_NOTE, REVIEW_SCRIPT, *authored['source_sha256']]
    report = {'status': 'independent_longer_fatal_language_review_passed',
              'review_scope': 'All-length occupancy decay, finite-base counting, fatal hierarchy, and unbounded nonqualifying limiting family.',
              'count_controls': counts, 'grid_controls': grids,
              'fatal_hierarchy_members': hierarchy, 'inverse_affine_branches': 6,
              'family_controls': family, 'saved_raw_controls': raw,
              'authored_report_source_bindings_checked': len(authored['source_sha256']),
              'authored_validator_imported': False,
              'historical_suites_or_graphs_rerun': False,
              'source_sha256': {source: digest(source) for source in dict.fromkeys(sources)}}
    (ROOT/REVIEW_REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key: report[key] for key in ('status', 'count_controls', 'family_controls')}))


if __name__ == '__main__':
    main()
