"""New exact controls for short-memory fatal words and a fourth-column trap.

No historical suite, arithmetic base scan, or archived raw replay is run.
The unbounded statements are proved in the companion English document.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import ceil, floor
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_pulse_root_window import decode_reference
from scripts.validate_odd_single_critical_depth import integer_columns

BASELINE = 'results/conductor_pulse_checkpoint_verification.json'
BASELINE_SHA = '69ebc8ef9fbbc81bdea6cc2e8d95a8b7d7d2835eb2a73ff9a286c8b88e5c3bc6'
NOTE = 'docs/odd-pulse-short-memory-fatal-words.md'
SCRIPT = 'scripts/validate_odd_pulse_short_memory_fatal_words.py'
REPORT = 'results/odd_pulse_short_memory_fatal_words.json'
G = (frozenset((1, 3)), frozenset((-1, 1)),
     frozenset((-1, 1)), frozenset((-3, -1)))


def norm(row):
    return row[4]+row[2]-row[3]


def full_fibers(base, values):
    return {(a, d, e, f, rho-e+f) for rho in values
            for a, d, e, f in product((0, 1), repeat=4)
            if 0 <= rho-e+f < base}


def references(m, c, r, depth, complemented=False):
    modulus = 4*m+9
    w = r+(2*m+6 if c == 0 else 2)
    if complemented:
        w = -w % modulus
    refs = [decode_reference(m, w*pow(-2, j, modulus) % modulus)
            for j in range(depth+1)]
    if any(not 1 <= rr < 2*m for _, _, rr in refs):
        raise ValueError('the reference window must be interior')
    outputs = []
    for j in range(depth):
        cc, dd, rr = refs[j]
        next_d = refs[j+1][1]
        outputs.append(3*m+1-m*dd-rr-cc-next_d if j % 2 == 0
                       else m-1-rr+(3*m+2)*dd)
    return refs, outputs


def advance_raw(base, frontier, constants, summary):
    summary['complete_raw_sources'] += len(frontier)
    for j, C in enumerate(constants):
        following = set()
        for source in frontier:
            for y in (C, C+base//2):
                for _, target in integer_columns(base, source, y):
                    following.add(target)
                    summary['raw_edges'] += 1
        frontier = following
        summary['ordinary_boundary_rows'] += sum(norm(row) in (0, base-1) for row in frontier)
        summary['exceptional_boundary_rows'] += sum(norm(row) in (-1, base) for row in frontier)
        if j == 2 and frontier:
            summary['cases_surviving_three_columns'] += 1
    assert not frontier


def extension_controls():
    summary = {'parameter_cases': 0, 'complete_raw_sources': 0, 'raw_edges': 0,
               'ordinary_boundary_rows': 0, 'exceptional_boundary_rows': 0,
               'cases_surviving_three_columns': 0}
    parameters = []
    for m in (55, 67, 127, 255, 443):
        base = 2*m+1
        for S in sorted({max(1, m//16), (m-24)//9}):
            assert m >= 9*S+24
            lo = ceil(Fraction(11*m-S-8, 16))
            hi = floor(Fraction(23*m-S-12, 32))
            count = 0
            for c in (0, 1):
                for r in range(lo, hi+1):
                    try:
                        refs, Cs = references(m, c, r, 4)
                    except ValueError:
                        continue
                    assert [row[:2] for row in refs[1:4]] == [(0, 0)]*3
                    assert refs[1][2] == 2*m-2*r-c
                    assert refs[2][2] == 4*r+2*c-2*m
                    assert refs[3][2] == 6*m-8*r-4*c
                    for s in range(-S, S+1):
                        if s % 4 != 3:
                            continue
                        values = {r+(s+h*m)//2 for h in range(-9, 10, 2)
                                  if -1 <= r+(s+h*m)//2 <= base}
                        assert values == {r+(s-m)//2, r+(s+m)//2}
                        assert all(1 <= value < 2*m for value in values)
                        alpha = Fraction(5*m+2-4*r-2*c-s, 2)
                        beta = Fraction(8*r-5*m+4*c+s-4, 2)
                        gamma = Fraction(15*m+6-16*r-8*c-s, 2)
                        assert alpha.denominator == beta.denominator == gamma.denominator == 1
                        assert m+2 <= alpha <= 2*m-1
                        assert 1 <= beta <= m-2
                        assert gamma >= m+2 and gamma % 2 == 0
                        assert Fraction(32*r+16*c+s-23*m-8, 2) <= -2
                        for complemented in (False, True):
                            actual_values = {2*m-v for v in values} if complemented else values
                            _, actual_Cs = references(m, c, r, 4, complemented)
                            assert actual_Cs == ([3*m-C for C in Cs] if complemented else Cs)
                            advance_raw(base, full_fibers(base, actual_values), actual_Cs, summary)
                            summary['parameter_cases'] += 1
                            count += 1
                    integer_columns.cache_clear()
            parameters.append({'m': m, 'memory_budget': S,
                               'extension_integer_interval': [lo, hi], 'cases': count})
    assert summary['cases_surviving_three_columns'] > 0
    assert summary['ordinary_boundary_rows'] > 0
    assert summary['exceptional_boundary_rows'] == 0
    return {'summary': summary, 'parameters': parameters}


def invalid_residue_witness():
    m, S, c, r, s = 443, 27, 0, 306, -19
    base = 2*m+1
    assert m >= 9*S+24 and abs(s) <= S and s % 4 == 1
    assert Fraction(11*m-S-8, 16) <= r <= Fraction(23*m-S-12, 32)
    _, Cs = references(m, c, r, 4)
    values = [518, 506, 105, -1, 233]
    outputs = [Cs[0], Cs[1]+m, Cs[2], Cs[3]]
    assert outputs == [1024, 611, 992, 232]
    paths = {row: [row] for row in full_fibers(base, {values[0]})}
    inputs = {}
    for j, y in enumerate(outputs):
        following = {}
        for source, history in paths.items():
            for x, target in integer_columns(base, source, y):
                if norm(target) == values[j+1]:
                    following.setdefault(target, history+[target])
                    inputs.setdefault((source, target, y), x)
        paths = following
        assert paths
    history = next(iter(paths.values()))
    edges = [{'output': y, 'input': inputs[(history[j], history[j+1], y)],
              'source': history[j], 'target': history[j+1]} for j, y in enumerate(outputs)]
    integer_columns.cache_clear()
    return {'m': m, 'memory_budget': S, 'c': c, 'r': r, 'invalid_memory': s,
            'normalized_values': values, 'raw_edges': edges,
            'seed_reachability_asserted': False}


def limiting_step(parity, cell, heights, next_cell):
    K = 1-3*(cell//2) if parity == 0 else cell//2-1
    return frozenset(2*K+2*beta-h for h in heights for beta in (0, 1)) & G[next_cell]


def limiting_cylinder(left, right, depth):
    """Verify complete open affine ranges, not only the midpoint itinerary."""
    slope, constant = Fraction(1), Fraction(0)
    cells, ranges = [], []
    for j in range(depth+1):
        bounds = sorted((slope*left+constant, slope*right+constant))
        midpoint = sum(bounds)/2
        cell = floor(2*midpoint)
        assert Fraction(cell, 2) <= bounds[0] < bounds[1] <= Fraction(cell+1, 2)
        assert 0 <= cell <= 3
        cells.append(cell)
        ranges.append(list(map(str, bounds)))
        slope, constant = -2*slope, 2*(1+cell//2)-2*constant
    H = G[cells[0]]
    occupancies = [sorted(H)]
    for j in range(depth):
        H = limiting_step(j % 2, cells[j], H, cells[j+1])
        occupancies.append(sorted(H))
    return {'initial_open_interval': [str(left), str(right)],
            'cells': cells, 'open_affine_ranges': ranges,
            'occupancies': occupancies, 'fatal': not H}


def limiting_controls():
    depth, denominator = 4, 32
    rows = [limiting_cylinder(Fraction(j, denominator), Fraction(j+1, denominator), depth)
            for j in range(2*denominator)]
    fatal = [j for j, row in enumerate(rows) if row['fatal']]
    runs = []
    for j in fatal:
        if runs and runs[-1][1] == j:
            runs[-1][1] = j+1
        else:
            runs.append([j, j+1])
    expected = [(4, 5), (11, 12), (14, 23), (27, 28),
                (36, 37), (41, 50), (52, 53), (59, 60)]
    assert list(map(tuple, runs)) == expected
    assert len(fatal) == 24 and Fraction(len(fatal), denominator) == Fraction(3, 4)
    chosen = rows[22]
    assert chosen['cells'] == [1, 1, 1, 0, 2]
    assert chosen['occupancies'] == [[-1, 1], [1], [-1], [3], []]
    return {'depth': depth, 'cylinders': rows, 'fatal_cylinder_count': len(fatal),
            'merged_open_regions': [[str(Fraction(a, denominator)), str(Fraction(b, denominator))]
                                    for a, b in expected],
            'internal_dyadic_endpoints_require_clearance': True}


def half_grid_distance(value):
    lower = floor(2*value)
    return min(value-Fraction(lower, 2), Fraction(lower+1, 2)-value)


def clearance_controls():
    summary = {'parameter_cases': 0, 'complete_raw_sources': 0, 'raw_edges': 0,
               'ordinary_boundary_rows': 0, 'exceptional_boundary_rows': 0,
               'cases_surviving_three_columns': 0}
    windows = []
    for m in (511, 1023):
        base, S, depth = 2*m+1, 7, 4
        for numerator in (9, 23, 45, 55):
            r = round(Fraction(m*numerator, 64))
            for c in (0, 1):
                refs, Cs = references(m, c, r, depth)
                v = Fraction(r, m)
                cells, clearances, errors = [], [], []
                for j, (_, _, rr) in enumerate(refs):
                    guard = Fraction(S+2*j+2+4*(2**j-1), 2*m)
                    assert half_grid_distance(v) > guard, (m, numerator, c, j)
                    u = Fraction(rr, m)
                    error = abs(u-v)
                    assert error <= Fraction(2*(2**j-1), m)
                    assert floor(2*u) == floor(2*v)
                    assert half_grid_distance(u) > Fraction(S+2*j+2, 2*m)
                    cells.append(floor(2*u))
                    clearances.append(str(half_grid_distance(v)-guard))
                    errors.append(str(error))
                    v = 2*(1+floor(v))-2*v
                H = G[cells[0]]
                for j in range(depth):
                    H = limiting_step(j % 2, cells[j], H, cells[j+1])
                assert not H
                for s in range(-S, S+1, 2):
                    values = {r+(s+h*m)//2 for h in G[cells[0]]}
                    for complemented in (False, True):
                        actual_values = {2*m-v for v in values} if complemented else values
                        _, actual_Cs = references(m, c, r, depth, complemented)
                        advance_raw(base, full_fibers(base, actual_values), actual_Cs, summary)
                        summary['parameter_cases'] += 1
                windows.append({'m': m, 'memory_budget': S, 'c': c, 'r': r,
                                'cells': cells, 'limiting_clearance_margins': clearances,
                                'reference_perturbations': errors})
                integer_columns.cache_clear()
    assert summary['ordinary_boundary_rows'] == summary['exceptional_boundary_rows'] == 0
    return {'summary': summary, 'windows': windows}


def size_and_obstruction_controls():
    rows = []
    for m, S in ((55, 1), (127, 7), (443, 27), (443, 46), (4095, 63)):
        assert m >= 9*S+24
        N = 4*m+9
        lo, hi = ceil(Fraction(7*m+S-6, 16)), floor(Fraction(23*m-S-12, 32))
        positive = [set(range(lo+2, hi+3)), set(range(lo+2*m+6, hi+2*m+7))]
        components = positive+[{(-v) % N for v in I} for I in positive]
        union = set().union(*components)
        assert len(union) == sum(map(len, components))
        assert union == {-v % N for v in union}
        lower = Fraction(9*N-12*S-209, 32)
        assert len(union) >= lower
        rows.append({'m': m, 'memory_budget': S, 'interval_lengths': list(map(len, components)),
                     'union_size': len(union), 'rational_size_lower_bound': str(lower)})
    assert Fraction(3, 17)-Fraction(7, 64) == Fraction(73, 1088) > 0
    assert Fraction(23, 128)-Fraction(3, 17) == Fraction(7, 2176) > 0
    assert Fraction(12, 17)-Fraction(11, 16) == Fraction(5, 272) > 0
    assert Fraction(23, 32)-Fraction(12, 17) == Fraction(7, 544) > 0
    time_budgets = []
    for P in (10, 14, 30, 70, 1110):
        t = P-8
        S = 2*t-3+4*((t-2)//3)
        L = 2*P
        assert S >= 1 and S < Fraction(5*L, 3)
        # The stronger sufficient size condition implies the local premise.
        m = 15*L+24
        assert m >= 9*S+24
        time_budgets.append({'P': P, 'last_even_start': t, 'S_L': S})
    return {'interval_sizes': rows, 'time_budget_controls': time_budgets,
            'modulus_17_limiting_obstruction_caught': True,
            'all_qualifying_short_orbits_forced_to_hit_asserted': False}


def main():
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    local = extension_controls()
    invalid = invalid_residue_witness()
    limiting = limiting_controls()
    clearance = clearance_controls()
    sizes = size_and_obstruction_controls()
    sources = (NOTE, SCRIPT, BASELINE,
               'docs/odd-pulse-critical-root-cocycle.md',
               'docs/odd-pulse-lifted-memory.md',
               'docs/odd-pulse-robust-interval-union.md',
               'docs/odd-pulse-robust-interval-union-review.md',
               'docs/odd-pulse-conductor-refinement.md',
               'docs/odd-pulse-short-orbit-cover-attempt.md',
               'docs/odd-pulse-short-orbit-symbolic-obstructions.md',
               'lychrelf/odd_pulse_root_window.py',
               'scripts/validate_odd_single_critical_depth.py')
    report = {
        'status': 'short_memory_clearance_and_four_column_extension_verified',
        'baseline_sha256': BASELINE_SHA,
        'four_column_extension': local,
        'invalid_seed_residue_witness': invalid,
        'limiting_fatal_word_controls': limiting,
        'clearance_transfer_controls': clearance,
        'size_and_obstruction_controls': sizes,
        'all_prior_boundary_histories_allowed': True,
        'new_general_clearance_lemma_proved': True,
        'memory_budget_proportional_to_elapsed_phase': True,
        'uniform_short_orbit_extinction_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'historical_suites_or_scans_rerun': False,
        'new_bounded_raw_controls_performed': True,
        'independent_review_of_new_results_recorded': False,
        'source_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
    }
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'],
                      'extension': local['summary'], 'clearance': clearance['summary'],
                      'limiting_cylinders': len(limiting['cylinders'])}))


if __name__ == '__main__':
    main()
