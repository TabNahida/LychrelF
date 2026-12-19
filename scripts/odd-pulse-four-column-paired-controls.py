"""Exact F4-only paired controls and endpoint classification.

The prior three-column graph and archived suites are not executed.
Unbounded claims are proved in the companion English note.
"""

from collections import Counter, deque
from fractions import Fraction
from hashlib import sha256
from math import gcd
from pathlib import Path
import json


ROOT = Path(__file__).resolve().parents[1]
BASELINE = 'results/short_orbit_pulse_checkpoint_verification.json'
BASELINE_SHA = 'f29d549c844fd99ff49e829c715bba5ad60acd1ebf3360076b24649a3ec9061e'
NOTE = 'docs/odd-pulse-four-column-paired-endpoints.md'
SCRIPT = 'scripts/odd-pulse-four-column-paired-controls.py'
OUTPUT = 'results/odd-pulse-four-column-paired-controls.json'
ENDPOINTS = ((14, 23), (41, 50), (78, 87), (105, 114))
HOLE = tuple((Fraction(a, 128), Fraction(b, 128)) for a, b in ENDPOINTS)


def in_hole(point):
    return any(lo <= point <= hi for lo, hi in HOLE)


def graph_control():
    paired_holes = [((lo+k)/a, (hi+k)/a)
                    for a in (3, 5) for k in range(a) for lo, hi in HOLE]
    boundaries = {Fraction(j, 4) for j in range(5)} | {x for interval in paired_holes for x in interval}
    queue = sorted(boundaries)
    for point in queue:
        target = 4*point % 1
        if target not in boundaries:
            boundaries.add(target)
            queue.append(target)
    boundaries = sorted(boundaries)
    index = {point: i for i, point in enumerate(boundaries)}
    assert all(1920 % point.denominator == 0 for point in boundaries)
    safe = {i for i in range(len(boundaries)-1)
            if all(not lo < (boundaries[i]+boundaries[i+1])/2 < hi for lo, hi in paired_holes)}
    graph = {}
    for i in sorted(safe):
        digit = int(4*boundaries[i])
        lo, hi = 4*boundaries[i]-digit, 4*boundaries[i+1]-digit
        graph[i] = [j for j in range(index[lo], index[hi]) if j in safe]
    assert len(boundaries) == 139 and len(safe) == 66
    assert sum(map(len, graph.values())) == 116

    reachable = {}
    for start in sorted(safe):
        seen, queue = {start}, deque([start])
        while queue:
            source = queue.popleft()
            for target in graph[source]:
                if target not in seen:
                    seen.add(target)
                    queue.append(target)
        reachable[start] = seen
    remaining, cyclic = set(safe), []
    while remaining:
        start = min(remaining)
        component = {v for v in remaining if v in reachable[start] and start in reachable[v]}
        remaining -= component
        if len(component) > 1 or start in graph[start]:
            cyclic.append(sorted(component))
    cyclic.sort(key=lambda component: (-len(component), component))
    assert list(map(len, cyclic)) == [34, 2, 2]
    complement = {i: index[1-boundaries[i+1]] for i in safe}
    main = set(cyclic[0])
    assert all(complement[i] in main for i in main)
    cancellation_paths = {}
    for start in sorted(main):
        target_state = complement[start], 1, 4
        first = start, 0, 0
        distances, queue = {first: 0}, deque([first])
        while queue and target_state not in distances:
            source, parity, remainder = queue.popleft()
            next_remainder = (4*remainder+int(4*boundaries[source])) % 5
            for target in graph[source]:
                state = target, 1-parity, next_remainder
                if target in main and state not in distances:
                    distances[state] = distances[source, parity, remainder]+1
                    queue.append(state)
        assert target_state in distances and distances[target_state] % 2 == 1
        cancellation_paths[str(start)] = distances[target_state]

    expected_small = [((Fraction(3, 16), Fraction(1, 5)), (Fraction(51, 64), Fraction(4, 5))),
                      ((Fraction(1, 5), Fraction(13, 64)), (Fraction(4, 5), Fraction(13, 16)))]
    small = []
    for component, expected in zip(cyclic[1:], expected_small):
        assert tuple((boundaries[i], boundaries[i+1]) for i in component) == expected
        lower, upper = component
        assert [v for v in graph[lower] if v in component] == [upper]
        assert [v for v in graph[upper] if v in component] == [lower]
        assert int(4*boundaries[lower]) == 0 and int(4*boundaries[upper]) == 3
        assert 16*Fraction(1, 5)-3 == Fraction(1, 5)
        assert all(not lo < Fraction(1, 5) < hi for lo, hi in expected)
        small.append({'atoms': [[str(lo), str(hi)] for lo, hi in expected],
                      'two_step_slope': 16, 'two_step_constant': -3,
                      'unique_periodic_lower_point': '1/5', 'interior_periodic_point_exists': False})

    words = [('0001000', Fraction(13, 3277)),
             ('0000000000000000011211122', Fraction(183, 9007199254741))]
    word_controls = []
    for word, z in words:
        h = len(word)
        assert Fraction(int(word, 4)+1, 4**h+1) == z
        assert 4**h*z % 1 == 1-z
        atoms = []
        for j in range(2*h):
            point = 4**j*z % 1
            matches = [i for i in safe if boundaries[i] < point < boundaries[i+1]]
            assert len(matches) == 1
            atoms.append(matches[0])
            assert all(not in_hole(a*point % 1) for a in (3, 5))
            if j < h:
                assert int(4*point) == int(word[j])
        assert all(atoms[(j+1) % len(atoms)] in graph[source] for j, source in enumerate(atoms))
        word_controls.append({'word': word, 'z': str(z), 'half_period': h, 'atoms': atoms})
    modulus = 3277
    subgroup = {pow(4, j, modulus) for j in range(14)}
    group = {pow(-2, j, modulus) for j in range(28)}
    assert len(subgroup) == 14 and len(group) == 28 and modulus-1 in subgroup
    assert gcd(modulus, 15) == 1 and modulus % 16 == 13 and 5 not in group
    assert 3*pow(5, -1, modulus) % modulus not in subgroup
    return {'partition_endpoints': list(map(str, boundaries)),
            'safe_atoms': sorted(safe), 'edges': {str(i): targets for i, targets in graph.items()},
            'cyclic_components': cyclic, 'odd_cancellation_path_lengths': cancellation_paths,
            'endpoint_only_components': small, 'word_controls': word_controls,
            'all_endpoint_denominators_divide': 1920}


def dyadic_control():
    expected = (('1/4', '3/4'), ('1/16', '7/16'), ('17/64', '7/64'),
                ('17/256', '199/256'), ('17/1024', '711/1024'),
                ('3089/4096', '3783/4096'), ('3089/16384', '16071/16384'),
                ('3089/65536', '48839/65536'), ('68625/262144', '114375/262144'),
                ('68625/1048576', '114375/1048576'))
    strict_points, boundary_entries, rows = [], [], []
    for r in range(1, 11):
        values = tuple(Fraction(a*22875, 4**r) % 1 for a in (3, 5))
        assert values == tuple(map(Fraction, expected[r-1]))
        for a, point in zip((3, 5), values):
            if in_hole(point):
                assert (r, a, point) == (3, 5, Fraction(7, 64))
                boundary_entries.append({'r': r, 'a': a, 'point': str(point), 'error_direction': 'strictly below'})
            else:
                strict_points.append(point)
        rows.append({'r': r, 'a_3': str(values[0]), 'a_5': str(values[1])})
    margin = min(abs(x-e) for x in strict_points for interval in HOLE for e in interval)
    assert margin == Fraction(313, 1048576)
    assert Fraction(114375, 4*(4**25+1)) < Fraction(1, 2**35) < margin
    assert Fraction(114375, 4**11) < Fraction(3, 64)
    assert Fraction(17, 65536) > Fraction(1, 2**35)
    return {'rows': rows, 'strict_entries': 19, 'strict_entry_margin': str(margin),
            'boundary_entries_requiring_direction': boundary_entries}


def finite_intervals(modulus, budget):
    lower_corrections = (8*budget+82, 4*budget+63, 8*budget+18, 4*budget-1)
    upper_corrections = (-4*budget+1, -8*budget-18, -4*budget-63, -8*budget-82)
    result = [((a*modulus+c+127)//128, (b*modulus+d)//128)
              for (a, b), c, d in zip(ENDPOINTS, lower_corrections, upper_corrections)]
    m = (modulus-9)//4
    l = (7*m+budget-6+15)//16
    u = (23*m-budget-12)//32
    direct = sorted(((l+2, u+2), (l+2*m+6, u+2*m+6),
                     (modulus-u-2, modulus-l-2),
                     (modulus-u-2*m-6, modulus-l-2*m-6)))
    assert result == direct
    for (lo, hi), (a, b) in zip(result, ENDPOINTS):
        assert Fraction(a, 128) < Fraction(lo, modulus) <= Fraction(hi, modulus) < Fraction(b, 128)
    return result


def family_control(h):
    assert h % 25 == 0 and gcd(h//25, 30) == 1
    M = 4**h+1
    assert M % 125 == 0 and M % 625 != 0
    modulus = M//125
    m = (modulus-9)//4
    assert modulus % 16 == 5 and gcd(modulus, 30*183) == 1
    powers = [pow(4, j, modulus) for j in range(2*h)]
    subgroup = set(powers)
    group = {pow(-2, j, modulus) for j in range(4*h)}
    assert len(subgroup) == 2*h and len(group) == 4*h and pow(4, h, modulus) == modulus-1
    assert 5 not in group and 183 not in subgroup
    assert 3*pow(5, -1, modulus) % modulus not in subgroup
    cosets = [[a*183*power % modulus for power in powers] for a in (3, 5)]
    assert set(cosets[0]).isdisjoint(cosets[1])
    for a, values in zip((3, 5), cosets):
        assert len(set(values)) == 2*h
        for j, residue in enumerate(values):
            point = Fraction(residue, modulus)
            assert point.denominator == modulus and not in_hole(point)
            assert values[(j+h) % (2*h)] == modulus-residue
            if j < h:
                r = h-j
                assert point == Fraction(a*22875, 4**r) % 1-Fraction(a*22875, 4**r*M)
    assert all((5*x-3*y) % modulus == 0 for x, y in zip(*cosets))
    histograms = [Counter((64*x)//modulus for x in values) for values in cosets]
    assert histograms[0][3] == 2 and histograms[1][3] == 0
    defects = {str(i): histograms[0][i]-histograms[1][i]
               for i in range(64) if histograms[0][i] != histograms[1][i]}
    budgets = sorted({1, 4*h-19+4*((2*h-10)//3), m//16})
    finite = []
    for budget in budgets:
        assert m >= 9*budget+24
        intervals = finite_intervals(modulus, budget)
        assert all(not lo <= x <= hi for values in cosets for x in values for lo, hi in intervals)
        finite.append({'S': budget, 'intervals': intervals})
    return {'h': h, 'N': modulus, 'P': 2*h, 'L': 4*h,
            'coset_multipliers': [549, 915], 'coset_residues_checked': 4*h,
            'coset_phase_order_sha256': [sha256(json.dumps(values, separators=(',', ':')).encode()).hexdigest()
                                        for values in cosets],
            'finite_budgets_checked': finite, 'bin_3_counts': [2, 0],
            'all_64_bin_count_defects': defects,
            'positivity_verified': True, 'same_orbit_root_relation_verified': False,
            'same_orbit_root_relation_excluded': True, 'initial_183_absent_from_K': True}


def main():
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    graph = graph_control()
    table = dyadic_control()
    order_61 = {str(j): pow(4, j, 61) for j in (30, 15, 10, 6)}
    assert order_61 == {'30': 1, '15': 60, '10': 47, '6': 9}
    controls = [family_control(h) for h in (25, 175, 275)]
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    sources = (BASELINE, NOTE, SCRIPT, 'docs/odd-pulse-short-memory-fatal-words.md',
               'docs/odd-pulse-short-orbit-paired-avoidance.md')
    report = {
        'status': 'four_column_paired_endpoint_and_family_controls_passed',
        'baseline_sha256': BASELINE_SHA,
        'new_F4_open_atom_graph': graph, 'new_F4_dyadic_table': table,
        'order_61_certificate': order_61, 'selected_family_controls': controls,
        'unit_orbit_endpoint_exclusion_proved_in_note': True,
        'unbounded_F4_paired_avoidance_proved_in_note': True,
        'same_orbit_equality_imposed_on_pair_relaxation': False,
        'qualifying_extinction_counterexample_asserted': False,
        'actual_odd_root_extinction_proved': False,
        'old_graph_or_old_suites_rerun': False,
        'raw_pulse_scan_performed': False, 'broad_base_scan_performed': False,
        'source_sha256': {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources},
    }
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], 'new_F4_open_atoms': len(graph['safe_atoms']),
                      'new_F4_edges': sum(map(len, graph['edges'].values())),
                      'selected_family_members': len(controls),
                      'full_coset_residues_checked': sum(c['coset_residues_checked'] for c in controls)}))


if __name__ == '__main__':
    main()
