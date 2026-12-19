"""Exact controls for a finite paired graph and an unbounded avoiding family.

The graph omits partition endpoints. The family proof is in the companion
note; these selected controls do not search a range of bases or raw tails.
"""

from collections import deque
from fractions import Fraction
from hashlib import sha256
from math import gcd
from pathlib import Path
import json


ROOT = Path(__file__).resolve().parents[1]
BASELINE = 'results/conductor_pulse_checkpoint_verification.json'
BASELINE_SHA = '69ebc8ef9fbbc81bdea6cc2e8d95a8b7d7d2835eb2a73ff9a286c8b88e5c3bc6'
NOTE = 'docs/odd-pulse-short-orbit-paired-avoidance.md'
SCRIPT = 'scripts/odd-pulse-short-orbit-paired-controls.py'
OUTPUT = 'results/odd-pulse-short-orbit-paired-controls.json'
LIMITING_ENDPOINTS = ((113, 175), (337, 399), (625, 687), (849, 911))
INTERVALS = tuple((Fraction(a, 1024), Fraction(b, 1024)) for a, b in LIMITING_ENDPOINTS)


def closed_hole(value):
    return any(lo <= value <= hi for lo, hi in INTERVALS)


def strongly_connected_components(graph):
    indices, low, stack, on_stack, components = {}, {}, [], set(), []

    def visit(vertex):
        indices[vertex] = low[vertex] = len(indices)
        stack.append(vertex)
        on_stack.add(vertex)
        for target in graph[vertex]:
            if target not in indices:
                visit(target)
                low[vertex] = min(low[vertex], low[target])
            elif target in on_stack:
                low[vertex] = min(low[vertex], indices[target])
        if low[vertex] == indices[vertex]:
            component = []
            while True:
                target = stack.pop()
                on_stack.remove(target)
                component.append(target)
                if target == vertex:
                    break
            components.append(sorted(component))

    for vertex in sorted(graph):
        if vertex not in indices:
            visit(vertex)
    return components


def paired_graph_control():
    holes = [((lo+k)/a, (hi+k)/a)
             for a in (3, 5) for k in range(a) for lo, hi in INTERVALS]
    endpoints = {Fraction(j, 4) for j in range(5)} | {e for hole in holes for e in hole}
    queue = sorted(endpoints)
    for value in queue:
        following = (4*value) % 1
        if following not in endpoints:
            endpoints.add(following)
            queue.append(following)
    endpoints = sorted(endpoints)
    position = {value: i for i, value in enumerate(endpoints)}
    safe = {i for i in range(len(endpoints)-1)
            if all(not lo < (endpoints[i]+endpoints[i+1])/2 < hi for lo, hi in holes)}
    graph = {}
    for i in sorted(safe):
        digit = int(4*endpoints[i])
        lo, hi = 4*endpoints[i]-digit, 4*endpoints[i+1]-digit
        assert 0 <= lo < hi <= 1
        graph[i] = [j for j in range(position[lo], position[hi]) if j in safe]
    cyclic = [component for component in strongly_connected_components(graph)
              if len(component) > 1 or component[0] in graph[component[0]]]
    cyclic.sort(key=lambda component: (-len(component), component))
    assert len(endpoints) == 167 and len(safe) == 102
    assert sum(map(len, graph.values())) == 244
    assert list(map(len, cyclic)) == [70, 2, 2]
    main = set(cyclic[0])
    complement = {i: position[1-endpoints[i+1]] for i in safe}
    assert all(complement[i] in main for i in main)
    odd_paths = {}
    for start in sorted(main):
        queue = deque([(start, 0)])
        distance = {(start, 0): 0}
        while queue:
            source, parity = queue.popleft()
            for target in graph[source]:
                state = target, 1-parity
                if target in main and state not in distance:
                    distance[state] = distance[source, parity]+1
                    queue.append(state)
        length = distance[complement[start], 1]
        assert length % 2 == 1
        odd_paths[str(start)] = length

    word = '0000000000000000002112120'
    assert len(word) == 25 and int(word, 4)+1 == 9625
    z = Fraction(9625, 4**25+1)
    assert z == Fraction(77, 9007199254741)
    witness_atoms = []
    for j in range(26):
        point = (4**j*z) % 1
        atoms = [i for i in safe if endpoints[i] < point < endpoints[i+1]]
        assert len(atoms) == 1
        witness_atoms.append(atoms[0])
        if j < 25:
            assert int(4*point) == int(word[j])
    assert (4**25*z) % 1 == 1-z
    assert all(target in graph[source] for source, target in zip(witness_atoms, witness_atoms[1:]))
    assert witness_atoms[-1] == complement[witness_atoms[0]]
    first = Fraction(5125, 4**25+1)
    assert first == Fraction(1, 219687786701) and first.denominator % 16 == 13
    return {'partition_endpoints': list(map(str, endpoints)),
            'retained_open_atoms': sorted(safe),
            'edges': {str(i): targets for i, targets in graph.items()},
            'cyclic_components': cyclic,
            'main_component_odd_paths_to_complement': odd_paths,
            'witness_word': word, 'witness_atoms': witness_atoms,
            'endpoint_orbits_classified': False}


def dyadic_control():
    expected = (('3/4', '1/4'), ('11/16', '13/16'), ('11/64', '61/64'),
                ('203/256', '253/256'), ('203/1024', '1021/1024'),
                ('203/4096', '3069/4096'), ('12491/16384', '15357/16384'),
                ('28875/65536', '48125/65536'), ('28875/262144', '48125/262144'))
    rows = []
    points = []
    for r in range(1, 10):
        pair = tuple(Fraction(a*9625, 4**r) % 1 for a in (3, 5))
        assert pair == tuple(map(Fraction, expected[r-1]))
        assert all(not closed_hole(point) for point in pair)
        points.extend(pair)
        rows.append({'r': r, 'a_3_fractional_part': str(pair[0]),
                     'a_5_fractional_part': str(pair[1])})
    margin = min(abs(point-endpoint) for point in points for interval in INTERVALS for endpoint in interval)
    assert margin == Fraction(53, 262144)
    assert Fraction(48125, 4*(4**25+1)) < Fraction(1, 2**36) < margin
    assert Fraction(48125, 4**10) < Fraction(113, 1024)
    return {'rows': rows, 'minimum_closed_hole_margin': str(margin)}


def finite_intervals(modulus):
    corrections = ((647, -39), (551, -135), (135, -551), (39, -647))
    intervals = [((a*modulus+c+1023)//1024, (b*modulus+d)//1024)
                 for (a, b), (c, d) in zip(LIMITING_ENDPOINTS, corrections)]
    for (lo, hi), (a, b) in zip(intervals, LIMITING_ENDPOINTS):
        assert Fraction(a, 1024) < Fraction(lo, modulus) <= Fraction(hi, modulus) < Fraction(b, 1024)
    return intervals


def family_control(h):
    assert h % 25 == 0 and (h//25) % 2 == 1 and (h//25) % 5 != 0
    M = 4**h+1
    assert M % 125 == 0 and M % 625 != 0
    modulus = M//125
    assert modulus % 16 == 5 and gcd(modulus, 15*77) == 1
    m = (modulus-9)//4
    assert m % 4 == 3 and m >= 55
    powers = [pow(4, j, modulus) for j in range(2*h)]
    subgroup = set(powers)
    group = {pow(-2, j, modulus) for j in range(4*h)}
    assert len(subgroup) == 2*h and pow(4, h, modulus) == modulus-1
    assert len(group) == 4*h and pow(-2, 2*h, modulus) == modulus-1
    assert 5 not in group and 77 not in subgroup
    ratio = 3*pow(5, -1, modulus) % modulus
    assert ratio not in subgroup
    intervals = finite_intervals(modulus)
    cosets = [[a*77*power % modulus for power in powers] for a in (3, 5)]
    assert set(cosets[0]).isdisjoint(cosets[1])
    all_points = []
    for a, coset in zip((3, 5), cosets):
        assert len(set(coset)) == 2*h
        for j, residue in enumerate(coset):
            point = Fraction(residue, modulus)
            all_points.append(point)
            assert not closed_hole(point)
            assert all(not lo <= residue <= hi for lo, hi in intervals)
            assert coset[(j+h) % (2*h)] == modulus-residue
            if j < h:
                r = h-j
                dyadic = Fraction(a*9625, 4**r)
                error = Fraction(a*9625, 4**r*M)
                assert point == (dyadic % 1)-error
    assert all((5*x-3*y) % modulus == 0 for x, y in zip(*cosets))
    minimum_margin = min(abs(point-e) for point in all_points for interval in INTERVALS for e in interval)
    phase_index = h-5
    critical_hit = 3*4**phase_index
    assert 0 < critical_hit < modulus
    assert 1024*critical_hit == 375*modulus-3
    assert intervals[1][0] <= critical_hit <= intervals[1][1]
    assert 2+2*phase_index == 2*h-8
    memory_budget = 4*h-19+4*((2*h-10)//3)
    assert memory_budget < Fraction(20*h, 3)
    assert modulus > 2**h >= 1024*(h+1)
    assert m >= 9*memory_budget+24
    new_hit = 231*4**(h-9)
    assert 0 < new_hit < modulus
    assert 262144*new_hit == 28875*modulus-231
    assert 203*modulus >= 16384*memory_budget+168167
    assert 18229*modulus >= 8192*memory_budget-2279
    new_lower = (7*modulus+4*memory_budget+41+63)//64
    new_upper = (23*modulus-4*memory_budget+1)//128
    assert new_lower <= new_hit <= new_upper
    digests = [sha256(json.dumps(coset, separators=(',', ':')).encode()).hexdigest() for coset in cosets]
    return {'h': h, 'N': modulus, 'm': m, 'P': 2*h, 'L': 4*h,
            'avoiding_coset_multipliers': [231, 385],
            'coset_sha256_in_phase_order': digests,
            'coset_residues_checked': 4*h,
            'minimum_limiting_margin': str(minimum_margin),
            'positivity_5_absent_from_H': True,
            'root_ratio_absent_from_K': True,
            'initial_77_absent_from_K': True,
            'critical_hit': {'j': phase_index, 'relative_even_phase': 2*h-8, 'residue': critical_hit},
            'new_four_column_region_hit': {'coset_multiplier': 231, 'j': h-9,
                                          'relative_even_phase': 2*h-16, 'residue': new_hit,
                                          'memory_budget': memory_budget}}


def main():
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    graph = paired_graph_control()
    dyadic = dyadic_control()
    controls = [family_control(h) for h in (25, 75, 175)]
    gcds = [gcd(4**25+1, 3**25+sign*5**25) for sign in (-1, 1)]
    assert gcds == [1, 1]
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    sources = (BASELINE, NOTE, SCRIPT, 'docs/odd-pulse-robust-interval-union.md',
               'docs/odd-pulse-short-orbit-cover-attempt.md',
               'docs/odd-pulse-short-memory-fatal-words.md')
    report = {
        'status': 'paired_avoidance_graph_and_family_controls_passed',
        'baseline_sha256': BASELINE_SHA,
        'paired_open_atom_graph': graph,
        'dyadic_table': dyadic,
        'selected_family_controls': controls,
        'h_25_same_orbit_gcd_restrictions': gcds,
        'unbounded_pair_avoidance_and_membership_failures_proved_in_note': True,
        'same_orbit_condition_included_in_relaxation': False,
        'qualifying_extinction_counterexample_asserted': False,
        'uniform_odd_root_extinction_proved': False,
        'raw_pulse_replay_performed': False,
        'archived_suites_rerun': False,
        'broad_base_scan_performed': False,
        'source_sha256': {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources},
    }
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], 'open_atoms': len(graph['retained_open_atoms']),
                      'edges': sum(map(len, graph['edges'].values())),
                      'selected_family_members': len(controls),
                      'full_coset_residues_checked': sum(c['coset_residues_checked'] for c in controls)}))


if __name__ == '__main__':
    main()
