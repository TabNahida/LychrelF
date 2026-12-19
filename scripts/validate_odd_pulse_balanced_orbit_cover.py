"""Check an integer dual certificate and its odd-base extinction composition.

Only Python integer and Fraction arithmetic is used. The discovery solver
is not imported, and no historical raw scan or test suite is run.
"""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/short_orbit_pulse_checkpoint_verification.json'
BASELINE_SHA = 'f29d549c844fd99ff49e829c715bba5ad60acd1ebf3360076b24649a3ec9061e'
NOTE = 'docs/odd-pulse-balanced-orbit-cover.md'
SCRIPT = 'scripts/validate_odd_pulse_balanced_orbit_cover.py'
CERTIFICATE = 'results/odd_pulse_balanced_orbit_cover_certificate.json'
REPORT = 'results/odd_pulse_balanced_orbit_cover.json'
CORE = ((57, 91), (165, 199), (313, 347), (421, 455))
CENTERS = (9, 23, 41, 55)


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def holes(puncture):
    intervals = [(Q(a, 512), Q(b, 512)) for a, b in CORE]
    if puncture is not None:
        assert puncture == 4096
        intervals = [piece for (a, b), numerator in zip(intervals, CENTERS)
                     for piece in ((a, Q(numerator, 64)-Q(1, puncture)),
                                   (Q(numerator, 64)+Q(1, puncture), b))]
    assert all(a < b for a, b in intervals)
    assert set(intervals) == {(1-b, 1-a) for a, b in intervals}
    return intervals


def reach(start, graph):
    seen, queue = {start}, [start]
    for source in queue:
        for target in graph[source]:
            if target not in seen:
                seen.add(target)
                queue.append(target)
    return seen


def build_graph(depth, puncture):
    assert depth == 4
    count = 4**depth
    pulled = [((a+k)/multiplier, (b+k)/multiplier)
              for multiplier in (3, 5) for k in range(multiplier)
              for a, b in holes(puncture)]
    endpoints = {Q(i, 4) for i in range(5)}
    endpoints |= {x for interval in pulled for x in interval}
    endpoints |= {Q(i, multiplier*count) for multiplier in (3, 5)
                  for i in range(multiplier*count+1)}
    queue = sorted(endpoints)
    for value in queue:
        following = 4*value % 1
        if following not in endpoints:
            endpoints.add(following)
            queue.append(following)
    endpoints = sorted(endpoints)
    assert endpoints[:2] == [Q(0), Q(1, 1280)]
    for value in endpoints:
        denominator = value.denominator
        for prime in (2, 3, 5):
            while denominator % prime == 0:
                denominator //= prime
        assert denominator == 1
    index = {value: i for i, value in enumerate(endpoints)}
    safe = {i for i in range(len(endpoints)-1)
            if all(not a < (endpoints[i]+endpoints[i+1])/2 < b
                   for a, b in pulled)}
    graph, bins = {}, {}
    for i in sorted(safe):
        lo, hi = endpoints[i:i+2]
        branch = int(4*lo)
        a, b = 4*lo-branch, 4*hi-branch
        assert 0 <= a < b <= 1 and a in index and b in index
        graph[i] = [j for j in range(index[a], index[b]) if j in safe]
        labels = []
        for multiplier in (3, 5):
            branch = int(multiplier*(lo+hi)/2)
            left, right = multiplier*lo-branch, multiplier*hi-branch
            label = int((left+right)*count/2)
            assert Q(label, count) <= left < right <= Q(label+1, count)
            labels.append(label)
        bins[i] = tuple(labels)
    reverse = {i: [] for i in graph}
    for i, targets in graph.items():
        for j in targets:
            reverse[j].append(i)
    component = reach(0, graph) & reach(0, reverse)
    restricted = {i: [j for j in graph[i] if j in component] for i in sorted(component)}
    return endpoints, graph, restricted, bins


def check_dual(data):
    assert data['depth'] == 4
    endpoints, full, graph, bins = build_graph(data['depth'], data['puncture'])
    potentials = {int(i): value for i, value in data['potential'].items()}
    weights = data['bin_weights']
    assert set(potentials) == set(graph) and len(weights) == 256
    assert all(type(x) is int for x in [*potentials.values(), *weights])
    assert data['exit_lower_bound'] == 1
    costs = {(i, j): potentials[i]-potentials[j]+weights[bins[i][0]]-weights[bins[i][1]]
             for i, targets in graph.items() for j in targets}
    assert min(costs.values()) >= 0
    exits = {j: costs[0, j] for j in graph[0] if j != 0}
    assert exits and min(exits.values()) >= 1
    assert graph[0][0] == 0
    return {
        'partition_endpoints': len(endpoints), 'safe_open_atoms': len(full),
        'full_graph_edges': sum(map(len, full.values())),
        'origin_component_vertices': len(graph), 'origin_component_edges': len(costs),
        'origin_nonself_exits': len(exits), 'minimum_exit_cost': min(exits.values()),
        'minimum_edge_cost': min(costs.values()),
        'maximum_absolute_potential': max(map(abs, potentials.values())),
        'maximum_absolute_bin_weight': max(map(abs, weights)),
        'first_open_atom': ['0', str(endpoints[1])],
        'all_endpoint_denominators_supported_on_2_3_5': True,
    }


def terminal_controls():
    rows = []
    for residue in (5, 21, 37, 53):
        coefficient = -3*pow(residue, -1, 64) % 64
        assert coefficient in (9, 25, 41, 57)
        center = Q(coefficient, 64)
        if coefficient in (9, 41):
            assert center in (Q(9, 64), Q(41, 64))
            assert Q(3, 64*1281) < Q(1, 4096)
            classification = 'inside_removed_terminal_neighborhood'
        else:
            assert all(not a <= center <= b for a, b in holes(None))
            assert all(not a <= center+Q(3, 64*1281) <= b for a, b in holes(None))
            classification = 'outside_core'
        rows.append({'N_mod_64': residue, 'terminal_coefficient': coefficient,
                     'classification': classification})
    possible = [a for a in range(9, 256, 16)
                if any(left <= Q(a, 256) <= right for left, right in holes(None))]
    assert possible == [41, 89, 169, 217]
    # The perturbation 3/(256N) cannot cross a core endpoint for N>1280.
    assert min(abs(Q(a, 256)-e) for a in range(9, 256, 16)
               for interval in holes(None) for e in interval) >= Q(1, 512)
    assert Q(3, 256*1281) < Q(1, 512)
    # At P-6, the following eight numerators /256 must be nonnegative.
    # Each is coefficient*N - 16*S - constant.
    margins = [(13, 161), (3, 15), (5, 137), (11, 39),
               (13, 33), (3, 143), (5, 9), (11, 167)]
    for coefficient, constant in margins:
        assert coefficient >= 3
        assert (coefficient-3)*1281+143-constant >= 0
    # N>=60L+328 and S<5L/3 ensure all inclusion and local conditions.
    comparisons = [(32, 328), (16, 252), (36, 105)]
    for multiplier, constant in comparisons:
        assert 60-multiplier*Q(5, 3) >= 0
        assert 328-constant >= 0
        assert (60-multiplier*Q(5, 3))+(328-constant) > 0
    assert 3*60-16*Q(5, 3) > 0 and 3*328-143 > 0
    # The two still later endpoints are near 1/4 and 9/16, outside the core.
    for denominator, coefficient in ((4, 1), (16, 9)):
        a = Q(coefficient, denominator)
        b = a+Q(3, denominator*1281)
        assert all(b < lo or a > hi for lo, hi in holes(None))
    assert (1-Q(60, 1024))*2**44 > 328
    return {'P_minus_4': rows, 'P_minus_6_core_coefficients': possible,
            'old_three_column_margin_pairs': [list(v) for v in margins],
            'short_orbit_sufficient_condition': 'N>1280 and N>=60L+328',
            'uniform_qualifying_cutoff_power_of_two': 44,
            'overlap_margin_at_uniform_cutoff': str((1-Q(60, 1024))*2**44-328)}


def selected_orbit_controls():
    rows = []
    region = holes(4096)
    for modulus in (6661, 8389, 9829, 11701, 20101):
        powers, value = [], 1
        while not powers or value != 1:
            powers.append(value)
            value = 4*value % modulus
            assert len(powers) <= modulus
        K = set(powers)
        assert 3*pow(5, -1, modulus) % modulus in K
        c3 = {3*x % modulus for x in K}
        assert c3 == {5*x % modulus for x in K}
        hits = [j for j, x in enumerate(powers)
                if any(a <= Q(3*x % modulus, modulus) <= b for a, b in region)]
        assert hits
        rows.append({'N': modulus, 'K_order': len(K), 'punctured_core_hits': len(hits),
                     'first_hit_index': hits[0], 'selected_arithmetic_control_only': True})
    # Same-orbit equality for an arbitrary translate is insufficient for the
    # origin-atom argument: this four-cycle has denominator 17 and omits 1/17.
    translated = [Q(x, 17) for x in (6, 7, 11, 10)]
    assert all(4*translated[i] % 1 == translated[(i+1) % 4] for i in range(4))
    assert {3*x % 1 for x in translated} == {5*x % 1 for x in translated}
    assert all(not any(a <= multiplier*x % 1 <= b for a, b in region)
               for x in translated for multiplier in (3, 5))
    assert Q(1, 17) not in translated
    return {'actual_critical_cosets': rows,
            'translated_avoiding_cycle': list(map(str, translated)),
            'arbitrary_starting_coset_coverage_asserted': False}


def main():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2156
    certificate = json.loads((ROOT/CERTIFICATE).read_text())
    assert certificate['format'] == 'integer_balanced_orbit_dual_v1'
    duals = {name: check_dual(data) for name, data in certificate['certificates'].items()}
    assert duals['unpunctured']['origin_component_edges'] == 558
    assert duals['punctured']['origin_component_edges'] == 852
    sources = [NOTE, SCRIPT, CERTIFICATE, BASELINE,
               'docs/odd-pulse-short-memory-fatal-words.md',
               'docs/odd-pulse-short-memory-fatal-words-review.md',
               'docs/odd-pulse-robust-interval-union.md',
               'docs/odd-pulse-antipodal-cutoff.md',
               'docs/odd-pulse-antipodal-cutoff-review.md',
               'docs/odd-pulse-root-arithmetic-cocycle.md',
               'docs/odd-two-critical-reset.md']
    report = {
        'status': 'balanced_orbit_integer_certificate_and_uniform_cutoff_verified',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'dual_certificates': duals, 'terminal_and_composition_controls': terminal_controls(),
        'selected_orbit_controls': selected_orbit_controls(),
        'full_orbit_theorem': 'For N>1280, gcd(N,30)=1, and 3K=5K with K=<4>, the scaled coset 3K meets the punctured core.',
        'short_orbit_extinction': 'Every qualifying odd-root N>1280 with N>=60L+328 is extinct by J-1.',
        'uniform_extinction': 'Every qualifying N>=2^44 is extinct by J-1, with either root parity.',
        'all_prior_boundary_histories_allowed': True,
        'third_reset_and_fourth_avoiding_exclusion_under_hypotheses': True,
        'integer_dual_rechecked_without_solver': True,
        'floating_point_arithmetic_used': False,
        'all_smaller_qualifying_moduli_checked': False,
        'earlier_root_window_unreachability_asserted': False,
        'unrestricted_auxiliary_termination_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'historical_suites_or_scans_rerun': False,
        'raw_pulse_replay_performed': False,
        'independent_review_of_this_package_recorded': False,
        'source_sha256': {name: digest(name) for name in sources},
    }
    assert preserve(baseline) == 2156
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], 'dual_edges_checked': 558+852,
                      'uniform_qualifying_cutoff': '2^44'}))


if __name__ == '__main__':
    main()
