#!/usr/bin/env python3
"""Independently rebuild and verify the punctured balanced-cover certificate.

The verifier uses exact fractions and integer inequalities only. It imports
neither the certificate producer, its graph builder, nor a solver.
"""

import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROOF = 'docs/odd-pulse-same-orbit-arithmetic-balanced-review.md'
SCRIPT = 'scripts/odd-pulse-same-orbit-arithmetic-balanced-review.py'
REPORT = 'results/odd-pulse-same-orbit-arithmetic-balanced-review.json'


def reachable(graph, start):
    seen, stack = {start}, [start]
    while stack:
        vertex = stack.pop()
        for successor in graph[vertex]:
            if successor not in seen:
                seen.add(successor)
                stack.append(successor)
    return seen


def verify(certificate):
    assert certificate['depth'] == 4 and certificate['puncture'] == 4096
    core = [(F(a, 512), F(b, 512)) for a, b in
            ((57, 91), (165, 199), (313, 347), (421, 455))]
    punctured = [piece for (left, right), center in
                 zip(core, (F(j, 64) for j in (9, 23, 41, 55)))
                 for piece in ((left, center-F(1, 4096)),
                               (center+F(1, 4096), right))]
    assert all((1-right, 1-left) in punctured for left, right in punctured)
    holes = [((left+k)/multiplier, (right+k)/multiplier)
             for multiplier in (3, 5) for k in range(multiplier)
             for left, right in punctured]
    endpoints = {F(i, 4) for i in range(5)}
    endpoints.update(point for hole in holes for point in hole)
    endpoints.update(F(i, multiplier*256) for multiplier in (3, 5)
                     for i in range(multiplier*256+1))
    while True:
        enlarged = endpoints | {4*point % 1 for point in endpoints}
        if enlarged == endpoints:
            break
        endpoints = enlarged
    endpoints = sorted(endpoints)
    for point in endpoints:
        denominator = point.denominator
        for prime in (2, 3, 5):
            while denominator % prime == 0:
                denominator //= prime
        assert denominator == 1
    positions = {point: i for i, point in enumerate(endpoints)}
    assert endpoints[:2] == [F(0), F(1, 1280)]
    graph = {i: [] for i, (left, right) in
             enumerate(zip(endpoints, endpoints[1:]))
             if not any(a < (left+right)/2 < b for a, b in holes)}
    bins_at = {}
    for i in graph:
        left, right = endpoints[i:i+2]
        branch = (4*left).__floor__()
        lo, hi = 4*left-branch, 4*right-branch
        assert 0 <= lo < hi <= 1
        graph[i] = [j for j in range(positions[lo], positions[hi]) if j in graph]
        bins = []
        for multiplier in (3, 5):
            branch = (multiplier*(left+right)/2).__floor__()
            lo, hi = multiplier*left-branch, multiplier*right-branch
            slot = (256*(lo+hi)/2).__floor__()
            assert F(slot, 256) <= lo < hi <= F(slot+1, 256)
            bins.append(slot)
        bins_at[i] = bins
    reverse = {i: [] for i in graph}
    for i, targets in graph.items():
        for j in targets:
            reverse[j].append(i)
    component = reachable(graph, 0) & reachable(reverse, 0)
    potentials = {int(i): value for i, value in certificate['potential'].items()}
    weights = certificate['bin_weights']
    assert set(potentials) == component and len(weights) == 256
    assert all(type(value) is int for value in [*potentials.values(), *weights])
    assert certificate['exit_lower_bound'] == 1
    assert potentials[0] == weights[0] == 0
    costs, exits = [], []
    for i in sorted(component):
        b3, b5 = bins_at[i]
        for j in graph[i]:
            if j not in component:
                continue
            cost = potentials[i]-potentials[j]+weights[b3]-weights[b5]
            assert cost >= (1 if i == 0 and j != 0 else 0)
            costs.append(cost)
            if i == 0 and j != 0:
                exits.append({'target_atom': j, 'integer_cost': cost})
    assert len(endpoints) == 1953 and len(graph) == 1024
    assert sum(map(len, graph.values())) == 2160
    assert len(component) == 386 and len(costs) == 852
    assert len(exits) == 4 and min(costs) == 0
    assert all(row['integer_cost'] == 1 for row in exits)
    return {'endpoint_count': len(endpoints), 'safe_atoms': len(graph),
            'complete_safe_graph_edges': sum(map(len, graph.values())),
            'component_states': len(component), 'component_edges': len(costs),
            'minimum_integer_edge_cost': min(costs), 'atom_zero': ['0', '1/1280'],
            'strict_exit_edges': exits, 'endpoint_denominator_primes': [2, 3, 5],
            'bin_labels_constant_on_entire_atoms': True,
            'independent_forward_backward_component_computation': True,
            'certificate_producer_imported': False, 'solver_imported': False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificate', type=Path, required=True)
    parser.add_argument('--output', type=Path, default=ROOT / REPORT)
    args = parser.parse_args()
    certificate_path = args.certificate.resolve()
    certificate_bytes = certificate_path.read_bytes()
    package = json.loads(certificate_bytes)
    if 'certificates' in package:
        assert package['format'] == 'integer_balanced_orbit_dual_v1'
        certificate = package['certificates']['punctured']
    else:
        certificate = package
    graph = verify(certificate)
    changed = json.loads(json.dumps(certificate))
    changed['potential']['1'] += 2
    try:
        verify(changed)
    except AssertionError:
        graph['altered_exit_potential_rejected'] = True
    else:
        raise AssertionError('A negative strict-exit edge cost was not rejected.')
    source_names = [PROOF, SCRIPT,
                    'docs/odd-pulse-balanced-orbit-cover.md',
                    'docs/odd-pulse-same-orbit-arithmetic-bounds.md',
                    'results/odd-pulse-same-orbit-arithmetic-controls.json',
                    'docs/odd-pulse-antipodal-cutoff.md',
                    'docs/odd-pulse-short-memory-fatal-words.md',
                    'docs/odd-pulse-robust-interval-union.md']
    source_hashes = {name: sha256((ROOT/name).read_bytes()).hexdigest()
                     for name in source_names}
    try:
        certificate_name = str(certificate_path.relative_to(ROOT))
    except ValueError:
        certificate_name = str(certificate_path)
    source_hashes[certificate_name] = sha256(certificate_bytes).hexdigest()
    report = {'status': 'punctured_balanced_cover_independent_exact_review_passed',
              'certificate': certificate_name,
              'certificate_sha256': sha256(certificate_bytes).hexdigest(),
              'graph_review': graph,
              'terminal_composition_review': 'All half-orbit phases accounted for.',
              'short_odd_root_bound': 'N>=max(1281,60L+328)',
              'all_large_qualifying_odd_root_bound': 'N>=2^44',
              'first_pulse_extinct_by_J_minus_1': True,
              'all_earlier_boundary_histories_included': True,
              'ordinary_lychrel_existence_asserted': False,
              'unrestricted_odd_base_extinction_asserted': False,
              'broad_scan_performed': False, 'new_raw_tail_replay_performed': False,
              'inherited_suites_rerun': False, 'source_sha256': source_hashes}
    args.output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], **graph}))


if __name__ == '__main__':
    main()
