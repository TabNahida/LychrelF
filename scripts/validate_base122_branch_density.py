"""Independent edge potentials, spatial obstructions, and branch densities.

The new producer is never imported. Forward carries and inverse image
frontiers use the separately implemented frozen literal column engines.
"""
from collections import defaultdict
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_base122_ancestral_region import admissible, prune, tarjan
from scripts.validate_base122_recurrent_centers import ROOTS, freeze, output_paths
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/spatial_checkpoint_verification.json'
CHECKPOINT_SHA = '7f795005548805b0668efddf4977f02bd1b93d4664380b85ca289382b26c67d1'
CERTIFICATE = 'results/base122_branch_density_certificate.json.gz'
BOUND_FILES = {
    CHECKPOINT, 'lychrelf/base122_branch_density.py',
    'scripts/certify_base122_branch_density.py',
    'scripts/validate_base122_branch_density.py',
    'tests/test_base122_branch_density.py', 'docs/base122-branch-density.md',
    *(f'lychrelf/{name}.py' for name in
      ('base122_ancestral_region', 'base122_center_images', 'base122_image_depths',
       'base122_recurrent_centers', 'stationary_plateau_buffers')),
    *(f'scripts/validate_{name}.py' for name in
      ('base122_ancestral_region', 'base122_center_images', 'base122_image_depths',
       'base122_recurrent_centers', 'binary_guarded_returns', 'binary_flexible_returns')),
    *(f'docs/{name}.md' for name in
      ('base122-ancestral-region', 'base122-rank-zero', 'base122-center-images',
       'base122-image-depths', 'base122-padding-rank')),
    'results/base122_ancestral_region_certificate.json.gz',
    'results/base122_ancestral_region_validation.json',
}


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def read(name):
    raw = (ROOT/name).read_bytes()
    return json.loads(gzip.decompress(raw) if name.endswith('.gz') else raw)


def recurrent_graph():
    certificate = 'results/base122_ancestral_region_certificate.json.gz'
    report = read('results/base122_ancestral_region_validation.json')
    assert report['status'] == 'base122_ancestral_region_independently_verified'
    assert report['certificate'] == certificate
    assert report['certificate_sha256'] == digest(certificate)
    previous = read(certificate)
    for name, expected in previous['source_hashes'].items():
        assert digest(name) == expected, name
    graph = previous['adaptive_graph']
    stage = graph['stages'][-1]
    assert len(stage['analysis']['cyclic_components']) == 1
    indices = tuple(stage['analysis']['cyclic_components'][0])
    lookup = {v: i for i, v in enumerate(indices)}
    words = tuple(tuple(graph['words'][v]) for v in indices)
    edges = tuple(sorted((lookup[a], lookup[b], k) for a, b, k in stage['edges']
                         if a in lookup and b in lookup))
    assert len(words) == 16350 and len(edges) == 36924
    assert tarjan(len(words), ((a, b) for a, b, _ in edges)) == (tuple(range(len(words))),)
    return indices, words, edges


def verify_potential(record, size, edges):
    branch = record['counted_branch']
    assert type(branch) is int and branch in (0, 1)
    values = record['potential']
    assert len(values) == size and all(type(v) is int for v in values)
    span = max(values)-min(values)
    assert record['potential_span'] == span == (10 if branch == 1 else 7)
    tight = []
    for a, b, k in edges:
        slack = 8*int(k == branch)-1-values[b]+values[a]
        assert slack >= 0, (a, b, k, slack)
        if not slack:
            tight.append((a, b, k))
    assert freeze(record['tight_edges']) == tuple(tight)
    return tuple(tight)


def graph_analysis(size, edges):
    vertices = set(range(size))
    plain = {(a, b) for a, b, _ in edges}
    components = tarjan(size, plain)
    assert len(components) <= 1
    recurrent = set(components[0]) if components else set()
    outside = vertices-recurrent
    external_edges = {(a, b) for a, b in plain if a in outside and b in outside}
    remaining, forward_ranks = prune(outside, external_edges)
    assert not remaining
    remaining, backward_ranks = prune(outside, {(b, a) for a, b in external_edges})
    assert not remaining
    outgoing, incoming = defaultdict(set), defaultdict(set)
    for a, b in plain:
        outgoing[a].add(b)
        incoming[b].add(a)

    def distance_to_component(direction, order):
        answer = {i: 0 for i in recurrent}
        for v in sorted(outside, key=order.get):
            available = [answer[w] for w in direction[v] if w in answer]
            if available:
                answer[v] = 1+max(available)
        return answer

    entry = distance_to_component(outgoing, forward_ranks)
    departure = distance_to_component(incoming, backward_ranks)
    outside_ranks = forward_ranks | {i: 0 for i in recurrent}
    return {'cyclic_components': components,
            'outside_ranks': sorted(outside_ranks.items()),
            'entry_ranks': sorted(entry.items()), 'exit_ranks': sorted(departure.items()),
            'outside_maximum': max(outside_ranks.values(), default=0),
            'entry_maximum': max(entry.values(), default=0),
            'exit_maximum': max(departure.values(), default=0)}


def verify_analysis(saved, size, edges):
    expected = graph_analysis(size, edges)
    assert set(saved) == set(expected) | {'complete_tight_run_bound'}
    assert {k: v for k, v in saved.items() if k != 'complete_tight_run_bound'} == \
        json.loads(json.dumps(expected))
    return expected


def verify_lift(layer, heads, root_edges, root_lookup, depth):
    ancestry = 3 if depth == 3 else 1
    assert layer['pair_depth'] == depth and layer['ancestry_depth'] == ancestry
    words = tuple(sorted(word+(s,) for word in heads for s in range(243)
                         if admissible(word+(s,), ancestry)))
    assert freeze(layer['words']) == words
    assert all(len(word) == depth for word in words)
    lookup = {word: i for i, word in enumerate(words)}
    raw = tuple(sorted((i, k, output, state)
                       for i, word in enumerate(words) for k, root in enumerate(ROOTS)
                       for output, state in output_paths(word, root)[-1]))
    assert freeze(layer['complete_raw_endpoints']) == raw
    retained, edges = [], set()
    for index, (i, k, output, _) in enumerate(raw):
        if output not in lookup:
            continue
        head_edge = (root_lookup[words[i][:2]], root_lookup[output[:2]], k)
        if head_edge in root_edges:
            retained.append(index)
            edges.add((i, lookup[output], k))
    assert layer['retained_endpoint_indices'] == retained
    assert freeze(layer['edges']) == tuple(sorted(edges))
    summary = verify_analysis(layer['analysis'], len(words), edges)
    return words, summary, len(raw), len(retained)


def verify_records(records, words, edges):
    assert [r['counted_branch'] for r in records] == [1, 0]
    root_lookup = {word: i for i, word in enumerate(words)}
    reports = []
    for record in records:
        tight = verify_potential(record, len(words), edges)
        summary = verify_analysis(record['tight_analysis'], len(words), tight)
        assert len(summary['cyclic_components']) == 1
        component = set(summary['cyclic_components'][0])
        heads = {words[i] for i in component}
        assert all(len(w) == 2 for w in heads)
        root_edges = {(a, b, k) for a, b, k in tight if a in component and b in component}
        saved_summaries = [record['tight_analysis']]
        summaries = [summary]
        layer_report = []
        expected_layers = 4 if record['counted_branch'] == 1 else 1
        assert len(record['lifts']) == expected_layers
        for depth, layer in enumerate(record['lifts'], 3):
            lifted, summary, raw_count, retained_count = verify_lift(
                layer, heads, root_edges, root_lookup, depth)
            summaries.append(summary)
            saved_summaries.append(layer['analysis'])
            components = summary['cyclic_components']
            layer_report.append({'pair_depth': depth, 'vertices': len(lifted),
                                 'raw_endpoints': raw_count,
                                 'retained_endpoints': retained_count,
                                 'edges': len(layer['edges']),
                                 'recurrent_vertices': sum(map(len, components))})
            if components:
                assert depth < expected_layers+2
                heads = {lifted[i] for i in components[0]}
            else:
                assert depth == expected_layers+2
        assert not summaries[-1]['cyclic_components']
        bound = 0
        for computed, saved in zip(reversed(summaries), reversed(saved_summaries)):
            bound = max(computed['outside_maximum'],
                        computed['entry_maximum']+bound+computed['exit_maximum']) \
                if computed['cyclic_components'] else computed['outside_maximum']
            assert saved['complete_tight_run_bound'] == bound
        assert record['maximum_tight_run'] == bound == (84 if record['counted_branch'] == 1 else 26)
        reports.append({'counted_branch': record['counted_branch'],
                        'all_recurrent_edges_checked': len(edges),
                        'potential_span': record['potential_span'],
                        'tight_edges': len(tight), 'maximum_tight_run': bound,
                        'layers': layer_report})
    return reports


def check_scope(data):
    assert data['schema'] == 'base122-branch-density-v1' and data['base'] == 122
    for key, value in (('minimum_initial_width', 8), ('window_start_time', 25),
                       ('minimum_width_for_spatial_argument', 12)):
        assert type(data[key]) is int and data[key] == value
    for key in ('requires_exact_image_language_L', 'requires_rank_zero',
                'requires_all_window_vertices_in_recurrent_region',
                'requires_window_start_in_A3'):
        assert data[key] is True
    for key in ('bounds_claimed_sharp', 'finite_center_acceptance_inferred',
                'all_width_termination_asserted', 'ordinary_lychrel_existence_asserted'):
        assert data[key] is False
    assert data['lower_narrow_density'] == [43, 340]
    assert data['upper_narrow_density'] == [47, 54]
    assert data['lower_finite_window'] == '8*N1 >= T-10+floor(T/85)'
    assert data['upper_finite_window'] == '8*N1 <= 7*T+7-floor(T/27)'
    # Independent exact integer reduction of the limiting rational bounds.
    assert 43*8*85 == 340*86 and 47*8*27 == 54*(7*27-1)


def validate(data, bindings=True):
    if bindings:
        assert data['checkpoint'] == CHECKPOINT
        assert data['checkpoint_sha256'] == digest(CHECKPOINT) == CHECKPOINT_SHA
        assert data['preserved_non_overview_bindings'] == 3408
        assert preserve(read(CHECKPOINT)) == 3408
        assert set(data['source_hashes']) == BOUND_FILES
        for name, value in data['source_hashes'].items():
            assert digest(name) == value, name
    check_scope(data)
    indices, words, edges = recurrent_graph()
    assert freeze(data['frozen_recurrent_indices']) == indices
    reports = verify_records(data['records'], words, edges)
    return {'status': 'base122_branch_density_independently_verified',
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 3408,
            'recurrent_vertices': len(words), 'recurrent_edges': len(edges),
            'records': reports,
            'lower_narrow_density': [43, 340], 'upper_narrow_density': [47, 54],
            'maximum_spatial_pair_depth': 6,
            'new_producer_arithmetic_imported': False,
            'bounds_claimed_sharp': False,
            'finite_center_acceptance_inferred': False,
            'all_width_termination_asserted': False,
            'ordinary_lychrel_existence_asserted': False}


def main():
    data = read(CERTIFICATE)
    report = validate(data)
    report.update(certificate=CERTIFICATE, certificate_sha256=digest(CERTIFICATE))
    (ROOT/'results/base122_branch_density_validation.json').write_text(
        json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
