"""Reconstruct all periodic quotient bytes without importing producer arithmetic."""
from collections import deque
from functools import lru_cache
import gzip
from hashlib import sha256
import io
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/realization_checkpoint_verification.json'
CHECKPOINT_SHA = '2e2033642ad66f331ac90f3a52cf64696772d9a07ff640628d9373270e5234aa'
CERTIFICATE = 'results/base122_periodic_interfaces_certificate.json.gz'
GRAPH = 'results/base122_periodic_interfaces_graphs.bin.gz'
REPORT = 'results/base122_periodic_interfaces_validation.json'
BOUND_FILES = {
    CHECKPOINT, 'lychrelf/base122_periodic_interfaces.py',
    'scripts/certify_base122_periodic_interfaces.py',
    'scripts/validate_base122_periodic_interfaces.py',
    'scripts/base122_periodic_interfaces_graph.cpp',
    'scripts/base122_periodic_interfaces_check.cpp',
    'tests/test_base122_periodic_interfaces.py',
    'docs/base122-periodic-interfaces.md',
    'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py',
    *(f'lychrelf/{name}.py' for name in ('base122_padding_rank',
      'base122_recurrent_centers', 'base122_center_images')),
    *(f'scripts/validate_{name}.py' for name in ('base122_padding_rank',
      'base122_recurrent_centers', 'base122_center_images')),
    *(f'docs/{name}.md' for name in ('base122-padding-rank',
      'base122-recurrent-centers', 'base122-center-images')),
    *(f'results/{name}_{suffix}' for name in ('base122_padding_rank',
      'base122_recurrent_centers', 'base122_center_images')
      for suffix in ('certificate.json.gz', 'validation.json')),
}
LIVE = 2**32-1
P = (199, 109, 129, 116)
S = (199, 109, 129, 116, 43, 133, 113, 126)
COUNTS = ((16,16,0), (32,48,1), (112,144,3), (164,288,1),
          (37232,37424,29), (33352,34240,12), (20960,21824,8),
          (34396,37760,5), (179392,186368,7))
RADII = (4,4,4,4,30,13,9,6,8)
SELECTED = (0,0,0,0,568,2064,1088,4288,18048)
REMAINING = (-1,-1,-1,-1,25,8,4,1,3)


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def parse_graphs(raw):
    """Separate stream parser; reject truncation, bad counts and extra records."""
    stream = io.BytesIO(raw)
    graphs = []
    def take(size):
        part = stream.read(size)
        assert len(part) == size
        return part
    for expected_period in range(1, 10):
        assert take(8) == b'B122PI1\0'
        period, n, m, root_count = struct.unpack('<IIII', take(16))
        assert period == expected_period and root_count == 1 << period
        assert (n, m) == COUNTS[period-1][:2]
        roots = list(struct.unpack('<'+'I'*root_count, take(4*root_count)))
        states = []
        for _ in range(n):
            low, high, rank = struct.unpack('<QQI', take(20))
            states.append((low+(high << 64), rank))
        edges = []
        for _ in range(m):
            source, target, low, high, rotation = struct.unpack('<IIQQI', take(28))
            edges.append((source, target, low+(high << 64), rotation))
        graphs.append((period, roots, states, edges))
    assert stream.read() == b''
    return graphs


@lru_cache(None)
def independent_graph_bytes():
    """Fresh graph construction from independent Boolean raw columns."""
    parts = []
    with tempfile.TemporaryDirectory(prefix='base122-periodic-checker-') as folder:
        executable = Path(folder)/'check'
        subprocess.run(['g++', '-O3', '-std=c++17',
                        str(ROOT/'scripts/base122_periodic_interfaces_check.cpp'),
                        '-o', str(executable)], check=True)
        for period in range(1, 10):
            path = Path(folder)/f'{period}.bin'
            subprocess.run([str(executable), str(period), str(path)],
                           check=True, stdout=subprocess.PIPE, text=True)
            parts.append(path.read_bytes())
    return b''.join(parts)


def verify_graph_bytes(raw):
    assert raw == independent_graph_bytes(), 'complete independently reconstructed graph mismatch'


def unpack_rows(packed, period):
    assert 0 <= packed < 1 << (11*period)
    return tuple((packed >> (11*t)) & 2047 for t in range(period))


def pack_rows(rows):
    return sum(row << (11*t) for t, row in enumerate(rows))


def canonical(rows):
    return min((pack_rows(rows[r:]+rows[:r]), r) for r in range(len(rows)))


def check_graph(graph):
    period, roots, states, edges = graph
    n = len(states)
    assert (n, len(edges)) == COUNTS[period-1][:2]
    tuples = [q for q, _ in states]
    assert tuples == sorted(set(tuples))
    rows = [unpack_rows(q, period) for q in tuples]
    for q, row in zip(tuples, rows):
        assert all(0 <= value < 1952 for value in row)
        assert canonical(row)[0] == q
    lookup = {q: v for v, q in enumerate(tuples)}
    expected_roots = [lookup[canonical(tuple(171 if mask & (1 << t) else 147
                                            for t in range(period)))[0]]
                      for mask in range(1 << period)]
    assert roots == expected_roots
    assert edges == sorted(set(edges))
    outgoing = [[] for _ in states]
    for edge in edges:
        source, target, word, rotation = edge
        assert 0 <= source < n and 0 <= target < n and 0 <= rotation < period
        assert 0 <= word < 1 << (8*period)
        symbols = tuple((word >> (8*t)) & 255 for t in range(period))
        assert all(x <= 242 for x in symbols)
        target_rows = tuple(rows[target][(t-rotation) % period] for t in range(period))
        assert canonical(target_rows) == (tuples[target], rotation)
        for t, (q, next_q) in enumerate(zip(rows[source], target_rows)):
            a, d, e, f, pending = q&1, (q>>1)&1, (q>>2)&1, (q>>3)&1, q>>4
            A, D, E, F, high_saved = (next_q&1, (next_q>>1)&1,
                                      (next_q>>2)&1, (next_q>>3)&1, next_q>>4)
            x = symbols[t]
            first_low, first_high = x+a-122*A, x+D-122*d
            low = first_low+first_high+e-122*E
            high = first_low+first_high+F-122*f
            assert all(0 <= digit <= 121 for digit in (first_low, first_high, low, high))
            assert high == high_saved
            assert 242-low-pending == symbols[(t+1) % period]
        outgoing[source].append(edge)
    reached = set(roots)
    queue = deque(reached)
    while queue:
        for _, target, _, _ in outgoing[queue.popleft()]:
            if target not in reached:
                reached.add(target)
                queue.append(target)
    assert len(reached) == n
    ranks = [rank for _, rank in states]
    live = {v for v in range(n) if ranks[v] == LIVE}
    assert len(live) == 8
    for v in range(n):
        if v not in live:
            successors = [ranks[e[1]] for e in outgoing[v]]
            assert all(rank != LIVE for rank in successors)
            assert ranks[v] == max((rank+1 for rank in successors), default=0)
    assert max(rank for rank in ranks if rank != LIVE) == COUNTS[period-1][2]
    live_roots = [mask for mask, root in enumerate(roots) if root in live]
    assert live_roots == [(1 << period)-1]
    live_edges = [edge for edge in edges if edge[0] in live and edge[1] in live]
    assert len(live_edges) == 8
    cycle, vertex = [], roots[-1]
    for symbol in S:
        assert vertex not in cycle and len(set(rows[vertex])) == 1
        cycle.append(vertex)
        choices = [edge for edge in outgoing[vertex] if edge[1] in live]
        assert len(choices) == 1
        _, vertex, word, rotation = choices[0]
        assert word == sum(symbol << (8*t) for t in range(period))
        assert rotation == 0
    assert vertex == roots[-1] and set(cycle) == live
    return outgoing


def verify_record(saved, graph):
    period, roots, states, edges = graph
    outgoing = check_graph(graph)
    layer = {(root, (1 << period)-1) for root in roots}
    layers = [sorted(layer)]
    for depth in range(4):
        new = set()
        for source, mask in layer:
            for _, target, word, rotation in outgoing[source]:
                # Track each bit explicitly in the original source coordinates.
                kept = [t for t in range(period) if (mask >> t) & 1
                        and ((word >> (8*t)) & 255) == P[depth]]
                new_mask = sum(1 << ((t-rotation) % period) for t in kept)
                new.add((target, new_mask))
        layer = new
        layers.append(sorted(layer))
    selected = sorted(v for v, mask in layer if mask == 0)
    assert len(selected) == SELECTED[period-1]
    assert all(states[v][1] != LIVE for v in selected)
    maximum = max((states[v][1] for v in selected), default=-1)
    assert maximum == REMAINING[period-1]
    radius = max(4, 5+maximum)
    assert radius == RADII[period-1]
    expected = {'period': period, 'vertices': len(states), 'labelled_edges': len(edges),
                'root_count_with_multiplicity': len(roots),
                'live_vertices': [v for v, (_, rank) in enumerate(states) if rank == LIVE],
                'live_edges': [edge for edge in edges if states[edge[0]][1] == states[edge[1]][1] == LIVE],
                'live_root_branch_masks': [(1 << period)-1],
                'maximum_dead_rank': COUNTS[period-1][2],
                'complete_prefix_mask_layers': layers,
                'rank_zero_selected_states': selected,
                'rank_zero_maximum_remaining_rank': maximum,
                'rank_zero_return_radius': radius,
                'rank_zero_minimum_source_width': 2*radius}
    assert saved == json.loads(json.dumps(expected))
    return {key: saved[key] for key in ('period', 'vertices', 'labelled_edges',
            'maximum_dead_rank', 'rank_zero_maximum_remaining_rank',
            'rank_zero_return_radius', 'rank_zero_minimum_source_width')} | {
                'live_vertices': 8, 'live_edges': 8,
                'rank_zero_selected_states': len(selected),
                'depth_four_mask_configurations': len(layer)}


def check_scope(data):
    expected = {
        'schema': 'base122-periodic-interfaces-v1', 'base': 122,
        'completed_periods': list(range(1, 10)),
        'quotient_group': 'cyclic rotation of temporal phases',
        'all_exterior_branch_roots_included': True,
        'all_raw_columns_included': True,
        'image_language_filter_used_in_graph': False,
        'central_closure_used_in_graph': False,
        'rank_zero_return_requires_exact_image_language_L': True,
        'rank_zero_return_requires_padding_rank_zero': True,
        'finite_return_requires_all_p_maps_defined': True,
        'finite_return_source_width_at_least_twice_radius': True,
        'arbitrary_rank_return_requires_exact_image_language_L': True,
        'arbitrary_rank_return_radius': '4*(r+1)+D_p+1',
        'general_prefix_forcing_radius': 'h+D_p+1',
        'infinite_orbit_first_image_rank_bound': 'floor((initial_width+1)/8)',
        'periodic_limit_exclusion_for_every_finite_seed': True,
        'periodic_limit_definition': 'for every R, eventually all t have equal first R radial pairs at t and t+p',
        'uniform_stabilization_time_required': False,
        'period_above_nine_excluded': False, 'aperiodic_limits_excluded': False,
        'all_width_termination_asserted': False,
        'finite_center_acceptance_inferred': False,
        'bounds_claimed_sharp_for_actual_centers': False,
        'ordinary_lychrel_existence_asserted': False,
        'stationary_spatial_word': list(S)}
    for key, value in expected.items():
        assert data[key] == value and type(data[key]) is type(value), key
    metadata = {'records', 'checkpoint', 'checkpoint_sha256',
                'preserved_non_overview_bindings', 'graph_artifact',
                'graph_artifact_sha256', 'graph_uncompressed_digest', 'source_hashes'}
    assert set(data) == set(expected) | metadata


def check_bindings(data):
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == 3480
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3480
    assert set(data['source_hashes']) == BOUND_FILES
    for path, expected in data['source_hashes'].items():
        assert digest(path) == expected, path
    for name in ('base122_padding_rank', 'base122_recurrent_centers', 'base122_center_images'):
        certificate = f'results/{name}_certificate.json.gz'
        report = json.loads((ROOT/f'results/{name}_validation.json').read_text())
        assert report['status'] == name+'_independently_verified'
        assert report['certificate'] == certificate and report['certificate_sha256'] == digest(certificate)


def validate(data, bindings=True):
    check_scope(data)
    if bindings:
        check_bindings(data)
    assert data['graph_artifact'] == GRAPH
    assert data['graph_artifact_sha256'] == digest(GRAPH)
    raw = gzip.decompress((ROOT/GRAPH).read_bytes())
    assert data['graph_uncompressed_digest'] == {'algorithm': 'sha256', 'hex': sha256(raw).hexdigest()}
    verify_graph_bytes(raw)
    graphs = parse_graphs(raw)
    assert len(data['records']) == len(graphs) == 9
    records = [verify_record(saved, graph) for saved, graph in zip(data['records'], graphs)]
    return {'status': 'base122_periodic_interfaces_independently_verified',
            'certificate': CERTIFICATE, 'certificate_sha256': digest(CERTIFICATE),
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 3480,
            'graph_artifact': GRAPH, 'graph_artifact_sha256': digest(GRAPH),
            'complete_graph_bytes_independently_reconstructed': True,
            'imports_new_producer_arithmetic': False,
            'completed_periods': list(range(1, 10)), 'records': records,
            'rank_zero_return_radii': list(RADII),
            'maximum_dead_ranks': [row[2] for row in COUNTS],
            'total_quotient_vertices': sum(row[0] for row in COUNTS),
            'total_labelled_edges': sum(row[1] for row in COUNTS),
            'arbitrary_rank_return_radius': '4*(r+1)+D_p+1',
            'periodic_limit_exclusion_for_every_finite_seed': True,
            'period_above_nine_excluded': False,
            'all_width_termination_asserted': False,
            'ordinary_lychrel_existence_asserted': False}


def main():
    data = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    report = validate(data)
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
