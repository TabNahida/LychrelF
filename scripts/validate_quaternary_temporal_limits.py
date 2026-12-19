#!/usr/bin/env python3
"""Rebuild temporal-limit premises without importing producer arithmetic."""
from collections import deque
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKPOINT = 'results/rigidity_checkpoint_verification.json'
CHECKPOINT_SHA = '7b7c56b30e906365ada7fe64fa5b09a3396b37a4327a355915a6d30965230273'
SOURCES = {
    'lychrelf/quaternary_temporal_limits.py',
    'scripts/certify_quaternary_temporal_limits.py',
    'scripts/validate_quaternary_temporal_limits.py',
    'tests/test_quaternary_temporal_limits.py',
    'docs/quaternary-temporal-limits.md',
    'docs/quaternary-auxiliary-embedding-obstruction.md',
    'docs/quaternary-auxiliary-normalization.md',
}
CLASSES = {
    'R': ((1, 0, 0, 0, 0), (1, 0, 0, 1, 1)),
    'T': ((1, 0, 0, 0, 3),),
    'B': ((0, 1, 1, 0, 0), (0, 1, 1, 1, 1)),
    'E': ((0, 0, 1, 0, 1), (0, 0, 1, 1, 2)),
    'F': ((0, 1, 1, 0, 3),),
}


@lru_cache(None)
def direct_edges(state, symbol):
    c, d, e, f, pending = state
    cc, low_first = divmod(symbol+c, 4)
    edges = []
    for dd in (0, 1):
        high_first = symbol+dd-4*d
        if not 0 <= high_first < 4:
            continue
        ee, low = divmod(low_first+high_first+e, 4)
        for ff in (0, 1):
            high = low_first+high_first+ff-4*f
            if 0 <= high < 4:
                edges.append((low+pending, (cc, dd, ee, ff, high)))
    return tuple(edges)


def preserve(record):
    count = 0
    for key, value in record.items():
        if key == 'overview_documents_sha256':
            assert set(value) == {'README.md', 'docs/experiments.md'}
            continue
        if key.endswith('sha256') and isinstance(value, dict):
            for name, expected in value.items():
                assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
                count += 1
        elif key.endswith('_sha256') and isinstance(value, str):
            assert isinstance(record.get(key[:-7]), str)
            assert sha256((ROOT/record[key[:-7]]).read_bytes()).hexdigest() == value
            count += 1
        elif isinstance(value, dict):
            count += preserve(value)
    return count


def verify_local(rows):
    assert len(rows) == len(CLASSES)
    by_name, count = {}, 0
    for row, (name, states) in zip(rows, CLASSES.items()):
        assert row['name'] == name and row['states'] == [list(q) for q in states]
        expected = sorted((q, s, t, target) for q in states for s in range(7)
                          for t, target in direct_edges(q, s))
        actual = [(tuple(q), s, t, tuple(target)) for q, s, t, target in row['complete_edges']]
        assert actual == expected
        relation = sorted({(s, t) for _, s, t, _ in expected})
        assert row['symbol_edges'] == [list(edge) for edge in relation]
        ranks = row['strict_symbol_ranks']
        assert len(ranks) == 7 and all(type(r) is int and r >= 0 for r in ranks)
        for s in range(7):
            assert ranks[s] == max([0]+[ranks[t]+1 for u, t in relation if u == s and t != s])
        reach = []
        for source in range(7):
            seen = {t for s, t in relation if s == source}
            queue = list(seen)
            for vertex in queue:
                for s, t in relation:
                    if s == vertex and t not in seen:
                        queue.append(t)
                        seen.add(t)
            reach.append(seen)
        assert not any(s != t and t in reach[s] and s in reach[t] for s in range(7) for t in range(7))
        assert row['loop_symbols'] == [s for s in range(7) if s in reach[s]]
        by_name[name] = row
        count += len(expected)
    assert count == 56
    return by_name


def verify_class_graph(data, by_name):
    expected = [('R', 1, 'B'), ('R', 2, 'E'), ('R', 3, 'T'),
                ('E', 1, 'F'), ('F', 3, 'F'), ('F', 4, 'R')]
    assert data['all_loop_class_transitions'] == [list(row) for row in expected]
    for source, symbol, target in expected:
        inward = {tuple(q) for _, s, t, q in by_name[source]['complete_edges'] if s == t == symbol}
        assert inward == set(CLASSES[target])
    live = set(CLASSES)
    while True:
        following = {source for source, _, target in expected if source in live and target in live}
        if following == live:
            break
        live = following
    assert live == {'R', 'E', 'F'}
    reduced = [list(row) for row in expected if row[0] in live and row[2] in live]
    assert data['live_limit_class_transitions'] == reduced
    assert data['forbidden_limit_pair'] == [4, 4]
    assert not any(s == t == 4 and middle == middle2
                   for source, s, middle in reduced for middle2, t, target in reduced)


def source_order_rank(size, edges):
    """Independent forward topological longest path, ignoring self-loops."""
    out, indegree = [[] for _ in range(size)], [0]*size
    for source, target in edges:
        if source != target:
            out[source].append(target)
            indegree[target] += 1
    queue = deque(i for i, degree in enumerate(indegree) if degree == 0)
    longest, count = [0]*size, 0
    while queue:
        source = queue.popleft()
        count += 1
        for target in out[source]:
            longest[target] = max(longest[target], longest[source]+1)
            indegree[target] -= 1
            if indegree[target] == 0:
                queue.append(target)
    assert count == size
    return max(longest)


def verify_controls(rows):
    assert len(rows) == 5
    paths = {(q, 0, 0) for q in CLASSES['R']}
    totals = {'prefix_relations': 0, 'vertices': 0, 'edges': 0}
    for radius, row in enumerate(rows, 1):
        paths = {(target, 7*source+s, 7*output+t) for q, source, output in paths
                 for s in range(7) for t, target in direct_edges(q, s)}
        edges = sorted({(s, t) for _, s, t in paths})
        assert row == {'radius': radius, 'vertices': 7**radius,
                       'distinct_terminal_paths': len(paths), 'edges': len(edges),
                       'self_loop_words': sorted(s for s, t in edges if s == t),
                       'maximum_strict_rank': source_order_rank(7**radius, edges),
                       'edges_digest': sha256(json.dumps(edges, separators=(',', ':')).encode()).hexdigest()}
        totals['prefix_relations'] += 1
        totals['vertices'] += 7**radius
        totals['edges'] += len(edges)
    return totals


def verify_claims(data):
    for key in ('every_infinite_P_orbit_has_coordinatewise_stationary_limit',
                'aperiodic_temporal_orbits_covered',
                'bounded_heads_excluded_for_all_infinite_complementary_Q_orbits',
                'infinitely_many_unbounded_embedding_times_already_excluded'):
        assert data[key] is True
    for key in ('uniform_global_stabilization_time_asserted',
                'every_admissible_ray_realized_by_a_finite_seed_asserted',
                'unbounded_head_lengths_excluded',
                'ordinary_lychrel_existence_or_nonexistence_asserted',
                'infinite_finite_P_seed_existence_asserted',
                'finite_prefix_controls_used_as_unbounded_proof'):
        assert data[key] is False
    assert data['embedding_parameters'] == {
        'maximum_head_pairs': 'L', 'fixed_pair_positions': ['L', 'L+1'],
        'sufficient_four_block_length': 'L+2', 'P_times_required_unbounded': True,
        'Q_indices_required_unbounded': True}


def validate(data, hashes=True):
    assert data['schema'] == 'quaternary-temporal-limits-v1' and data['base'] == 4 and data['map'] == 'P'
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1248
    assert set(data['source_hashes']) == SOURCES
    if hashes:
        for name, expected in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    verify_claims(data)
    by_name = verify_local(data['local_classes'])
    verify_class_graph(data, by_name)
    controls = verify_controls(data['finite_prefix_controls'])
    return {'status': 'quaternary_temporal_limits_independently_verified',
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 1248, 'imports_producer_arithmetic': False,
            'complete_local_edges': 56, 'classes': 5, 'live_limit_classes': 3,
            'finite_prefix_controls': controls,
            'all_depth_temporal_induction_is_written_proof': True,
            'every_infinite_P_orbit_has_coordinatewise_stationary_limit': True,
            'bounded_heads_excluded_for_all_infinite_complementary_Q_orbits': True,
            'ordinary_lychrel_existence_or_nonexistence_asserted': False,
            'unbounded_head_lengths_excluded': False}


def main():
    name = 'results/quaternary_temporal_limits_certificate.json.gz'
    data = json.loads(gzip.decompress((ROOT/name).read_bytes()))
    result = validate(data)
    result.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/quaternary_temporal_limits_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
