"""Reconstruct branch-zero columns and independently replay finite controls."""
from collections import defaultdict
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_base122_recurrent_centers import (
    columns, sink_pruning, cyclic_components, literal_step, freeze,
)
from scripts.validate_base122_center_images import I, walk, closes

CHECKPOINT = 'results/ancestry_checkpoint_verification.json'
CHECKPOINT_SHA = '0d8aa378323b3cd5f47762c8a2a0854c0653da2178a663cf9d7feb7c6ea40aed'
CERTIFICATE = 'results/base122_branch_runs_certificate.json.gz'
BOUND_FILES = {CHECKPOINT, 'docs/base122-branch-runs.md',
    'lychrelf/base122_branch_runs.py', 'scripts/certify_base122_branch_runs.py',
    'scripts/validate_base122_branch_runs.py', 'tests/test_base122_branch_runs.py',
    'lychrelf/base122_center_images.py', 'lychrelf/base122_recurrent_centers.py',
    'lychrelf/stationary_plateau_buffers.py',
    'scripts/validate_base122_recurrent_centers.py',
    'scripts/validate_base122_center_images.py',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py',
    'docs/base122-padding-rank.md', 'docs/base122-rank-zero.md',
    'results/base122_padding_rank_certificate.json.gz',
    'results/base122_padding_rank_validation.json',
    'results/base122_rank_zero_certificate.json.gz',
    'results/base122_rank_zero_validation.json'}


def verify_quotient(saved):
    arcs, live = {((), (), (1, 1, 0, 0, 9))}, {0: {()}}
    assert len(saved['layers']) == 2
    for depth, row in enumerate(saved['layers'], 1):
        generated = {(u+(s,), v+(t,), q1) for u, v, q in arcs
                     for s in range(243) for t, q1 in columns(q, s)}
        edges = {(u, v) for u, v, _ in generated}
        vertices = {u for edge in edges for u in edge}
        alive, _ = sink_pruning(vertices, edges)
        components = cyclic_components(vertices, edges)
        arcs = {(u, v, q) for u, v, q in generated if u in alive and v in alive}
        assert row['depth'] == depth
        assert freeze(row['generated_arcs']) == tuple(sorted(generated))
        assert freeze(row['cyclic_components']) == components
        assert freeze(row['live_vertices']) == tuple(sorted(alive))
        assert freeze(row['retained_arcs']) == tuple(sorted(arcs))
        live[depth] = alive
    assert live[1] == {(158,), (159,)} and live[2] == set()
    words = tuple(sorted(p+(s,) for depth in (1, 2) for p in live[depth-1]
                         for s in range(243) if p+(s,) not in live[depth]
                         and walk(I, p+(s,))))
    assert freeze(saved['words']) == words
    assert freeze(saved['source_image_frontiers']) == tuple(tuple(sorted(walk(I, w))) for w in words)
    index = {w: i for i, w in enumerate(words)}
    edges, endpoints = set(), []
    for i, word in enumerate(words):
        states = {((), (1, 1, 0, 0, 9))}
        for symbol in word:
            states = {(v+(t,), q1) for v, q in states for t, q1 in columns(q, symbol)}
        records = []
        for output, q in sorted(states):
            image = tuple(sorted(walk(I, output)))
            records.append((output, q, image))
            if image:
                failed = next(output[:k] for k in range(1, len(output)+1)
                              if output[:k] not in live[k])
                edges.add((i, index[failed]))
        endpoints.append(tuple(records))
    assert freeze(saved['complete_output_endpoints']) == tuple(endpoints)
    assert freeze(saved['edges']) == tuple(sorted(edges))
    remaining, ranks = sink_pruning(set(range(len(words))), edges)
    assert not remaining
    assert saved['ranks'] == [ranks[i] for i in range(len(words))]
    assert saved['maximum_run'] == max(ranks.values()) == 10
    assert len(words) == 370 and len(edges) == 492
    return {'vertices': len(words), 'edges': len(edges), 'maximum_run': 10}


def digits(state):
    value, width = state
    assert type(value) is int and type(width) is int and width >= 0 and 0 <= value < 122**width
    word = []
    for _ in range(width):
        value, digit = divmod(value, 122)
        word.append(digit)
    return word


def value(word):
    return [sum(d*122**i for i, d in enumerate(word)), len(word)]


def verify_trace(saved, source, first_branch, initial_run, lifetime, initial_rank):
    assert saved[0]['state'] == list(source)
    assert len(saved) == lifetime+1
    branches = []
    for i, row in enumerate(saved):
        word = digits(row['state'])
        pairs = tuple(word[j]+word[-1-j] for j in range(len(word)//2))
        middle = word[len(word)//2] if len(word) % 2 else None
        assert row['pairs'] == list(pairs) and row['middle'] == middle
        assert row['belongs_to_L'] is True
        assert any(closes(q, middle) for q in walk(I, pairs))
        following = literal_step(word)
        branch = None if following is None else int(literal_step(word, narrow=True) is not None)
        assert row['next_branch'] == branch
        if i+1 < len(saved):
            assert following is not None and value(following) == saved[i+1]['state']
            branches.append(branch)
        else:
            assert following is None
    assert branches[:initial_run] == [first_branch]*initial_run
    assert branches[initial_run] == 1-first_branch
    pairs = tuple(saved[0]['pairs'])
    rank = 0
    while pairs[:4] == (199, 109, 129, 116):
        pairs = tuple(242-s for s in pairs[4:])
        rank += 1
    assert rank == initial_rank


def check_scope(data):
    assert data['minimum_width_for_broad_only_bound'] == 4
    assert data['maximum_consecutive_broad_only_maps_on_L'] == 10
    assert data['maximum_consecutive_narrow_maps_on_L_rank_zero_width_at_least_eight'] == 26
    for field in ('narrow_bound_26_actual_sharpness_asserted',
                  'rank_zero_hypothesis_can_be_dropped', 'all_broad_orbits_terminate_asserted',
                  'ordinary_lychrel_existence_asserted'):
        assert data[field] is False


def validate(data):
    assert data['schema'] == 'base122-branch-runs-v1' and data['base'] == 122
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3292
    assert set(data['source_hashes']) == BOUND_FILES
    for name, expected in data['source_hashes'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    dependency = json.loads((ROOT/'results/base122_rank_zero_validation.json').read_text())
    assert dependency['status'] == 'base122_rank_zero_independently_verified'
    assert dependency['certificate_sha256'] == sha256((ROOT/dependency['certificate']).read_bytes()).hexdigest()
    dependency_certificate = json.loads(gzip.decompress((ROOT/dependency['certificate']).read_bytes()))
    for name, expected in dependency_certificate['source_hashes'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, ('rank-zero dependency', name)
    graph = dependency_certificate['refined_graph']
    bound = next(row for row in graph['branch_bounds'] if row['scope'] == 'all' and row['branch'] == 1)
    assert bound['maximum'] == 26 and bound['cyclic_components'] == []
    check_scope(data)
    counts = verify_quotient(data['broad_only_quotient'])
    verify_trace(data['sharp_broad_only_trace'], (69009787, 4), 0, 10, 28, 0)
    verify_trace(data['rank_zero_long_narrow_trace'], (467020636721267015351, 10), 1, 24, 70, 0)
    verify_trace(data['rank_one_counterexample_trace'], (467020636785735066895, 10), 1, 95, 150, 1)
    return {'status': 'base122_branch_runs_independently_verified',
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 3292, 'broad_only_quotient': counts,
            'literal_maps_replayed': 248, 'literal_states_replayed': 251,
            'sharp_broad_only_run': 10, 'rank_zero_narrow_witness_run': 24,
            'rank_one_narrow_counterexample_run': 95,
            'new_producer_arithmetic_imported': False,
            'all_broad_orbits_terminate_asserted': False,
            'ordinary_lychrel_existence_asserted': False}


if __name__ == '__main__':
    path = ROOT/CERTIFICATE
    report = validate(json.loads(gzip.decompress(path.read_bytes())))
    report.update(certificate=CERTIFICATE, certificate_sha256=sha256(path.read_bytes()).hexdigest())
    (ROOT/'results/base122_branch_runs_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))
