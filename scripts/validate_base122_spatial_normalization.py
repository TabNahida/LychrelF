"""Independent raw-column quotient and complete selected-period reconstruction."""
from collections import Counter, defaultdict
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_base122_carry_normal_form import raw_columns, bits
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/threshold_checkpoint_verification.json'
CHECKPOINT_SHA = '333022587057aa022c5bda66d4a7a4e6668c5b26d3651663d0ae5a085c385dda'
CERTIFICATE = 'results/base122_spatial_normalization_certificate.json.gz'
REPORT = 'results/base122_spatial_normalization_validation.json'
BOUND_FILES = {
    CHECKPOINT, 'lychrelf/base122_spatial_normalization.py',
    'scripts/certify_base122_spatial_normalization.py',
    'scripts/validate_base122_spatial_normalization.py',
    'tests/test_base122_spatial_normalization.py',
    'docs/base122-spatial-normalization.md',
    'scripts/validate_base122_carry_normal_form.py',
    'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py',
    'docs/base122-carry-normal-form.md',
    'docs/base122-periodic-interfaces.md',
    'docs/base122-padding-rank.md',
    'lychrelf/base122_periodic_interfaces.py',
    'results/base122_periodic_interfaces_graphs.bin.gz',
    'results/base122_periodic_interfaces_certificate.json.gz',
    'results/base122_periodic_interfaces_validation.json',
    'results/base122_carry_normal_form_certificate.json.gz',
    'results/base122_carry_normal_form_validation.json',
}
PERIODS = list(range(1, 10)) + [11, 12]


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def normal(q):
    a, d, e, f, k = bits(q)
    return a+2*d+4*e+8*(k+e-f+1)


def allowed_terminal(q):
    e, r = q//4 % 2, q//8-1
    return {f for f in (0, 1) if 0 <= r-e+f <= 121}


@lru_cache(None)
def reconstructed_columns():
    fibers = defaultdict(set)
    deterministic = {}
    for source, x, target, y in raw_columns():
        a, d, e, f, k = bits(source)
        A, D, E, F, K = bits(target)
        r, following = k+e-f, K+E-F
        difference = E-f
        assert difference == (1 if following == 122 else -1 if following == -1 else 0)
        swapped = 122 if following == -1 else -1 if following == 122 else following
        assert y == 242-r-swapped
        q, q2 = normal(source), normal(target)
        key = (q, x, y)
        assert deterministic.setdefault(key, (q2, f)) == (q2, f)
        fibers[q, x, q2, y, f].add(F)
    histogram = Counter()
    for row, terminal in fibers.items():
        assert terminal == allowed_terminal(row[2])
        histogram[len(terminal)] += 1
    assert histogram == {1: 2928, 2: 235704}
    assert len({normal(q) for q in range(1952)}) == 984
    return tuple(sorted(fibers))


def least_rotation(word):
    candidates = [(tuple(word[j:])+tuple(word[:j]), j) for j in range(len(word))]
    return min(candidates)


@lru_cache(None)
def table():
    result = defaultdict(list)
    for q, x, target, y, f in reconstructed_columns():
        result[q, x].append((y, target))
    return result


def outgoing(q):
    answer = set()
    for initial in range(242, -1, -1):
        candidates = [(initial, (), ())]
        for state in q:
            following = []
            for x, targets, symbols in candidates:
                for y, target in table().get((state, x), ()):
                    following.append((y, targets+(target,), symbols+(x,)))
            candidates = following
            if not candidates:
                break
        for y, targets, symbols in candidates:
            if y == initial:
                target, rotation = least_rotation(targets)
                answer.add((target, symbols, rotation))
    return answer


@lru_cache(None)
def reconstructed_graph(period):
    root = (83,)*period
    todo, visited, relation = [root], {root}, set()
    while todo:
        source = todo.pop()
        for target, word, rotation in outgoing(source):
            relation.add((source, target, word, rotation))
            if target not in visited:
                visited.add(target)
                todo.append(target)
        assert len(visited) < 100000, 'Completed-period checker exceeded its safety cap'
    vertices = sorted(visited)
    number = {q: i for i, q in enumerate(vertices)}
    edges = sorted((number[q], number[target], word, rotation)
                   for q, target, word, rotation in relation)
    return vertices, number[root], edges


def verify_graph(record):
    period = record['period']
    vertices, root, edges = reconstructed_graph(period)
    assert record['status'] == 'complete'
    assert list(map(tuple, record['vertices'])) == vertices
    assert record['root'] == root
    saved = [(a, b, tuple(word), rotation) for a, b, word, rotation in record['edges']]
    assert saved == edges
    ranks = record['ranks']
    assert len(ranks) == len(vertices) and all(isinstance(r, int) and r >= -1 for r in ranks)
    next_edges = defaultdict(list)
    for a, b, word, rotation in edges:
        next_edges[a].append((b, word, rotation))
    live = [i for i, r in enumerate(ranks) if r == -1]
    assert record['live_vertices'] == live and len(live) == 8 and root in live
    internal = [edge for edge in edges if ranks[edge[0]] == ranks[edge[1]] == -1]
    assert [(a, b, tuple(w), r) for a, b, w, r in record['live_edges']] == internal
    assert len(internal) == 8
    cycle, q = [], root
    for _ in range(8):
        choices = [edge for edge in internal if edge[0] == q]
        assert len(choices) == 1
        _, q, word, rotation = choices[0]
        assert len(set(word)) == 1 and rotation == 0
        cycle.append(word[0])
    assert q == root and cycle == [199, 109, 129, 116, 43, 133, 113, 126]
    for q, rank in enumerate(ranks):
        if rank >= 0:
            children = [ranks[target] for target, _, _ in next_edges[q]]
            assert all(value >= 0 for value in children)
            assert rank == (1+max(children) if children else 0)
    assert record['maximum_dead_rank'] == max(ranks)
    layer = {(root, (1 << period)-1)}
    layers = [sorted(layer)]
    for wanted in (199, 109, 129, 116):
        after = set()
        for q, mask in layer:
            for target, word, rotation in next_edges[q]:
                retained = [bool(mask & (1 << t)) and word[t] == wanted for t in range(period)]
                rotated = retained[rotation:]+retained[:rotation]
                new_mask = sum(1 << t for t, present in enumerate(rotated) if present)
                after.add((target, new_mask))
        layer = after
        layers.append(sorted(layer))
    assert [[list(pair) for pair in layer] for layer in layers] == record['complete_prefix_mask_layers']
    selected = sorted(q for q, mask in layer if mask == 0)
    assert record['rank_zero_selected_states'] == selected
    assert all(ranks[q] >= 0 for q in selected)
    maximum = max((ranks[q] for q in selected), default=-1)
    assert record['rank_zero_maximum_remaining_rank'] == maximum
    assert record['rank_zero_return_radius'] == max(4, 5+maximum)
    return {'period': period, 'vertices': len(vertices), 'edges': len(edges),
            'maximum_dead_rank': max(ranks), 'rank_zero_selected_states': len(selected),
            'rank_zero_maximum_remaining_rank': maximum,
            'rank_zero_return_radius': max(4, 5+maximum)}


def verify_old_projection(records):
    from lychrelf.base122_periodic_interfaces import decode
    graphs = decode(gzip.decompress((ROOT/'results/base122_periodic_interfaces_graphs.bin.gz').read_bytes()))
    result = []
    for (period, roots, states, edges), record in zip(graphs, records):
        projected = set()
        for packed, _ in states:
            rows = tuple(normal((packed >> (11*t)) & 2047) for t in range(period))
            projected.add(least_rotation(rows)[0])
        assert sorted(projected) == list(map(tuple, record['vertices']))
        result.append([period, len(states), len(projected)])
    return result


def expected_scope():
    return {
        'schema': 'base122-spatial-normalization-v1', 'base': 122,
        'reduced_state': '(a,d,e,r=k+e-f)',
        'endpoint_involution': 'tau(-1)=122,tau(122)=-1,tau(r)=r otherwise',
        'paired_label_next_pending': 'r_next=tau(242-r-y)',
        'normalized_root': 83, 'normalized_legal_states': 984,
        'paired_label_deterministic': True,
        'source_f_determined_by_paired_label': True,
        'all_legal_terminal_F_lift': True,
        'nonempty_finite_paired_path_raw_lifts_at_most': 2,
        'infinite_paired_path_raw_lifts_exactly': 1,
        'spatial_quotient_valid_for_every_positive_temporal_period': True,
        'completed_periods': PERIODS,
        'classified_periods_not_contiguous': True,
        'all_period_periodic_limits_excluded': False,
        'period_ten_classified': False, 'all_width_termination_asserted': False,
        'finite_center_acceptance_inferred': False,
        'ordinary_lychrel_existence_asserted': False,
        'periodic_limit_exclusion_for_every_finite_seed': True,
        'periodic_limit_scope': PERIODS,
        'rank_zero_return_requires_exact_image_language_L': True,
        'finite_return_source_width_at_least_twice_radius': True,
        'arbitrary_rank_return_radius': '4*(r+1)+D_p+1',
        'stationary_spatial_word': [199,109,129,116,43,133,113,126],
    }


def verify_scope(data):
    def same(actual, expected):
        if type(actual) is not type(expected):
            return False
        if isinstance(expected, list):
            return len(actual) == len(expected) and all(same(a, b) for a, b in zip(actual, expected))
        return actual == expected
    for key, value in expected_scope().items():
        assert same(data[key], value), key


def verify(data, bindings=True):
    verify_scope(data)
    if bindings:
        assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
        assert digest(CHECKPOINT) == CHECKPOINT_SHA
        assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3606
        assert data['preserved_non_overview_bindings'] == 3606
        assert data['source_hashes'] == {name: digest(name) for name in sorted(BOUND_FILES)}
    assert tuple(map(tuple, data['complete_reduced_columns'])) == reconstructed_columns()
    assert data['terminal_lift_counts'] == {'1': 2928, '2': 235704}
    assert [r['period'] for r in data['graphs']] == PERIODS
    records = [verify_graph(record) for record in data['graphs']]
    assert data['old_graph_projection'] == verify_old_projection(data['graphs'])
    scout = data['capped_scout']
    assert scout == {'period': 10, 'status': 'cap', 'cap': 100000,
                     'discovered_vertices': 100025, 'processed_vertices': 95409,
                     'processed_edges': 103527}
    assert isinstance(scout['processed_edges'], int) and scout['processed_edges'] > 0
    return records


def main():
    data = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    records = verify(data)
    report = dict(expected_scope())
    report.update({'verified': True,
              'status': 'base122_spatial_normalization_independently_verified',
              'certificate': CERTIFICATE, 'checkpoint': CHECKPOINT,
              'imports_new_producer_arithmetic': False,
              'certificate_sha256': digest(CERTIFICATE),
              'checkpoint_sha256': CHECKPOINT_SHA, 'preserved_non_overview_bindings': 3606,
              'raw_columns_checked': len(raw_columns()),
              'reduced_columns_checked': len(reconstructed_columns()),
              'complete_graphs': records, 'completed_periods': PERIODS,
              'period_ten_classified': False,
              'spatial_quotient_valid_for_every_positive_temporal_period': True,
              'finite_center_acceptance_inferred': False,
              'all_width_termination_asserted': False,
              'ordinary_lychrel_existence_asserted': False})
    verify_scope(report)
    (ROOT/REPORT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n')
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
