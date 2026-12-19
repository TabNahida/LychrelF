"""Independent Boolean-column, sink-pruning, and literal-digit verification.

No new producer module is imported. All prefix layers and quotient edges
are reconstructed, including terminal carry choices and literal failures.
"""
from collections import defaultdict, deque
from functools import lru_cache
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/boundary_checkpoint_verification.json'
CHECKPOINT_SHA = '3015e952fde13693880779869aa6381cdb5f0268879d6986c647f6eff1a4a2bf'
CERTIFICATE = 'results/base122_recurrent_centers_certificate.json.gz'
BOUND_FILES = {CHECKPOINT, 'docs/base122-recurrent-centers.md',
    'lychrelf/base122_recurrent_centers.py', 'scripts/certify_base122_recurrent_centers.py',
    'scripts/validate_base122_recurrent_centers.py', 'tests/test_base122_recurrent_centers.py',
    'lychrelf/stationary_plateau_buffers.py', 'docs/compatible-higher-periods.md',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py'}
P = (199, 109, 129, 116)
V = (199, 109, 129, 115)
Q0 = (1, 1, 0, 1, 10)
ROOTS = ((1, 1, 0, 0, 9), Q0)


def freeze(value):
    return tuple(map(freeze, value)) if isinstance(value, list) else value


@lru_cache(None)
def columns(state, symbol):
    a, d, e, f, pending = state
    answer = []
    for aa, dd, ee, ff in product((0, 1), repeat=4):
        u, v = symbol+a-122*aa, symbol+dd-122*d
        low, high = u+v+e-122*ee, u+v+ff-122*f
        if all(0 <= digit < 122 for digit in (u, v, low, high)):
            answer.append((242-low-pending, (aa, dd, ee, ff, high)))
    return tuple(answer)


def sink_pruning(vertices, edges):
    direct = {v: set() for v in vertices}
    reverse = defaultdict(set)
    for a, b in edges:
        direct[a].add(b)
        reverse[b].add(a)
    degree = {v: len(direct[v]) for v in vertices}
    todo = deque(v for v in vertices if degree[v] == 0)
    ranks = {v: 0 for v in todo}
    removed = set()
    while todo:
        v = todo.popleft()
        removed.add(v)
        for u in reverse[v]:
            ranks[u] = max(ranks.get(u, 0), ranks[v]+1)
            degree[u] -= 1
            if degree[u] == 0:
                todo.append(u)
    return set(vertices)-removed, {v: ranks[v] for v in removed}


def cyclic_components(vertices, edges):
    """Per-vertex reachability, independent of the producer's Kosaraju pass."""
    direct = defaultdict(set)
    for a, b in edges:
        direct[a].add(b)
    reach = {}
    for start in vertices:
        seen, todo = set(), list(direct[start])
        while todo:
            v = todo.pop()
            if v not in seen:
                seen.add(v)
                todo.extend(direct[v]-seen)
        reach[start] = seen
    cyclic = {v for v in vertices if v in reach[v]}
    return tuple(sorted({tuple(sorted(w for w in cyclic if w in reach[v] and v in reach[w]))
                         for v in cyclic}))


def verify_layers(records):
    assert len(records) == 5
    arcs, live_sets = {((), (), Q0)}, {0: {()}}
    counts = []
    for depth, row in enumerate(records, 1):
        assert row['depth'] == depth
        generated = {(u+(s,), v+(t,), r) for u, v, q in arcs
                     for s in range(243) for t, r in columns(q, s)}
        assert freeze(row['generated_arcs']) == tuple(sorted(generated))
        edges = {(u, v) for u, v, _ in generated}
        vertices = {v for edge in edges for v in edge}
        assert freeze(row['generated_vertices']) == tuple(sorted(vertices))
        live, _ = sink_pruning(vertices, edges)
        assert freeze(row['live_vertices']) == tuple(sorted(live))
        components = cyclic_components(vertices, edges)
        assert freeze(row['cyclic_components']) == components
        arcs = {(u, v, q) for u, v, q in generated if u in live and v in live}
        assert freeze(row['retained_arcs']) == tuple(sorted(arcs))
        if depth <= 4:
            assert {v for _, v, _ in arcs} == {P[:depth]}
            assert {w[:depth-1] for w in live} <= live_sets[depth-1]
        live_sets[depth] = live
        counts.append([len(generated), len(vertices), len(live), len(arcs)])
    assert counts == [[243, 132, 1, 2], [486, 210, 2, 4], [972, 344, 4, 8],
                      [1944, 596, 8, 16], [3888, 986, 878, 3352]]
    assert [len(c) for c in components] == [105]
    return live_sets, counts


@lru_cache(None)
def output_paths(word, root=Q0, target=None):
    layers = [{((), root)}]
    for i, symbol in enumerate(word):
        following = set()
        for prefix, state in layers[-1]:
            for out, next_state in columns(state, symbol):
                if target is None or out == target[i]:
                    following.add((prefix+(out,), next_state))
        layers.append(following)
    return tuple(tuple(sorted(layer)) for layer in layers)


def verify_quotient(row, live):
    words = tuple(sorted(p+(s,) for length in range(1, 5) for p in live[length-1]
                         for s in range(243) if p+(s,) not in live[length]))
    assert freeze(row['words']) == words
    index = {w: i for i, w in enumerate(words)}
    edges, labels = set(), []
    for i, word in enumerate(words):
        endpoints = output_paths(word)[-1]
        labels.append(endpoints)
        for output, _ in endpoints:
            dead = [output[:k] for k in range(1, len(output)+1) if output[:k] not in live[k]]
            assert dead, 'a quotient state can reach a live prefix'
            edges.add((i, index[dead[0]]))
    assert freeze(row['complete_output_endpoints']) == tuple(labels)
    assert freeze(row['edges']) == tuple(sorted(edges))
    remaining, ranks = sink_pruning(set(range(len(words))), edges)
    assert not remaining
    assert row['ranks'] == [ranks[i] for i in range(len(words))]
    assert row['departure_index'] == index[V]
    assert len(words) == 1929 and len(edges) == 2658 and max(ranks.values()) == 27
    assert ranks[index[V]] == 26
    by_length = [[n, sum(len(w) == n for w in words),
                  max(ranks[i] for i, w in enumerate(words) if len(w) == n)] for n in range(1, 5)]
    assert by_length == [[1, 242, 6], [2, 241, 14], [3, 482, 21], [4, 964, 27]]
    return {'states': len(words), 'edges': len(edges), 'maximum_rank': 27,
            'departure_rank': 26, 'counts_and_maximum_ranks_by_prefix_length': by_length}


def verify_padding_paths(data):
    for key, target in (('padding_paths', None), ('stationary_padding_paths', P)):
        rows = data[key]
        assert len(rows) == 2
        for row, root in zip(rows, ROOTS):
            assert freeze(row['root']) == root
            assert freeze(row['layers']) == output_paths(P, root, target)
    assert not output_paths(P, ROOTS[0])[-1]
    assert set(output_paths(P)[-1]) == {
        (P, (0, 0, 1, 0, 111)), (P, (0, 0, 1, 1, 112)),
        (V, (0, 1, 1, 0, 112)), (V, (0, 1, 1, 1, 113))}


def digits(value, width):
    assert type(width) is int and width >= 0 and 0 <= value < 122**width
    result = []
    for _ in range(width):
        value, digit = divmod(value, 122)
        result.append(digit)
    return result


def number(word):
    return [sum(d*122**i for i, d in enumerate(word)), len(word)]


def literal_step(word, narrow=False):
    first, carry = [], 1
    for a, b in zip(word, reversed(word)):
        carry, digit = divmod(a+b+carry, 122)
        first.append(digit)
    if carry != 1:
        return None
    second, carry = [], 0
    for a, b in zip(first, reversed(first)):
        carry, digit = divmod(a+b+carry, 122)
        second.append(121-digit)
    if narrow and carry != 1:
        return None
    return second+[112-carry]


def radial(word):
    return tuple(word[i]+word[-1-i] for i in range(len(word)//2))


def padded(word, opposite=False):
    left = [max(0, s-121) if opposite else min(121, s) for s in P]
    right = [s-d for s, d in zip(P, left)]
    return left+[121-d for d in word]+right[::-1]


def literal_trajectory(word, narrow=False):
    states = [number(word)]
    while (following := literal_step(word, narrow)) is not None:
        assert len(states) <= 512
        word = following
        states.append(number(word))
    return states


def verify_controls(records):
    expected = []
    for width in range(3):
        counts = {'broad_branch_zero': 0, 'broad_branch_one': 0, 'broad_undefined': 0}
        for value in range(122**width):
            word = digits(value, width)
            inside = literal_step(word)
            branch = ('broad_undefined' if inside is None else
                      'broad_branch_one' if literal_step(word, True) is not None else 'broad_branch_zero')
            counts[branch] += 1
            for opposite in (False, True):
                output = literal_step(padded(word, opposite), True)
                assert output is not None
                if inside is None:
                    assert radial(output)[:4] == V
                else:
                    assert radial(output)[:4] == P
                    assert output[4:-4] == [121-d for d in inside]
        expected.append({'width': width, 'literal_sources': 122**width,
                         'exterior_splits_per_source': 2, **counts})
    assert records == expected
    assert [r['broad_branch_zero']+r['broad_branch_one'] for r in records] == [1, 61, 7503]
    return 30014


def verify_boundaries(records):
    assert len(records) == 3
    for width, row in enumerate(records):
        assert row['width'] == width
        sources = ([[]] if width == 0 else [[d] for d in range(122)] if width == 1
                   else [[min(s, 121), max(s-121, 0)] for s in range(243)])
        expected = []
        for word in sources:
            trace = literal_trajectory(word)
            padded_trace = literal_trajectory(padded(word), True)
            count, outside = len(trace)-1, len(padded_trace)-1
            assert count+1 <= outside <= count+27
            expected.append({'source': number(word), 'lifetime': count,
                             'terminal': trace[-1], 'padded_narrow_lifetime': outside})
        assert row['sources'] == expected
        best = max(expected, key=lambda r: r['lifetime'])
        assert row['maximum_lifetime'] == best['lifetime'] == (4, 73, 130)[width]
        assert row['maximum_witness'] == literal_trajectory(digits(*best['source']))
    return 366


def check_scope(data):
    for key in ('infinite_narrow_one_step_padding_necessity',
                'same_padded_seed_infinite_survival_equivalence',
                'positive_mixed_half_block_cycles_suffice', 'all_narrow_widths_through_nine_terminate'):
        assert data[key] is True
    for key in ('all_width_termination_asserted', 'unclosed_graph_paths_asserted_realizable',
                'finite_center_infinite_orbit_asserted', 'ordinary_lychrel_existence_asserted'):
        assert data[key] is False
    assert data['maximum_dead_prefix_rank'] == 27 and data['departure_rank'] == 26
    assert data['finite_forcing_successful_maps'] == 29
    assert data['narrow_width_lifetime_bounds'] == [109, 108, 107, 106, 105, 104, 103, 102, 101, 158]


def validate(data):
    assert data['schema'] == 'base122-recurrent-centers-v1' and data['base'] == 122
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3122
    assert set(data['source_hashes']) == BOUND_FILES
    for name, digest in data['source_hashes'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    assert freeze(data['padding']) == P and freeze(data['complement_padding']) == tuple(242-s for s in P)
    assert freeze(data['departure_prefix']) == V
    check_scope(data)
    live, counts = verify_layers(data['prefix_layers'])
    quotient = verify_quotient(data['dead_prefix_quotient'], live)
    verify_padding_paths(data)
    controls = verify_controls(data['literal_padding_controls'])
    boundaries = verify_boundaries(data['boundary_census'])
    sharp = literal_trajectory([121, 77], True)
    assert data['sharp_six_map_exterior_witness'] == sharp
    assert [radial(digits(*state))[0] for state in sharp] == [198, 200, 196, 205, 186, 224, 148]
    return {'status': 'base122_recurrent_centers_independently_verified',
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 3122, 'prefix_layer_counts': counts,
            'dead_prefix_quotient': quotient, 'literal_padding_controls': controls,
            'broad_boundary_sources': boundaries, 'broad_boundary_maximum_lifetimes': [4, 73, 130],
            'narrow_width_lifetime_bounds': data['narrow_width_lifetime_bounds'],
            'imports_producer_arithmetic': False,
            'same_padded_seed_infinite_survival_equivalence': True,
            'all_narrow_widths_through_nine_terminate': True,
            'finite_center_infinite_orbit_asserted': False,
            'ordinary_lychrel_existence_asserted': False}


if __name__ == '__main__':
    path = ROOT/CERTIFICATE
    report = validate(json.loads(gzip.decompress(path.read_bytes())))
    report.update(certificate=CERTIFICATE, certificate_sha256=sha256(path.read_bytes()).hexdigest())
    (ROOT/'results/base122_recurrent_centers_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))
