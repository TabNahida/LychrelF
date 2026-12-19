"""Independent Boolean-column and literal-digit verification of the reduction."""
from collections import defaultdict, deque
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/interface_checkpoint_verification.json'
CHECKPOINT_SHA = '1562310819206ba3f5e84a857aaf4f34bb99bd932b2ac24d7fc1b216abcd04bc'
CERTIFICATE = 'results/base26_recurrent_centers_certificate.json.gz'
BOUND_FILES = {
    CHECKPOINT, 'docs/base26-recurrent-centers.md',
    'lychrelf/base26_recurrent_centers.py',
    'scripts/certify_base26_recurrent_centers.py',
    'scripts/validate_base26_recurrent_centers.py',
    'tests/test_base26_recurrent_centers.py',
    'lychrelf/stationary_plateau_buffers.py',
    'docs/compatible-temporal-heads.md',
    'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py',
}
ROOTS = {
    'narrow': (((0, 0, 0, 1, 13),), ((1, 0, 0, 1, 1),)),
    'broad': (((0, 0, 0, 0, 12), (0, 0, 0, 1, 13)),
              ((1, 0, 0, 0, 0), (1, 0, 0, 1, 1))),
    'stripped': (((0, 1, 1, 0, 7), (0, 1, 1, 1, 8)),
                 ((0, 0, 1, 0, 15), (0, 0, 1, 1, 16))),
}
PADDING = ((16, 40, 31, 31, 35, 16, 26, 34, 26, 19, 6),
           (20, 12, 16, 24, 31, 28, 10, 19, 19, 15, 26))


def freeze(value):
    return tuple(map(freeze, value)) if isinstance(value, list) else value


def columns(state, symbol):
    a, d, e, f, pending = state
    answer = []
    for aa, dd, ee, ff in product((0, 1), repeat=4):
        u, v = symbol+a-26*aa, symbol+dd-26*d
        low, high = u+v+e-26*ee, u+v+ff-26*f
        if all(0 <= digit < 26 for digit in (u, v, low, high)):
            answer.append((low+pending, (aa, dd, ee, ff, high)))
    return answer


def graph_invariants(edges):
    """Transitive closure and reverse-topological elimination, without Tarjan."""
    vertices = {(p, s) for p in (0, 1) for s in range(51)}
    direct = {v: set() for v in vertices}
    for source, target in edges:
        assert source in vertices and target in vertices
        direct[source].add(target)
    reach = {v: set(direct[v]) for v in vertices}
    for middle in sorted(vertices):
        for source in sorted(vertices):
            if middle in reach[source]:
                reach[source].update(reach[middle])
    cyclic = {v for v in vertices if v in reach[v]}
    components = set()
    for source in cyclic:
        components.add(tuple(sorted(v for v in cyclic
                                    if v in reach[source] and source in reach[v])))
    live = {v for v in vertices if reach[v] & cyclic}
    dead = vertices-live
    reverse = defaultdict(set)
    degrees = {v: len(direct[v]) for v in dead}
    for source in dead:
        assert direct[source] <= dead
        for target in direct[source]:
            reverse[target].add(source)
    todo = deque(sorted(v for v in dead if degrees[v] == 0))
    ranks = {v: 0 for v in todo}
    processed = set()
    while todo:
        target = todo.popleft()
        processed.add(target)
        for source in reverse[target]:
            ranks[source] = max(ranks.get(source, 0), ranks[target]+1)
            degrees[source] -= 1
            if degrees[source] == 0:
                todo.append(source)
    assert processed == dead
    precycle = {v: 0 for v in cyclic}
    while len(precycle) < len(live):
        ready = {v for v in live-precycle.keys() if direct[v] & live <= precycle.keys()}
        assert ready
        for source in ready:
            precycle[source] = 1+max(precycle[t] for t in direct[source] & live)
    return (tuple(sorted(components)), tuple(sorted(live)), tuple(sorted(ranks.items())),
            tuple(sorted(precycle.items())))


def verify_graph(record, label):
    roots = ROOTS[label]
    assert freeze(record['roots']) == roots
    labelled = tuple(sorted((p, s, t, q, r) for p in (0, 1) for q in roots[p]
                            for s in range(51) for t, r in columns(q, s)))
    assert freeze(record['labelled_edges']) == labelled
    edges = tuple(sorted({((p, s), (1-p, t)) for p, s, t, _, _ in labelled}))
    assert freeze(record['edges']) == edges
    components, live, ranks, precycle = graph_invariants(edges)
    assert freeze(record['cyclic_components']) == components
    assert freeze(record['infinite_path_vertices']) == live
    assert freeze(record['finite_ranks']) == ranks
    assert freeze(record['precycle_ranks']) == precycle
    if label == 'narrow':
        assert components == (((0, 16), (1, 20)),) and live == ((0, 16), (1, 20))
        assert max(r for _, r in ranks) == 5
        for source, target in edges:
            if target in live:
                assert source == (1-target[0], 20 if target[0] == 0 else 16)
    if label == 'broad':
        assert len(components) == 1 and len(components[0]) == 10
        assert len(live) == 17 and max(r for _, r in precycle) == 3
        assert ((0, 4), (1, 20)) in edges and ((1, 7), (0, 16)) in edges
    return {'labelled_edges': len(labelled), 'symbol_edges': len(edges),
            'cyclic_component_sizes': [len(c) for c in components],
            'infinite_path_vertices': len(live), 'maximum_finite_rank': max(r for _, r in ranks),
            'maximum_precycle_rank': max(r for _, r in precycle)}


def literal_step(word, phase, label):
    outputs = []
    for a, d, e, f, pending in ROOTS[label][phase]:
        first, carry = [], a
        for left, right in zip(word, reversed(word)):
            carry, digit = divmod(left+right+carry, 26)
            first.append(digit)
        if carry != d:
            continue
        second, carry = [], e
        for left, right in zip(first, reversed(first)):
            carry, digit = divmod(left+right+carry, 26)
            second.append(digit)
        if carry == f:
            outputs.append(second+[pending])
    assert len(outputs) <= 1
    return outputs[0] if outputs else None


def digits(value, width):
    word = []
    for _ in range(width):
        value, digit = divmod(value, 26)
        word.append(digit)
    assert value == 0
    return word


def number(word):
    return [sum(d*26**i for i, d in enumerate(word)), len(word)]


def radial(word):
    return [[word[i]+word[-1-i] for i in range(len(word)//2)],
            word[len(word)//2] if len(word) % 2 else None]


def verify_trajectory(record, source, phase, requested, label):
    word = digits(*source)
    states, forms = [number(word)], [radial(word)]
    for elapsed in range(requested):
        following = literal_step(word, (phase+elapsed) % 2, label)
        if following is None:
            break
        word = following
        states.append(number(word))
        forms.append(radial(word))
    assert record == {'phase': phase, 'requested_maps': requested,
                      'states': states, 'radial_states': forms,
                      'next_map_defined': literal_step(word, (phase+len(states)-1) % 2, label) is not None}
    return forms


def verify_boundaries(records):
    expected = []
    for p in (0, 1):
        for n in (0, 1):
            lifetimes = []
            for value in range(26**n):
                word, count = digits(value, n), 0
                while (next_word := literal_step(word, (p+count) % 2, 'narrow')) is not None:
                    word, count = next_word, count+1
                    assert count <= 6
                lifetimes.append(count)
            expected.append({'phase': p, 'width': n, 'lifetimes': lifetimes})
    assert records == expected
    assert max(max(row['lifetimes']) for row in records) == 6
    return 54


def verify_stripping(records):
    expected = []
    for phase in (0, 1):
        for width in range(4):
            stable = other = failed = 0
            total = 51**(width//2)*26**(width % 2)
            for code in range(total):
                pairs, remaining = [], code
                for _ in range(width//2):
                    remaining, pair = divmod(remaining, 51)
                    pairs.append(pair)
                word = [min(s, 25) for s in pairs]+([remaining] if width % 2 else [])+[
                    max(s-25, 0) for s in reversed(pairs)]
                inside = literal_step(word, phase, 'stripped')
                outside = literal_step([16 if phase == 0 else 20]+word+[0], phase, 'narrow')
                if outside is None:
                    assert inside is None
                    failed += 1
                elif radial(outside)[0][0] == (20 if phase == 0 else 16):
                    assert inside is not None and radial(inside) == radial(outside[1:-1])
                    stable += 1
                else:
                    assert inside is None
                    other += 1
            expected.append({'phase': phase, 'center_width': width, 'sources': total,
                             'stable_edges': stable, 'other_edges': other, 'undefined': failed})
    assert records == expected
    return sum(r['sources'] for r in records)


def check_scope(data):
    assert data['schema'] == 'base26-recurrent-centers-v1' and data['base'] == 26
    for key in ('narrow_all_width_stable_exterior_necessity',
                'narrow_all_positive_block_return_stripping_equivalence',
                'broad_infinite_exterior_enters_ten_vertex_scc_within_three_maps'):
        assert data[key] is True
    for key in ('stripping_global_domain_equality_asserted', 'broad_exterior_rigidity_asserted',
                'finite_center_infinite_orbit_asserted', 'ordinary_lychrel_existence_asserted'):
        assert data[key] is False


def validate(data, hashes=True):
    check_scope(data)
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1389
    assert set(data['source_hashes']) == BOUND_FILES
    if hashes:
        for name, digest in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    graphs = {label: verify_graph(data[label], label) for label in ROOTS}
    assert data['stable_symbols'] == [16, 20]
    selected = [row for row in data['narrow']['labelled_edges']
                if (row[1], row[2]) == ((16, 20) if row[0] == 0 else (20, 16))]
    assert data['stable_edge_labels'] == selected
    for phase in (0, 1):
        assert {tuple(row[4]) for row in selected if row[0] == phase} == set(ROOTS['stripped'][phase])
    assert freeze(data['padding']) == PADDING
    assert freeze(data['rotated_padding']) == tuple(s[1:]+s[:1] for s in PADDING)
    assert data['narrow_finite_rank_maximum'] == 5
    boundaries = verify_boundaries(data['small_boundary_controls'])
    controls = verify_stripping(data['stripping_controls'])
    sharp = verify_trajectory(data['sharp_five_map_witness'], (17, 2), 0, 6, 'narrow')
    assert [row[0][0] for row in sharp] == [17, 21, 18, 24, 24, 36]
    witness = verify_trajectory(data['nonstationary_second_pair_witness'], (267010, 5), 0, 22, 'narrow')
    assert len(witness) == 23
    assert [row[0][1] for row in witness[::2]] == [40, 38, 32, 32, 33, 38, 31, 30, 25, 31, 28, 40]
    assert all(row[0][0] == (16 if i % 2 == 0 else 20) for i, row in enumerate(witness))
    broad = verify_trajectory(data['broad_seven_map_witness'], (4, 2), 0, 8, 'broad')
    assert [row[0][0] for row in broad] == [4, 20, 16, 19, 15, 17, 10, 33]
    return {'status': 'base26_recurrent_centers_independently_verified',
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 1389, 'graphs': graphs,
            'small_boundary_sources': boundaries, 'literal_stripping_controls': controls,
            'imports_producer_arithmetic': False,
            'narrow_fixed_growth_returns_reduce_by_one_pair': True,
            'actual_second_pair_rigidity_counterexample': True,
            'broad_infinite_exterior_enters_ten_vertex_scc_within_three_maps': True,
            'broad_exterior_rigidity_asserted': False,
            'finite_center_infinite_orbit_asserted': False,
            'ordinary_lychrel_existence_asserted': False}


if __name__ == '__main__':
    path = ROOT/CERTIFICATE
    report = validate(json.loads(gzip.decompress(path.read_bytes())))
    report.update(certificate=CERTIFICATE, certificate_sha256=sha256(path.read_bytes()).hexdigest())
    (ROOT/'results/base26_recurrent_centers_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))
