"""Independent full period-ten graph bytes, local columns, ranks and return filters."""
from collections import Counter, defaultdict, deque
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
from scripts.validate_base122_spatial_normalization import reconstructed_columns

CHECKPOINT = 'results/spatial_reset_checkpoint_verification.json'
CHECKPOINT_SHA = 'eab7582a57cd3d67a8d9478443d307d19bf8fb244c279df3481cc3f0eaa849ac'
CERTIFICATE = 'results/base122_period_ten_certificate.json.gz'
GRAPH = 'results/base122_period_ten_graph.bin.gz'
REPORT = 'results/base122_period_ten_validation.json'
OLD_CERTIFICATE = 'results/base122_spatial_normalization_certificate.json.gz'
BOUND_FILES = {
    CHECKPOINT, 'lychrelf/base122_period_ten.py',
    'scripts/certify_base122_period_ten.py', 'scripts/validate_base122_period_ten.py',
    'scripts/base122_period_ten_graph.cpp', 'scripts/base122_period_ten_checker.cpp',
    'tests/test_base122_period_ten.py', 'docs/base122-period-ten.md',
    'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py',
    'scripts/validate_base122_spatial_normalization.py',
    'scripts/validate_base122_carry_normal_form.py',
    'docs/base122-spatial-normalization.md', 'docs/base122-padding-rank.md',
    OLD_CERTIFICATE, 'results/base122_spatial_normalization_validation.json',
    'results/base122_padding_rank_certificate.json.gz',
    'results/base122_padding_rank_validation.json',
}
LIVE = 2**32-1


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def expected_scope():
    return {'schema': 'base122-period-ten-v1', 'base': 122,
            'vertices': 176588, 'labelled_edges': 180090,
            'maximum_dead_rank': 100, 'rank_zero_selected_state_count': 261,
            'rank_zero_maximum_remaining_rank': 97, 'rank_zero_return_radius': 102,
            'abstract_witness_length': 101, 'maximum_five_to_ten_rank_increase': 87,
            'state_counts_by_primitive_row_period': [[1,8],[2,2],[5,1208],[10,175370]],
            'maximum_dead_rank_by_primitive_row_period': [[1,-1],[2,0],[5,100],[10,90]],
            'completed_periods': [10], 'combined_classified_periods': list(range(1, 13)),
            'previous_periods_imported_without_modification': list(range(1, 10))+[11, 12],
            'normalized_carry_quotient_imported': True,
            'all_exceptional_inner_columns_retained': True,
            'complete_graph_required': True, 'search_state_cap': 10000000,
            'search_cap_reached': False,
            'all_phase_symbols_and_target_rotations_retained': True,
            'image_language_filter_used_in_graph': False,
            'central_closure_used_in_graph': False,
            'finite_return_source_width_at_least_twice_radius': True,
            'rank_zero_return_requires_exact_image_language_L': True,
            'rank_zero_return_requires_padding_rank_zero': True,
            'arbitrary_rank_return_radius': '4*(r+1)+101',
            'periodic_limit_exclusion_for_every_finite_seed': True,
            'periodic_limit_scope': list(range(1, 13)),
            'abstract_witness_asserted_actual_finite_center': False,
            'rank_zero_bound_sharp_only_for_recorded_abstract_graph_filter': True,
            'period_above_twelve_excluded': False,
            'all_period_periodic_limits_excluded': False,
            'aperiodic_limits_excluded': False,
            'all_width_termination_asserted': False,
            'finite_center_acceptance_inferred': False,
            'ordinary_lychrel_existence_asserted': False,
            'stationary_spatial_word': [199,109,129,116,43,133,113,126]}


def verify_scope(data):
    def identical(actual, expected):
        if type(actual) is not type(expected):
            return False
        if isinstance(expected, list):
            return len(actual) == len(expected) and all(identical(a, b) for a, b in zip(actual, expected))
        return actual == expected
    for key, value in expected_scope().items():
        assert identical(data[key], value), key


def parse(raw):
    stream = io.BytesIO(raw)
    def take(n):
        part = stream.read(n)
        assert len(part) == n
        return part
    assert take(8) == b'B122NT1\0'
    period, n, m, root = struct.unpack('<4I', take(16))
    assert (period, n, m) == (10, 176588, 180090)
    states, edges = [], []
    for _ in range(n):
        low, high, rank = struct.unpack('<QQI', take(20))
        states.append((low+2**64*high, rank))
    for _ in range(m):
        source, target, low, high, rotation = struct.unpack('<IIQQI', take(28))
        edges.append((source, target, low+2**64*high, rotation))
    assert stream.read() == b'' and root < n
    return root, states, edges


@lru_cache(None)
def independent_graph_bytes():
    with tempfile.TemporaryDirectory(prefix='base122-period-ten-checker-') as folder:
        executable, output = Path(folder)/'check', Path(folder)/'graph.bin'
        subprocess.run(['g++', '-O3', '-std=c++17',
                        str(ROOT/'scripts/base122_period_ten_checker.cpp'),
                        '-o', str(executable)], check=True)
        subprocess.run([str(executable), '10', '10000000', str(output)],
                       check=True, capture_output=True)
        return output.read_bytes()


def decode(value, width=10):
    return tuple((value // 2**(width*t)) % 2**width for t in range(10))


def rotate_and_pack(row, rotation):
    rotated = row[rotation:]+row[:rotation]
    return sum(value*2**(10*t) for t, value in enumerate(rotated))


def least(row):
    return min((rotate_and_pack(row, t), t) for t in range(10))


def period_of(row):
    return next(d for d in (1, 2, 5, 10)
                if tuple(row) == tuple(row[:d])*(10//d))


@lru_cache(None)
def local_relation():
    return {(q, x, y): target for q, x, target, y, f in reconstructed_columns()}


def check_graph(data, raw):
    assert raw == independent_graph_bytes(), 'complete independently reconstructed graph differs'
    root, states, edges = parse(raw)
    assert data['vertices'] == len(states) and data['labelled_edges'] == len(edges)
    packed = [value for value, _ in states]
    assert packed == sorted(set(packed))
    assert edges == sorted(set(edges))
    tuples = [decode(value) for value in packed]
    for value, row in zip(packed, tuples):
        assert value < 2**100 and least(row)[0] == value
        for q in row:
            assert q < 992
            e, r = q//4 % 2, q//8-1
            assert any(0 <= r-e+f <= 121 for f in (0, 1))
    assert tuples[root] == (83,)*10
    outgoing = [[] for _ in states]
    for index, (source, target, word, rotation) in enumerate(edges):
        assert source < len(states) and target < len(states) and rotation < 10 and word < 2**80
        symbols = decode(word, 8)
        assert all(x <= 242 for x in symbols)
        next_row = tuple(local_relation()[tuples[source][t], symbols[t], symbols[(t+1)%10]]
                         for t in range(10))
        assert least(next_row) == (packed[target], rotation)
        outgoing[source].append(index)
    reachable, queue = {root}, deque([root])
    while queue:
        for index in outgoing[queue.popleft()]:
            target = edges[index][1]
            if target not in reachable:
                reachable.add(target)
                queue.append(target)
    assert len(reachable) == len(states)
    live = [i for i, (_, rank) in enumerate(states) if rank == LIVE]
    internal = [i for i, (a, b, _, _) in enumerate(edges)
                if states[a][1] == states[b][1] == LIVE]
    assert data['live_vertices'] == live and len(live) == 8
    assert data['live_edge_indices'] == internal and len(internal) == 8
    current, emitted = root, []
    for _ in range(8):
        choices = [i for i in internal if edges[i][0] == current]
        assert len(choices) == 1
        _, current, word, rotation = edges[choices[0]]
        symbols = decode(word, 8)
        assert len(set(symbols)) == 1 and rotation == 0
        assert len(set(tuples[current])) == 1
        emitted.append(symbols[0])
    assert current == root and emitted == [199,109,129,116,43,133,113,126]
    for source, (_, rank) in enumerate(states):
        if rank == LIVE:
            continue
        children = [states[edges[i][1]][1] for i in outgoing[source]]
        assert all(value != LIVE for value in children)
        assert rank == (1+max(children) if children else 0)
    assert data['maximum_dead_rank'] == max(rank for _, rank in states if rank != LIVE) == 100
    layers, layer = [], {(root, 1023)}
    layers.append(sorted(layer))
    for wanted in (199,109,129,116):
        after = set()
        for source, mask in layer:
            for index in outgoing[source]:
                _, target, word, rotation = edges[index]
                flags = [bool(mask & (1 << t)) and x == wanted
                         for t, x in enumerate(decode(word, 8))]
                rotated = flags[rotation:]+flags[:rotation]
                after.add((target, sum(1 << t for t, good in enumerate(rotated) if good)))
        layer = after
        layers.append(sorted(layer))
    assert data['complete_prefix_mask_layers'] == [[list(pair) for pair in row] for row in layers]
    selected = sorted(v for v, mask in layer if mask == 0)
    assert data['rank_zero_selected_states'] == selected and len(selected) == 261
    assert all(states[v][1] != LIVE for v in selected)
    maximum = max(states[v][1] for v in selected)
    assert data['rank_zero_maximum_remaining_rank'] == maximum == 97
    assert data['rank_zero_return_radius'] == 5+maximum == 102
    witness = data['abstract_rank_zero_longest_witness_edges']
    assert data['abstract_witness_length'] == len(witness) == 101
    current, mask = root, 1023
    for depth, index in enumerate(witness):
        assert 0 <= index < len(edges)
        source, target, word, rotation = edges[index]
        assert source == current
        if depth < 4:
            flags = [bool(mask & (1 << t)) and x == (199,109,129,116)[depth]
                     for t, x in enumerate(decode(word, 8))]
            flags = flags[rotation:]+flags[:rotation]
            mask = sum(1 << t for t, keep in enumerate(flags) if keep)
        else:
            assert states[target][1]+1 == states[source][1]
        current = target
        if depth == 3:
            assert mask == 0 and states[current][1] == 97
    assert states[current][1] == 0 and not outgoing[current]
    old = json.loads(gzip.decompress((ROOT/OLD_CERTIFICATE).read_bytes()))
    five = next(record for record in old['graphs'] if record['period'] == 5)
    by_value = {value: i for i, value in enumerate(packed)}
    inherited = sorted((by_value[least(tuple(row)*2)[0]], rank)
                       for row, rank in zip(five['vertices'], five['ranks']))
    assert data['inherited_period_five_state_ranks'] == [list(pair) for pair in inherited]
    assert len(inherited) == 1216
    counts = Counter(period_of(row) for row in tuples)
    assert data['state_counts_by_primitive_row_period'] == [[p, counts[p]] for p in (1,2,5,10)]
    assert counts == {1:8, 2:2, 5:1208, 10:175370}
    maxima = [[p, max((rank for row, (_, rank) in zip(tuples, states)
                       if period_of(row) == p and rank != LIVE), default=-1)]
              for p in (1,2,5,10)]
    assert data['maximum_dead_rank_by_primitive_row_period'] == maxima == [[1,-1],[2,0],[5,100],[10,90]]
    increase = max(states[v][1]-rank for v, rank in inherited if rank >= 0)
    assert data['maximum_five_to_ten_rank_increase'] == increase == 87
    index = data['period_doubling_witness_edge']
    assert 0 <= index < len(edges)
    source, target, word, rotation = edges[index]
    assert dict(inherited)[source] == 4 and states[source][1] == 91
    assert period_of(tuples[source]) == 5 and period_of(tuples[target]) == 10
    assert period_of(decode(word, 8)) == 10 and states[target][1] == 90
    return {'vertices': len(states), 'labelled_edges': len(edges),
            'local_phase_columns_checked': 10*len(edges),
            'maximum_dead_rank': 100, 'rank_zero_selected_states': 261,
            'rank_zero_maximum_remaining_rank': 97, 'rank_zero_return_radius': 102,
            'abstract_witness_length': 101, 'maximum_five_to_ten_rank_increase': 87}


def verify(data, raw, bindings=True):
    verify_scope(data)
    if bindings:
        assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
        assert digest(CHECKPOINT) == CHECKPOINT_SHA
        assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3650
        assert data['preserved_non_overview_bindings'] == 3650
        assert data['source_hashes'] == {name: digest(name) for name in sorted(BOUND_FILES)}
        assert data['graph_artifact'] == GRAPH and data['graph_artifact_sha256'] == digest(GRAPH)
    assert data['graph_uncompressed_digest'] == {'algorithm':'sha256','hex':sha256(raw).hexdigest()}
    return check_graph(data, raw)


def main():
    data = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    raw = gzip.decompress((ROOT/GRAPH).read_bytes())
    counts = verify(data, raw)
    report = dict(expected_scope())
    report.update(counts)
    report.update(status='base122_period_ten_independently_verified',
                  certificate=CERTIFICATE, certificate_sha256=digest(CERTIFICATE),
                  graph_artifact=GRAPH, graph_artifact_sha256=digest(GRAPH),
                  checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                  preserved_non_overview_bindings=3650,
                  imports_new_producer_arithmetic=False,
                  complete_graph_bytes_independently_equal=True,
                  graph_uncompressed_bytes=len(raw))
    verify_scope(report)
    (ROOT/REPORT).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps(report,sort_keys=True))


if __name__ == '__main__':
    main()
