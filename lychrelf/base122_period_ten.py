"""Complete period-ten normalized spatial graph and exact finite-return evidence."""
from collections import deque
import gzip
import json
from pathlib import Path
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
GRAPH = 'results/base122_period_ten_graph.bin.gz'
OLD_CERTIFICATE = 'results/base122_spatial_normalization_certificate.json.gz'
CAP = 10000000
LIVE = 2**32-1
P = (199, 109, 129, 116)
S = P+tuple(242-x for x in P)


def compile_graph():
    with tempfile.TemporaryDirectory(prefix='base122-period-ten-producer-') as folder:
        executable, output = Path(folder)/'graph', Path(folder)/'graph.bin'
        subprocess.run(['g++', '-O3', '-std=c++17',
                        str(ROOT/'scripts/base122_period_ten_graph.cpp'),
                        '-o', str(executable)], check=True)
        subprocess.run([str(executable), '10', str(CAP), str(output)], check=True)
        return output.read_bytes()


def parse(raw):
    assert raw[:8] == b'B122NT1\0'
    period, n, m, root = struct.unpack_from('<4I', raw, 8)
    assert period == 10 and len(raw) == 24+20*n+28*m
    states = [(int.from_bytes(raw[24+20*i:40+20*i], 'little'),
               int.from_bytes(raw[40+20*i:44+20*i], 'little')) for i in range(n)]
    edges = []
    for i in range(m):
        at = 24+20*n+28*i
        source, target, low, high, rotation = struct.unpack_from('<IIQQI', raw, at)
        edges.append((source, target, low+(high << 64), rotation))
    return period, root, states, edges


def rows(packed, width=10, period=10):
    return tuple((packed >> (width*t)) & ((1 << width)-1) for t in range(period))


def pack(values, width=10):
    return sum(value << (width*t) for t, value in enumerate(values))


def canonical(values):
    return min(pack(values[j:]+values[:j]) for j in range(len(values)))


def primitive_period(values):
    return next(d for d in (1, 2, 5, 10)
                if all(values[t] == values[t % d] for t in range(10)))


def build(raw):
    period, root, states, edges = parse(raw)
    outgoing = [[] for _ in states]
    for index, edge in enumerate(edges):
        outgoing[edge[0]].append(index)
    live = [i for i, (_, rank) in enumerate(states) if rank == LIVE]
    internal = [i for i, edge in enumerate(edges)
                if states[edge[0]][1] == states[edge[1]][1] == LIVE]
    assert len(live) == len(internal) == 8
    all_bits = (1 << period)-1
    layer = {(root, all_bits)}
    layers, predecessors = [sorted(layer)], []
    for wanted in P:
        following = {}
        for source, mask in sorted(layer):
            for index in outgoing[source]:
                _, target, word, rotation = edges[index]
                matching = sum(1 << t for t, x in enumerate(rows(word, 8)) if x == wanted)
                next_mask = mask & matching
                next_mask = ((next_mask >> rotation) |
                             (next_mask << (period-rotation))) & all_bits
                following.setdefault((target, next_mask), ((source, mask), index))
        predecessors.append(following)
        layer = set(following)
        layers.append(sorted(layer))
    selected = sorted(v for v, mask in layer if mask == 0)
    maximum = max(states[v][1] for v in selected)
    assert maximum == 97 and len(selected) == 261
    source = min(v for v in selected if states[v][1] == maximum)
    endpoint, witness = (source, 0), []
    for history in reversed(predecessors):
        endpoint, index = history[endpoint]
        witness.append(index)
    witness.reverse()
    while states[source][1]:
        index = next(i for i in outgoing[source]
                     if states[edges[i][1]][1] == states[source][1]-1)
        witness.append(index)
        source = edges[index][1]
    assert len(witness) == 101
    old = json.loads(gzip.decompress((ROOT/OLD_CERTIFICATE).read_bytes()))
    five = next(graph for graph in old['graphs'] if graph['period'] == 5)
    lookup = {q: i for i, (q, _) in enumerate(states)}
    inherited = sorted((lookup[canonical(tuple(q)*2)], rank)
                       for q, rank in zip(five['vertices'], five['ranks']))
    old_rank = dict(inherited)
    count_by_period, maximum_by_period = {}, {}
    for packed, rank in states:
        d = primitive_period(rows(packed))
        count_by_period[d] = count_by_period.get(d, 0)+1
        if rank != LIVE:
            maximum_by_period[d] = max(maximum_by_period.get(d, -1), rank)
    candidates = [index for index, (u, v, _, _) in enumerate(edges)
                  if u in old_rank and v not in old_rank and states[v][1] == 90]
    breaking = min(candidates)
    return {**scope(), 'vertices': len(states), 'labelled_edges': len(edges),
            'live_vertices': live, 'live_edge_indices': internal,
            'maximum_dead_rank': 100,
            'complete_prefix_mask_layers': layers,
            'rank_zero_selected_states': selected,
            'rank_zero_maximum_remaining_rank': maximum,
            'rank_zero_return_radius': 102,
            'abstract_rank_zero_longest_witness_edges': witness,
            'abstract_witness_length': len(witness),
            'inherited_period_five_state_ranks': inherited,
            'state_counts_by_primitive_row_period': sorted(count_by_period.items()),
            'maximum_dead_rank_by_primitive_row_period':
                [[d, maximum_by_period.get(d, -1)] for d in (1, 2, 5, 10)],
            'period_doubling_witness_edge': breaking,
            'maximum_five_to_ten_rank_increase':
                max(states[v][1]-rank for v, rank in inherited if rank >= 0)}


def scope():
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
            'complete_graph_required': True, 'search_state_cap': CAP,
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
            'stationary_spatial_word': list(S)}
