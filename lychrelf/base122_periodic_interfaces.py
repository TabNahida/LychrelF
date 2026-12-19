"""Complete temporal-period carry quotients and finite exterior-return bounds."""
import gzip
from pathlib import Path
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
GRAPH = 'results/base122_periodic_interfaces_graphs.bin.gz'
P = (199, 109, 129, 116)
S = P + tuple(242-x for x in P)
LIVE = 2**32-1


def decode(raw):
    """Read the documented concatenation of complete little-endian graphs."""
    at, graphs = 0, []
    def integer(size):
        nonlocal at
        assert at+size <= len(raw)
        value = int.from_bytes(raw[at:at+size], 'little')
        at += size
        return value
    while at < len(raw):
        assert raw[at:at+8] == b'B122PI1\0'
        at += 8
        period, n, m, root_count = [integer(4) for _ in range(4)]
        roots = [integer(4) for _ in range(root_count)]
        states = [(integer(16), integer(4)) for _ in range(n)]
        edges = [(integer(4), integer(4), integer(16), integer(4))
                 for _ in range(m)]
        graphs.append((period, roots, states, edges))
    return graphs


def compile_graphs():
    """Produce canonical full graph bytes; every capped run fails explicitly."""
    parts = []
    with tempfile.TemporaryDirectory(prefix='base122-periodic-producer-') as folder:
        executable = Path(folder)/'graph'
        subprocess.run(['g++', '-O3', '-std=c++17',
                        str(ROOT/'scripts/base122_periodic_interfaces_graph.cpp'),
                        '-o', str(executable)], check=True)
        for period in range(1, 10):
            output = Path(folder)/f'{period}.bin'
            subprocess.run([str(executable), str(period), str(output)], check=True)
            parts.append(output.read_bytes())
    return b''.join(parts)


def record(graph):
    period, roots, states, edges = graph
    outgoing = [[] for _ in states]
    for edge in edges:
        outgoing[edge[0]].append(edge)
    all_bits = (1 << period)-1
    layer = {(root, all_bits) for root in roots}
    layers = [sorted(layer)]
    for symbol in P:
        next_layer = set()
        for source, mask in layer:
            for _, target, word, rotation in outgoing[source]:
                matching = sum(1 << phase for phase in range(period)
                               if (word >> (8*phase)) & 255 == symbol)
                mask2 = mask & matching
                mask2 = ((mask2 >> rotation) | (mask2 << (period-rotation))) & all_bits
                next_layer.add((target, mask2))
        layer = next_layer
        layers.append(sorted(layer))
    selected = sorted(v for v, mask in layer if mask == 0)
    assert all(states[v][1] != LIVE for v in selected)
    maximum = max((states[v][1] for v in selected), default=-1)
    radius = max(4, 5+maximum)
    live = [v for v, (_, rank) in enumerate(states) if rank == LIVE]
    return {'period': period, 'vertices': len(states), 'labelled_edges': len(edges),
            'root_count_with_multiplicity': len(roots),
            'live_vertices': live, 'live_edges': [e for e in edges
                                                if states[e[0]][1] == states[e[1]][1] == LIVE],
            'live_root_branch_masks': [mask for mask, root in enumerate(roots)
                                      if states[root][1] == LIVE],
            'maximum_dead_rank': max(rank for _, rank in states if rank != LIVE),
            'complete_prefix_mask_layers': layers,
            'rank_zero_selected_states': selected,
            'rank_zero_maximum_remaining_rank': maximum,
            'rank_zero_return_radius': radius,
            'rank_zero_minimum_source_width': 2*radius}


def scope():
    return {'schema': 'base122-periodic-interfaces-v1', 'base': 122,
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
            'period_above_nine_excluded': False,
            'aperiodic_limits_excluded': False,
            'all_width_termination_asserted': False,
            'finite_center_acceptance_inferred': False,
            'bounds_claimed_sharp_for_actual_centers': False,
            'ordinary_lychrel_existence_asserted': False,
            'stationary_spatial_word': list(S)}


def build(raw):
    data = scope()
    data['records'] = [record(graph) for graph in decode(raw)]
    return data
