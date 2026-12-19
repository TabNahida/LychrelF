"""Necessary coordinatewise limits of every infinite retained-width P orbit.

The local certificate supports an induction in radial depth, without a
temporal periodicity assumption. It does not construct an infinite P seed.
"""
from collections import deque
from hashlib import sha256
from itertools import product
import json

CLASSES = {
    'R': ((1, 0, 0, 0, 0), (1, 0, 0, 1, 1)),
    'T': ((1, 0, 0, 0, 3),),
    'B': ((0, 1, 1, 0, 0), (0, 1, 1, 1, 1)),
    'E': ((0, 0, 1, 0, 1), (0, 0, 1, 1, 2)),
    'F': ((0, 1, 1, 0, 3),),
}
LOOP_CLASSES = (('R', 1, 'B'), ('R', 2, 'E'), ('R', 3, 'T'),
                ('E', 1, 'F'), ('F', 3, 'F'), ('F', 4, 'R'))


def column_edges(state, symbol):
    c, d, e, f, pending = state
    for cc, dd, ee, ff in product((0, 1), repeat=4):
        u, v = symbol+c-4*cc, symbol+dd-4*d
        low, high = u+v+e-4*ee, u+v+ff-4*f
        if all(0 <= digit < 4 for digit in (u, v, low, high)):
            yield low+pending, (cc, dd, ee, ff, high)


def strict_ranks(size, edges):
    """Longest non-self edge path; fail if a nontrivial cycle exists."""
    outgoing, incoming = [set() for _ in range(size)], [set() for _ in range(size)]
    for source, target in edges:
        if source != target:
            outgoing[source].add(target)
            incoming[target].add(source)
    remaining = list(map(len, outgoing))
    queue = deque(i for i, degree in enumerate(remaining) if degree == 0)
    ranks, processed = [0]*size, 0
    while queue:
        target = queue.popleft()
        processed += 1
        for source in incoming[target]:
            ranks[source] = max(ranks[source], ranks[target]+1)
            remaining[source] -= 1
            if not remaining[source]:
                queue.append(source)
    if processed != size:
        raise ValueError('the non-self relation contains a cycle')
    return ranks


def local_certificate():
    result = []
    for name, states in CLASSES.items():
        rows = sorted((q, symbol, output, target) for q in states for symbol in range(7)
                      for output, target in column_edges(q, symbol))
        relation = sorted({(s, t) for _, s, t, _ in rows})
        result.append({'name': name, 'states': states, 'complete_edges': rows,
                       'symbol_edges': relation, 'strict_symbol_ranks': strict_ranks(7, relation),
                       'loop_symbols': sorted(s for s, t in relation if s == t)})
    for name, symbol, following in LOOP_CLASSES:
        actual = {target for q in CLASSES[name]
                  for output, target in column_edges(q, symbol) if output == symbol}
        assert actual == set(CLASSES[following])
    return result


def prefix_controls(maximum_radius=5):
    """Complete finite relations are controls, not an extrapolation in radius."""
    paths = {(q, 0, 0) for q in CLASSES['R']}
    rows = []
    for radius in range(1, maximum_radius+1):
        paths = {(target, 7*source+symbol, 7*output+value)
                 for q, source, output in paths for symbol in range(7)
                 for value, target in column_edges(q, symbol)}
        edges = sorted({(source, target) for _, source, target in paths})
        ranks = strict_ranks(7**radius, edges)
        loops = sorted(s for s, t in edges if s == t)
        expected, states = set(), {('R', 0)}
        for _ in range(radius):
            states = {(target, 7*code+symbol) for name, code in states
                      for source, symbol, target in LOOP_CLASSES if name == source}
        expected = {code for _, code in states}
        assert set(loops) == expected
        rows.append({'radius': radius, 'vertices': 7**radius,
                     'distinct_terminal_paths': len(paths), 'edges': len(edges),
                     'self_loop_words': loops, 'maximum_strict_rank': max(ranks),
                     'edges_digest': sha256(json.dumps(edges, separators=(',', ':')).encode()).hexdigest()})
    return rows


def build_certificate():
    return {
        'schema': 'quaternary-temporal-limits-v1', 'base': 4, 'map': 'P',
        'every_infinite_P_orbit_has_coordinatewise_stationary_limit': True,
        'aperiodic_temporal_orbits_covered': True,
        'bounded_heads_excluded_for_all_infinite_complementary_Q_orbits': True,
        'infinitely_many_unbounded_embedding_times_already_excluded': True,
        'uniform_global_stabilization_time_asserted': False,
        'every_admissible_ray_realized_by_a_finite_seed_asserted': False,
        'unbounded_head_lengths_excluded': False,
        'ordinary_lychrel_existence_or_nonexistence_asserted': False,
        'infinite_finite_P_seed_existence_asserted': False,
        'local_classes': local_certificate(), 'all_loop_class_transitions': LOOP_CLASSES,
        'live_limit_class_transitions': (('R', 2, 'E'), ('E', 1, 'F'), ('F', 3, 'F'), ('F', 4, 'R')),
        'forbidden_limit_pair': (4, 4),
        'embedding_parameters': {'maximum_head_pairs': 'L', 'fixed_pair_positions': ['L', 'L+1'],
                                 'sufficient_four_block_length': 'L+2',
                                 'P_times_required_unbounded': True,
                                 'Q_indices_required_unbounded': True},
        'finite_prefix_controls': prefix_controls(),
        'finite_prefix_controls_used_as_unbounded_proof': False,
    }
