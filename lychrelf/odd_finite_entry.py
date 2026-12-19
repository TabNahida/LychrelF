"""Exact center reflection and uniform finite-entry controls for b=1 mod 4.

The all-width proof is in docs/odd-finite-entry.md. Finite language
controls independently exercise the boundary premises of that proof.
"""
from hashlib import sha256
from itertools import product
import json

from .auxiliary_stationary_rays import positive_odd_base, root_cycle
from .critical_odd_growth import LanguageDAG
from .odd_auxiliary_growth import inverse_edges
from .odd_rigid_depth_pulses import pulse_patterns


def center_embedding(base, state, middle):
    """Return the synthetic last edge iff the actual odd center closes."""
    a, d, e, f, pending = state
    if not 0 <= middle < base:
        return None
    next_first, first = divmod(2*middle+a, base)
    next_second, low = divmod(2*first+e, base)
    if (next_first, next_second) != (d, f):
        return None
    return (2*middle, low+pending, (d, a, f, e, low))


def symbolic_embedding():
    """All carry-bit specializations, with affine coefficients in b,z,1."""
    rows = []
    for a, d, e, f in product((0, 1), repeat=4):
        rows.append({'source_flags': [a, d, e, f],
                     'target_flags': [d, a, f, e],
                     'input_pair_coefficients': [0, 2, 0],
                     'first_digit_coefficients': [-d, 2, a],
                     'second_digit_coefficients': [-2*d-f, 4, 2*a+e]})
    return {'coefficient_variables': ['b', 'z', '1'], 'carry_cases': rows,
            'assumed_digit_bounds': '0<=z,u,low<b and 0<=p<b',
            'base_scope': 'every integer b>=2',
            'precenter_reference_first_carries': [1, 0],
            'reflected_terminal_first_carries': [0, 1],
            'rigid_terminal_first_carries': [0, 0],
            'finite_sampling_used_as_proof': False}


def local_control(base):
    """Exercise every carry state and middle digit in a small base."""
    records, attempted = [], 0
    for flags in product((0, 1), repeat=4):
        for pending, middle in product(range(base), repeat=2):
            attempted += 1
            state = flags+(pending,)
            embedded = center_embedding(base, state, middle)
            if embedded is not None:
                symbol, output, target = embedded
                assert (symbol, target) in inverse_edges(base, state, output)
                records.append((state, middle, embedded))
    inverse_edges.cache_clear()
    return {'base': base, 'attempted_centers': attempted,
            'legal_centers': len(records),
            'canonical_embedding_digest': sha256(json.dumps(records, separators=(',', ':')).encode()).hexdigest()}


def clear_language_caches():
    for name in ('union', 'difference', 'count', 'preimage', 'finite_preimage'):
        getattr(LanguageDAG, name).cache_clear()
    inverse_edges.cache_clear()


def odd_basin_parity_witness():
    """H itself need not be even; retain a complete necessary counterexample."""
    base = 173
    pulse = next(row for row in pulse_patterns(base) if row['selected_critical_phases'] == [54])
    assert sum(pulse['predecessor_word']) % 2 == 1
    return {'base': base, 'selected_critical_phases': [54],
            'source_word': pulse['predecessor_word'],
            'intermediate_word': pulse['intermediate_word'],
            'stationary_word': [row['input_symbol'] for row in root_cycle(base)],
            'source_carries': pulse['second_carries'],
            'source_digit_sum_parity': 1,
            'necessary_prefix_chain': True, 'actual_finite_center_asserted': False}


def control(base):
    """Retain complete Pre(S), H, closure, and exact finite boundary languages."""
    if type(base) is not int or base <= 5 or base % 4 != 1 or not positive_odd_base(base):
        raise ValueError('a stationary-positive base equal to one modulo four above five is required')
    walk = root_cycle(base)
    pattern = [row['input_symbol'] for row in walk]
    length, dag = len(pattern), LanguageDAG(base)
    stationary = dag.singleton(pattern)
    first = dag.preimage(stationary)
    basin = dag.preimage(first)
    closed = dag.preimage(basin)
    boundary = dag.finite_preimage(basin, 2*length-1)
    assert closed == basin and boundary == 0
    assert dag.difference(first, basin) == 0
    first_avoiding = dag.difference(first, stationary)
    second_avoiding = dag.difference(dag.preimage(first_avoiding), stationary)
    assert dag.preimage(second_avoiding) == 0
    assert not dag.contains(dag.preimage(first_avoiding), pattern)
    roots = [stationary, first, basin, closed, boundary, first_avoiding, second_avoiding]
    nodes, translated = dag.export(roots)
    result = {'base': base, 'pair_count': length, 'stationary_pattern': pattern,
              'critical_sites': [i for i, row in enumerate(walk) if row['second_sum'] == base-1],
              'nodes': nodes, 'language_roots': [translated[root] for root in roots],
              'language_names': ['S', 'Pre(S)', 'H=Pre^2(S)', 'Pre(H)', 'finite_boundary', 'A1', 'A2'],
              'language_word_counts': [dag.count(root) for root in roots],
              'maximum_entry_delay': 2 if second_avoiding else 1,
              'finite_boundary_source_width': 2*length-1,
              'minimum_initial_width_for_positive_depth': 2*length,
              'uniform_width_decrease': 2*length-2,
              'precenter_reference_state': walk[-1]['state'],
              'terminal_reference_state': walk[-1]['target_state']}
    clear_language_caches()
    return result


def depth_bound(base, initial_width):
    """All-defined-time S-depth bound, for the uniformly proved base class."""
    if type(base) is not int or base <= 5 or base % 4 != 1 or not positive_odd_base(base):
        raise ValueError('a stationary-positive base equal to one modulo four above five is required')
    if type(initial_width) is not int or initial_width < 0:
        raise ValueError('a nonnegative integer retained width is required')
    length = len(root_cycle(base))
    return max(0, 1+(initial_width-2*length)//(2*length-2))
