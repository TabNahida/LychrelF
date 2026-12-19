"""Exact finite image depth for base-122 twisted padding.

The inverse stream transducers close the actual middle at every layer.
The all-depth reduction itself is proved in docs/base122-image-depths.md.
"""
from functools import lru_cache

from .base122_center_images import (
    accepts, completions, frontier, inverse_edges, radial, realize, step, twisted,
)


@lru_cache(maxsize=32768)
def cascade(states, symbol):
    """Feed a radial symbol through inverse layers, retaining the one-pair delay."""
    if symbol is None:
        return ((states, None),)
    if not states:
        return (((), symbol),)
    return tuple(((following,)+remaining, emitted)
                 for following, source in inverse_edges(states[0], symbol)
                 for remaining, emitted in cascade(states[1:], source))


@lru_cache(maxsize=32768)
def close_witness(states, middle):
    """Flush all delayed central columns and return the deepest source suffix."""
    if not states:
        return (), middle
    for final_pairs, inner_middle in completions(states[0], middle):
        candidates = {(states[1:], ())}
        for symbol in final_pairs:
            candidates = {(following, word+(() if out is None else (out,)))
                          for current, word in candidates
                          for following, out in cascade(current, symbol)}
        for following, word in sorted(candidates, key=str):
            suffix = close_witness(following, inner_middle)
            if suffix is not None:
                return word+suffix[0], suffix[1]
    return None


def propagate(states, pairs):
    for symbol in pairs:
        states = frozenset(following for state in states
                           for following, _ in cascade(state, symbol))
    return states


def direct_accepts(pairs, middle, depth, half_blocks=1):
    """Check Image(Fhat^depth) of the complete padded radial target directly."""
    if type(depth) is not int or depth < 1:
        raise ValueError('positive image depth required')
    accepts(pairs, middle)  # Validate the unpadded radial data.
    target, central = twisted(tuple(pairs), middle, half_blocks)
    if 2*len(target)+(central is not None) < depth:
        return False
    states = propagate(frozenset(((None,)*depth,)), target)
    return any(close_witness(state, central) is not None for state in states)


def reduced_accepts(pairs, middle, depth):
    """Check Fhat^(depth-1)(L), using an exact bottom L recognizer."""
    if type(depth) is not int or depth < 1:
        raise ValueError('positive image depth required')
    accepts(pairs, middle)
    if depth > 2*len(pairs)+(middle is not None)+1:
        return False
    states = frozenset((None,)*(depth-1)+(q,) for q in frontier())
    states = propagate(states, pairs)
    return any(close_witness(state, middle) is not None for state in states)


def preimage(pairs, middle, depth, half_blocks=1):
    """Construct an actual depth-fold source, or return None after exact closure."""
    if type(depth) is not int or depth < 1:
        raise ValueError('positive image depth required')
    accepts(pairs, middle)
    target, central = twisted(tuple(pairs), middle, half_blocks)
    if 2*len(target)+(central is not None) < depth:
        return None
    states = {(None,)*depth: ()}
    for symbol in target:
        following = {}
        for state, word in sorted(states.items(), key=str):
            for after, out in cascade(state, symbol):
                following.setdefault(after, word+(() if out is None else (out,)))
        states = following
    for state, word in sorted(states.items(), key=str):
        suffix = close_witness(state, central)
        if suffix is not None:
            return realize(word+suffix[0], suffix[1])
    return None


def literal_replay(source, depth):
    states = [source]
    for _ in range(depth):
        following = step(*states[-1])
        if following is None:
            return None
        states.append(following)
    return states


def controls(maximum_width=3, maximum_depth=4, block_counts=(1, 2, 3)):
    """Exhaust small residuals with separate padded and reduced automata."""
    from itertools import product
    rows = []
    for depth in range(1, maximum_depth+1):
        for width in range(maximum_width+1):
            accepted = set()
            direct = {k: set() for k in block_counts}
            for pairs in product(range(243), repeat=width//2):
                # Reuse pair-prefix frontiers for all possible actual middles.
                reduced_states = propagate(
                    frozenset((None,)*(depth-1)+(q,) for q in frontier()), pairs)
                padded_states = {}
                for k in block_counts:
                    target, _ = twisted(pairs, None, k)
                    padded_states[k] = propagate(frozenset(((None,)*depth,)), target)
                for middle in (range(122) if width % 2 else (None,)):
                    if any(close_witness(q, middle) is not None for q in reduced_states):
                        accepted.add((pairs, middle))
                    for k in block_counts:
                        central = None if middle is None else 121-middle if k % 2 else middle
                        if any(close_witness(q, central) is not None for q in padded_states[k]):
                            direct[k].add((pairs, middle))
            assert all(words == accepted for words in direct.values())
            witnesses = []
            for pairs, middle in sorted(accepted, key=str):
                source = preimage(pairs, middle, depth)
                assert source is not None and source[1] == width+8-depth
                orbit = literal_replay(source, depth)
                assert orbit is not None and radial(*orbit[-1]) == twisted(pairs, middle)
                witnesses.append({'pairs': pairs, 'middle': middle, 'source': source})
            rows.append({'depth': depth, 'width': width,
                         'radial_candidates': 243**(width//2)*122**(width % 2),
                         'half_blocks_checked': block_counts, 'accepted': len(accepted),
                         'witnesses': witnesses})
    return rows


def ordinary_controls(maximum_width=4, maximum_depth=4):
    from .base122_center_images import decode
    rows = []
    for depth in range(1, maximum_depth+1):
        for width in range(maximum_width+1):
            source_width = width-depth
            sources = 0 if source_width < 0 else 243**(source_width//2)*122**(source_width % 2)
            outputs = set()
            for code in range(sources):
                orbit = literal_replay(realize(*decode(code, source_width)), depth)
                if orbit is not None:
                    outputs.add(radial(*orbit[-1]))
            rows.append({'depth': depth, 'output_width': width,
                         'source_radial_candidates': sources,
                         'image_radials': sorted(outputs, key=str)})
    return rows


def boundary_orbit():
    result = [(0, 0)]
    while (following := step(*result[-1])) is not None:
        result.append(following)
        assert len(result) <= 10
    return result


def build_certificate():
    return {'schema': 'base122-image-depths-v1', 'base': 122,
            'all_positive_depths_and_half_blocks': True,
            'exact_reduced_language': 'Image(Fhat^(d-1), L)',
            'maximum_image_depth_for_width_n': 'n+1',
            'maximum_positive_time_padding_rank_from_width_m': 'floor((m+1)/8)',
            'noncritical_coordinatewise_period_four_limits_excluded': True,
            'all_coordinatewise_period_four_limits_excluded': False,
            'all_width_termination_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'controls': controls(), 'ordinary_controls': ordinary_controls(),
            'empty_center_orbit': boundary_orbit()}
