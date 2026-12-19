"""Exact radial language of normalized base-four Q images.

The source witness bound concerns radial equivalence, not equality to an
arbitrary literal digit split. See docs/quaternary-normalized-images.md.
"""
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json

from .quaternary_auxiliary_defects import ROOTS, close, decode, q_step, radial, realize, row_edges

F = tuple((c, d, e, f, 1-e+f) for c, d, e, f in product((0, 1), repeat=4))


@lru_cache(None)
def output_edges(state, output):
    """Forget the source symbol, retaining every exact inward carry."""
    return tuple(sorted({target for symbol in range(7)
                         for value, target in row_edges(state, symbol) if value == output}))


def twos_frontiers():
    current, frontiers = frozenset(ROOTS), []
    while current not in frontiers:
        frontiers.append(current)
        current = frozenset(target for q in current for target in output_edges(q, 2))
    return tuple(frontiers), frontiers.index(current)


@lru_cache(None)
def image_dfa():
    """A deterministic radial recognizer with separate parity labels.

    The Boolean records whether the most recently read pair can be the
    odd source's central closure. Empty normalized output is exceptional.
    """
    start = (frozenset(F), True, True)
    states, index, rows = [start], {start: 0}, []
    for carries, even, first in states:
        row = []
        for symbol in range(7):
            if first and symbol == 2:
                target = (frozenset(), False, False)
            else:
                following = frozenset(q1 for q in carries for q1 in output_edges(q, symbol))
                terminal = any(close(q, digit) == symbol for q in carries for digit in range(4))
                target = (following, terminal, False)
            if target not in index:
                index[target] = len(states)
                states.append(target)
            row.append(index[target])
        rows.append(tuple(row))
    even = tuple(state[1] for state in states)
    odd = tuple(tuple(d for d in range(4) if any(close(q, None) == d for q in state[0]))
                for state in states)
    return tuple(states), tuple(rows), even, odd


def accepts(pairs, center=None):
    pairs = tuple(pairs)
    realize(pairs, center)
    _, rows, even, odd = image_dfa()
    state = 0
    for symbol in pairs:
        state = rows[state][symbol]
    return even[state] if center is None else center in odd[state]


def preimage_with_padding(pairs, center=None, padding=3):
    """Construct a finite source of Q with radial output 2^padding C.

    Return None if no such radial preimage exists. This also checks the
    central closure, including all sources shorter than one radial pair.
    """
    pairs = tuple(pairs)
    realize(pairs, center)
    if type(padding) is not int or padding < 0:
        raise ValueError('padding must be a nonnegative integer')
    outputs = (2,)*padding+pairs
    if center is None and not outputs:
        return None  # No Q image has retained width zero.
    body = outputs if center is not None else outputs[:-1]
    paths = {q: () for q in ROOTS}
    for output in body:
        following = {}
        for q, path in sorted(paths.items()):
            for symbol in range(7):
                for value, target in row_edges(q, symbol):
                    if value == output:
                        following.setdefault(target, path+(symbol,))
        paths = following
    for q, path in sorted(paths.items()):
        if center is not None:
            if close(q, None) == center:
                return realize(path, None)
        else:
            for digit in range(4):
                if close(q, digit) == outputs[-1]:
                    return realize(path, digit)
    return None


def controls(maximum_width=10):
    """Complete bounded converse controls, with literal replay of witnesses."""
    rows = []
    for width in range(maximum_width+1):
        digest, count = sha256(), 0
        for code in range(7**(width//2)*4**(width % 2)):
            pairs, center = decode(code, width)
            accepted = accepts(pairs, center)
            normalized = not pairs or pairs[0] != 2
            witness = preimage_with_padding(pairs, center)
            assert accepted == (normalized and witness is not None)
            if accepted:
                output = q_step(*witness)
                assert output is not None
                assert radial(*output) == ((2,)*3+pairs, center)
                assert witness[1] == width+5
                count += 1
            digest.update((json.dumps([code, accepted], separators=(',', ':'))+'\n').encode())
        rows.append({'width': width, 'radial_sources': 7**(width//2)*4**(width % 2),
                     'accepted': count, 'decision_sha256': digest.hexdigest()})
    return rows


def prefix_rank_obstruction():
    """Two exact image-source transitions prohibit a radius-three strict rank."""
    result = []
    for pairs in ((1, 4, 1, 4), (1, 4, 0, 2, 1)):
        source = realize(pairs)
        first = q_step(*source)
        second = q_step(*first)
        output_pairs, center = radial(*second)
        assert output_pairs[0] == 2 and output_pairs[1] != 2
        target_pairs = output_pairs[1:]
        assert accepts(pairs) and accepts(target_pairs, center)
        result.append({'source_pairs': pairs, 'source_center': None,
                       'canonical_source': source, 'first_Q': first, 'second_Q': second,
                       'target_pairs': target_pairs, 'target_center': center,
                       'image_predecessor_with_three_pairs': preimage_with_padding(pairs)})
    assert [(r['source_pairs'][:3], r['target_pairs'][:3]) for r in result] == [
        ((1, 4, 1), (1, 4, 0)), ((1, 4, 0), (1, 4, 1))]
    return result


def build_certificate():
    frontiers, repeat = twos_frontiers()
    states, transitions, even, odd = image_dfa()
    witness_pairs = (0, 4, 0, 2)
    witnesses = [preimage_with_padding(witness_pairs, padding=k) for k in range(4)]
    assert witnesses[:3] == [None]*3 and witnesses[3] is not None
    return {
        'schema': 'quaternary-normalized-images-v1', 'base': 4, 'map': 'Q',
        'language_is_radial_not_literal': True,
        'all_width_exact_normalized_image_language': True,
        'universal_padding_pairs': 3, 'universal_padding_pairs_is_sharp': True,
        'witness_source_width': 'target_width+5',
        'all_normalized_cycles_are_fixed_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'twos_frontiers': [sorted(row) for row in frontiers], 'repeat_frontier': repeat,
        'saturated_carries': F,
        'dfa': {'states': [{'carries': sorted(row[0]), 'even': row[1], 'initial': row[2]}
                           for row in states], 'transitions': transitions,
                'even_acceptance': even, 'odd_accepting_digits': odd, 'state_count': len(states)},
        'sharpness': {'target_pairs': witness_pairs, 'target_center': None,
                      'preimages_for_padding_zero_through_three': witnesses,
                      'three_padding_image': q_step(*witnesses[3])},
        'prefix_rank_obstruction': prefix_rank_obstruction(),
        'controls': controls(),
    }
