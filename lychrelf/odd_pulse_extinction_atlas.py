"""Exact boundary-free pulse occupancy dynamics and short extinction words.

This is a local finite-state reduction. Reference-word encounter and uniform
extinction are not asserted. See docs/odd-pulse-extinction-atlas.md.
"""
from itertools import product

TRANSITIONS = {
    'F': {'a': 'L', 'b': 'F', 'c': 'F', 'd': 'U'},
    'L': {'a': 'L', 'b': 'F', 'c': 'U', 'd': None},
    'U': {'a': None, 'b': 'L', 'c': 'F', 'd': 'U'},
}


def classify_constant(half, residue, constant):
    """Return one of four interior labels, or B for a first boundary hit."""
    if type(half) is not int or half < 2:
        raise ValueError('the half-base must be an integer at least two')
    if type(residue) is not int or not 1 <= residue < half:
        raise ValueError('the residue must be strictly between zero and m')
    if type(constant) is not int or not (0 <= constant < half or 2*half+1 <= constant <= 3*half):
        raise ValueError('the constant must belong to a legal low or high band')
    if constant < half:
        return 'a' if constant <= residue-2 else 'b' if constant >= residue+1 else 'B'
    return 'c' if constant <= residue+2*half-1 else 'd' if constant >= residue+2*half+2 else 'B'


def occupancy(half, values):
    values = set(values)
    if not values:
        return None, None
    residues = {value % half for value in values}
    if len(residues) != 1:
        raise ValueError('a common residue is required')
    residue = residues.pop()
    if not 1 <= residue < half:
        raise ValueError('a nonzero residue is required before the first boundary')
    levels = frozenset((value-residue)//half for value in values)
    states = {frozenset((0,)): 'L', frozenset((1,)): 'U', frozenset((0, 1)): 'F'}
    if levels not in states:
        raise ValueError('the levels must be a nonempty subset of zero and one')
    return residue, states[levels]


def advance(half, residue, state, constant):
    if state not in TRANSITIONS:
        raise ValueError('the occupancy must be L, U, or F')
    label = classify_constant(half, residue, constant)
    if label == 'B':
        return {'label': label, 'first_boundary': True, 'residue': None, 'state': None}
    following = TRANSITIONS[state][label]
    following_residue = (constant-residue) % half
    assert 1 <= following_residue < half
    return {'label': label, 'first_boundary': False,
            'residue': following_residue if following else None, 'state': following}


def first_excursion_words(length):
    """All F-to-empty words of this length with no intervening F or empty."""
    if type(length) is not int or length < 1:
        raise ValueError('a positive integer length is required')
    result = []
    for letters in product('abcd', repeat=length):
        state = 'F'
        for index, letter in enumerate(letters):
            state = TRANSITIONS[state][letter]
            if index < length-1 and state in ('F', None):
                break
        else:
            if state is None:
                result.append(''.join(letters))
    return result


def terminal_excursion(states, labels):
    """Retain the suffix from the last full occupancy before extinction."""
    if len(states) != len(labels) or not labels:
        raise ValueError('one nonempty source state is required per label')
    index = max((i for i, state in enumerate(states) if state == 'F'), default=0)
    state = states[index]
    for offset, letter in enumerate(labels[index:]):
        state = TRANSITIONS[state][letter]
        if state is None and offset != len(labels[index:])-1:
            raise ValueError('extinction occurred before the final supplied label')
    if state is not None:
        raise ValueError('the word does not end in extinction')
    return {'start_index': index, 'initial_state': states[index],
            'word': ''.join(labels[index:]), 'source_states': ''.join(states[index:])}
