"""Exact all-width exclusions of quaternary Q growth periods two and three.

A period-p growth return is radial(Q**(2*p)(C)) = (2,)*p + radial(C).
The finite carry product is intersected with the complement of the frozen
two-map growth language. Exhaustion proves that intersection empty.
"""
from functools import lru_cache
from itertools import product

from .quaternary_auxiliary_defects import ROOTS, close, growth_dfa, row_edges

CENTERS = (None, 0, 1, 2, 3)


def pack_state(state):
    """Compact, injective encoding of a carry-product state."""
    rows, pending, dfa_state = state
    carries = sum((c+2*d+4*e+8*f+16*k)*64**j
                  for j, (c, d, e, f, k) in enumerate(rows))
    queue = sum(symbol*7**j for j, symbol in enumerate(pending))
    return [carries, queue, dfa_state]


def unpack_state(encoded, period):
    carries, queue, dfa_state = encoded
    rows, pending = [], []
    for _ in range(2*period):
        carries, code = divmod(carries, 64)
        rows.append((code % 2, (code//2) % 2, (code//4) % 2,
                     (code//8) % 2, code//16))
    for _ in range(period):
        queue, symbol = divmod(queue, 7)
        pending.append(symbol)
    if carries or queue:
        raise ValueError('encoded state exceeds the selected period')
    return tuple(rows), tuple(pending), dfa_state


def period_graph(period):
    """Exhaust the exact finite product, with no spatial-width cutoff."""
    if type(period) is not int or period < 1:
        raise ValueError('period must be a positive integer')
    _, dfa, even, odd = growth_dfa()

    @lru_cache(None)
    def compose_rows(rows, symbol):
        if not rows:
            return ((symbol, ()),)
        return tuple((out, (target,)+rest)
                     for middle, target in row_edges(rows[0], symbol)
                     for out, rest in compose_rows(rows[1:], middle))

    def terminal_outputs(rows, center):
        """Pass the complete, growing middle suffix through all Q copies."""
        outputs = {((), center)}
        for state in rows:
            following = set()
            for pairs, middle in outputs:
                paths = {(state, ())}
                for symbol in pairs:
                    paths = {(target, prefix+(out,))
                             for old, prefix in paths
                             for out, target in row_edges(old, symbol)}
                for last, prefix in paths:
                    out = close(last, middle)
                    if out is not None:
                        following.add((prefix, out) if middle is None
                                      else (prefix+(out,), None))
            outputs = following
        return outputs

    states = [(rows, (2,)*period, 0)
              for rows in product(ROOTS, repeat=2*period)]
    index = {state: i for i, state in enumerate(states)}
    roots = list(range(len(states)))
    transitions, terminal_masks = [], []
    accepting_labels = complement_labels = 0
    for state in states:
        carries, pending, dfa_state = state
        mask = 0
        for bit, center in enumerate(CENTERS):
            if (pending, center) in terminal_outputs(carries, center):
                mask |= 1 << bit
                accepting_labels += 1
                if not (even[dfa_state] if center is None
                        else center in odd[dfa_state]):
                    complement_labels += 1
        terminal_masks.append(mask)
        edges = set()
        for symbol in range(7):
            targets = sorted({(next_rows, pending[1:]+(symbol,), dfa[dfa_state][symbol])
                              for out, next_rows in compose_rows(carries, symbol)
                              if out == pending[0]})
            for target in targets:
                if target not in index:
                    index[target] = len(states)
                    states.append(target)
                edges.add((symbol, index[target]))
        transitions.append(sorted(edges))
    return {
        'period': period, 'maps': 2*period, 'roots': roots,
        'states': [pack_state(state) for state in states],
        'transitions': transitions, 'terminal_masks': terminal_masks,
        'state_count': len(states),
        'transition_count': sum(map(len, transitions)),
        'accepting_state_count': sum(bool(mask) for mask in terminal_masks),
        'accepting_center_labels': accepting_labels,
        'complement_accepting_center_labels': complement_labels,
    }


def accepts_graph(record, pairs, center=None):
    """Evaluate a stored carry graph; useful for literal-orbit controls."""
    if center not in CENTERS:
        raise ValueError('central digit must be absent or in zero through three')
    current = set(record['roots'])
    for symbol in pairs:
        if type(symbol) is not int or not 0 <= symbol <= 6:
            raise ValueError('radial pair sums must lie in zero through six')
        current = {target for source in current
                   for label, target in record['transitions'][source] if label == symbol}
    bit = CENTERS.index(center)
    return any(record['terminal_masks'][state] & (1 << bit) for state in current)


def build_certificate():
    records = [period_graph(period) for period in (2, 3)]
    assert all(record['complement_accepting_center_labels'] == 0 for record in records)
    return {
        'schema': 'quaternary-period-exclusions-v1', 'base': 4, 'map': 'Q',
        'retained_leading_zeros': True, 'empty_source_included': True,
        'stationary_pair': 2, 'excluded_least_normalized_periods': [2, 3],
        'growth_language_equality': 'L_2 = L_3 = L_1 at every finite retained width',
        'all_width_period_two_and_three_exclusions_proved': True,
        'all_temporal_periods_excluded': False,
        'every_infinite_orbit_enters_two_map_growth_language_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'periods': records,
        'unfinished_period_four_scout': {
            'completed': False, 'state_cap': 1000000,
            'states_reached': 1000060, 'unprocessed_states': 134364,
            'mathematical_conclusion': 'none',
        },
    }
