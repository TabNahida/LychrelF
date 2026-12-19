"""Arbitrarily wide finite sources realizing the three-map base-767 delay."""
from itertools import product

from .auxiliary_stationary_rays import q_step, root_cycle, radial_prefix
from .critical_odd_growth import LanguageDAG
from .stationary_plateau_buffers import transitions

BASE = 767
PAIRS = (381,771,373,786,343,846,223,1085,896,123,136,111,161,
    61,260,1012,1041,982,1100,865,185,12,358,817,281,969,
    1127,811,292,948,20,341,851,213,1105,856,202,1127,812,
    290,952,12,357,819,277,977,1111,843,228,1075,916,83,
    215,1102,1053,862,1053,862,96,859,104,842,139,771,91,100)
ROOTS = ((0,0,1,0,0), (0,0,1,1,1))


def advance(stack, symbol):
    paths = [((), ())]
    for q in stack:
        paths = [(states+(target,), outputs+(out,))
                 for states, outputs in paths
                 for out, target in transitions(BASE, q, outputs[-1] if outputs else symbol)]
    return paths


def close(q, center):
    c,d,e,f,p = q
    if center is None:
        return [((), p)] if c == d and e == f else []
    first = 2*center+c-BASE*d
    low = 2*first+e-BASE*f
    return [((low+p,), None)] if 0 <= first < BASE and 0 <= low < BASE else []


def accepts(stack, center):
    words = {((), center)}
    for q in stack:
        following = set()
        for pairs, middle in words:
            paths = {(q, ())}
            for symbol in pairs:
                paths = {(target, output+(out,)) for carry, output in paths
                         for out, target in transitions(BASE, carry, symbol)}
            for carry, output in paths:
                for ending, new_middle in close(carry, middle):
                    following.add((output+ending, new_middle))
        words = following
    return bool(words)


def family_certificate():
    pattern = tuple(row['input_symbol'] for row in root_cycle(BASE))
    assert len(PAIRS) == len(pattern) == 66 and PAIRS != pattern
    states = {(stack, 0) for stack in product(ROOTS, repeat=3)}
    layers = [sorted(states)]
    for symbol, wanted in zip(PAIRS, pattern):
        states = {(following, mask | int(outputs[0] != wanted) | 2*int(outputs[1] != wanted))
                  for stack, mask in states for following, outputs in advance(stack, symbol)
                  if outputs[2] == wanted}
        layers.append(sorted(states))
    assert {mask for _, mask in states} == {3}
    current = {stack for stack, mask in states if mask == 3}
    seen, unary = {}, []
    while True:
        key = tuple(sorted(current))
        unary.append({'states': key, 'even_acceptance': any(accepts(q, None) for q in current),
                      'odd_142_acceptance': any(accepts(q, 142) for q in current)})
        if key in seen:
            repeat = seen[key]
            break
        seen[key] = len(unary)-1
        current = {following for stack in current for following, _ in advance(stack, 284)}
    assert repeat == 4 and len(unary) == 6
    assert not unary[0]['even_acceptance'] and unary[0]['odd_142_acceptance']
    assert all(row['even_acceptance'] and row['odd_142_acceptance'] for row in unary[1:])
    return {'stationary_pattern': pattern, 'source_outer_pairs': PAIRS,
            'repeated_center_digit': 142, 'prefix_layers': layers,
            'unary_layers': unary, 'repeat_from': repeat, 'repeat_at': len(unary)-1,
            'all_positive_center_lengths_first_enter_S_at_time_three': True}


def minimal_width_certificate():
    dag = LanguageDAG(BASE)
    pattern = [row['input_symbol'] for row in root_cycle(BASE)]
    horizons, reached = [], 0
    for t in range(4):
        width, target = 132+t, 1
        if width % 2:
            target = dag.node((x, target) for x in range(BASE))
        for _ in range(width//2-66):
            target = dag.node((x, target) for x in range(2*BASE-1))
        for x in reversed(pattern):
            target = dag.node(((x, target),))
        chain = [target]
        for w in range(width-1, 131, -1):
            target = dag.finite_preimage(target, w)
            chain.append(target)
        first = dag.difference(target, reached)
        reached = dag.union(reached, target)
        horizons.append({'time': t, 'chain': chain, 'first_entry_root': first,
                         'first_entry_count': dag.count(first)})
    assert horizons[-1]['first_entry_root'] == 0
    nodes, ids = dag.export([root for row in horizons for root in row['chain']]
                            + [row['first_entry_root'] for row in horizons])
    for row in horizons:
        row['chain'] = [ids[root] for root in row['chain']]
        row['first_entry_root'] = ids[row['first_entry_root']]
    return {'source_width': 132, 'nodes': nodes, 'horizons': horizons,
            'time_three_first_entry_language_empty': True}


def literal_controls():
    rows = []
    low = [min(x, BASE-1) for x in PAIRS]
    high = [x-y for x,y in zip(PAIRS, low)]
    pattern = [row['input_symbol'] for row in root_cycle(BASE)]
    for m in (1,2,3,4,5,6,7,8,16,31):
        word = low+[142]*m+high[::-1]
        state = (sum(x*BASE**i for i,x in enumerate(word)), len(word))
        trace = [state]
        for _ in range(3):
            state = q_step(*state, BASE)
            assert state is not None
            trace.append(state)
        flags = [radial_prefix(*state, BASE, 66) == pattern for state in trace]
        assert flags == [False, False, False, True]
        rows.append({'center_length': m, 'states': trace, 'S_prefix_flags': flags})
    return rows


def build_certificate():
    return {'schema': 'base767-sharp-delay-v1', 'family': family_certificate(),
            'width132_exclusion': minimal_width_certificate(), 'literal_controls': literal_controls(),
            'minimum_width_realizing_first_S_entry_at_time_three': 133,
            'maximum_entry_delay_three_is_sharp_at_arbitrarily_large_widths': True,
            'infinite_Q_survival_asserted': False, 'ordinary_lychrel_existence_asserted': False}
