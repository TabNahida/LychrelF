"""Arithmetic classification of auxiliary Q stationary rays in even bases.

The criterion concerns an exterior carry transducer, not infinite survival
of a finite center. Exact root-return padding and critical-tail escapes are
reported separately.
"""
from collections import deque
from hashlib import sha256
import json
from .stationary_plateau_buffers import transitions
from .stationary_arithmetic_classification import even_states


def classify(base):
    """Stop the signed doubling orbit of ten at an escape, obstruction, or cycle."""
    if type(base) is not int or base < 2 or base % 2:
        raise ValueError('an even integer base at least two is required')
    modulus = 2*base+7
    value, visited, orbit = 10 % modulus, set(), []
    while value not in visited:
        visited.add(value)
        orbit.append(value)
        if value in (1, modulus-1):
            outcome = 'critical_tail_escape'
            break
        if value in (3, modulus-3):
            outcome = 'obstruction'
            break
        value = 2*value % modulus
    else:
        outcome = 'root_cycle'
    return {'base': base, 'modulus': modulus, 'doubling_orbit': orbit,
            'outcome': outcome, 'stationary_ray_exists': outcome != 'obstruction',
            'root_return_selected': outcome == 'root_cycle'}


def fixed_graph(base):
    """Complete stationary relation from both Q boundary roots."""
    if type(base) is not int or base < 2:
        raise ValueError('an integer base at least two is required')
    states = [(0, 0, 1, carry, carry) for carry in (0, 1)]
    index = {state: i for i, state in enumerate(states)}
    edges = []
    for state in states:
        for symbol in range(2*base-1):
            for output, target in transitions(base, state, symbol):
                if output != symbol:
                    continue
                if target not in index:
                    index[target] = len(states)
                    states.append(target)
                edges.append([index[state], index[target], symbol])
    indegree = [0]*len(states)
    outgoing = [[] for _ in states]
    for source, target, _ in edges:
        indegree[target] += 1
        outgoing[source].append(target)
    queue = deque(i for i, degree in enumerate(indegree) if degree == 0)
    removed = 0
    while queue:
        source = queue.popleft()
        removed += 1
        for target in outgoing[source]:
            indegree[target] -= 1
            if indegree[target] == 0:
                queue.append(target)
    return {'base': base, 'states': states, 'starts': [0, 1], 'edges': edges,
            'stationary_ray_exists': removed < len(states),
            'complete': True}


def construct_ray(base):
    """Construct a certified eventually periodic path for every positive base."""
    decision = classify(base)
    if not decision['stationary_ray_exists']:
        raise ValueError('the stationary Q ray is obstructed in this base')
    if base == 2:
        states = [(0, 0, 1, 0, 0), (0, 1, 1, 0, 1), (0, 1, 1, 0, 1)]
        symbols, cycle_start = [0, 1], 1
    else:
        modular_states = even_states(base)
        modulus = 2*base+7
        coordinate = base+6
        states, symbols, visited = [], [], {}
        while coordinate not in visited:
            visited[coordinate] = len(symbols)
            kind, state = modular_states[coordinate]
            states.append(state)
            if coordinate in (1, modulus-1):
                following, symbol = coordinate, base-1
            else:
                following = ((4 if kind in ('E', 'G') else -2)*coordinate) % modulus
                target = modular_states[following][1]
                symbol = base*(1+state[1])-state[4]-1-target[1]
            symbols.append(symbol)
            coordinate = following
        cycle_start = visited[coordinate]
        states.append(modular_states[coordinate][1])
    for source, target, symbol in zip(states, states[1:], symbols):
        assert (symbol, target) in transitions(base, source, symbol)
    assert states[cycle_start] == states[-1]
    assert states[0] in ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))
    assert (cycle_start == 0) == decision['root_return_selected']
    return {'base': base, 'states': states, 'symbols': symbols,
            'prefix': symbols[:cycle_start], 'period': symbols[cycle_start:],
            'cycle_start': cycle_start, 'kind': decision['outcome'],
            'ordinary_lychrel_existence_asserted': False}


def reverse(value, width, base):
    assert 0 <= value < base**width
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = base*result+digit
    return result


def root_padding_constants(base, pattern):
    """Exact block conditions yielding Q(S[c])=S[Q(c)] on the inner domain."""
    length = len(pattern)
    power = base**length
    low = sum(symbol*base**i for i, symbol in enumerate(pattern))
    high = sum(symbol*base**i for i, symbol in enumerate(reversed(pattern)))
    assert 0 <= low < power and 0 <= high < power
    low_output = low+reverse(high, length, base)+1-power
    high_output, remainder = divmod(high+reverse(low, length, base), base)
    assert remainder == 0 and 0 <= low_output < power and 0 <= high_output < power
    assert [(low_output//base**i) % base+(high_output//base**(length-1-i)) % base
            for i in range(length)] == list(pattern)
    return {'base': base, 'pattern': pattern, 'pair_count': length,
            'U': low, 'V': high, 'D': low_output, 'J': high_output,
            'inner_Q_domain_required': True,
            'source_domain_equivalence_asserted': False,
            'outer_overflow_branch_classified': False}


def padding_controls(paddings):
    """Literal controls of each selected padding, including both endpoint splits."""
    rows, digest = [], sha256()
    for record in paddings:
        base, pattern, length = record['base'], record['pattern'], record['pair_count']
        count, excluded = 0, 0
        for width in range(3):
            centers = ([0] if width == 0 else list(range(base)) if width == 1 else
                       [min(s, base-1)+base*max(0, s-base+1) for s in range(2*base-1)])
            for center in centers:
                power = base**width
                inner_first = center+reverse(center, width, base)
                if inner_first >= power:
                    excluded += 1
                    continue
                inner_output = inner_first+reverse(inner_first, width, base)+1
                for split in (0, 1):
                    n = width+2*length
                    value = center*base**length
                    for i, symbol in enumerate(pattern):
                        low = min(symbol, base-1) if split == 0 else max(0, symbol-base+1)
                        value += low*base**i+(symbol-low)*base**(n-1-i)
                    first = value+reverse(value, n, base)
                    assert first < base**n
                    output = first+reverse(first, n, base)+1
                    assert output//base**length % base**(width+1) == inner_output
                    assert [(output//base**i) % base+(output//base**(n-i)) % base
                            for i in range(length)] == list(pattern)
                    digest.update((json.dumps([base,width,center,split,value,output])+'\n').encode())
                    count += 1
        rows.append({'base': base, 'literal_controls': count,
                     'inner_domain_failures_excluded': excluded})
    return {'center_widths': [0, 1, 2], 'endpoint_splits': 2, 'rows': rows,
            'controls': sum(row['literal_controls'] for row in rows),
            'trace_digest_algorithm': 'sha256', 'trace_digest': digest.hexdigest(),
            'all_width_proof_uses_block_algebra': True}


def build_certificate(maximum_base=150):
    decisions = [classify(base) for base in range(2, maximum_base+1, 2)]
    graphs = [fixed_graph(row['base']) for row in decisions]
    assert all(row['stationary_ray_exists'] == graph['stationary_ray_exists']
               for row, graph in zip(decisions, graphs))
    rays = [construct_ray(row['base']) for row in decisions if row['stationary_ray_exists']]
    paddings = [root_padding_constants(ray['base'], ray['period'])
                for ray in rays if ray['cycle_start'] == 0]
    return {'schema': 'auxiliary-even-stationarity-v1',
            'all_even_bases_classified': True, 'criterion_start': 10,
            'criterion_modulus': '2b+7', 'criterion_multiplier': 2,
            'escape_signed_residue': 1, 'obstruction_signed_residue': 3,
            'sufficient_progression': {'residue': 4, 'modulus': 10},
            'all_finite_centers_on_inner_domain_padding_identity': True,
            'critical_tail_rays_used_as_arbitrary_center_buffers': False,
            'ordinary_lychrel_existence_asserted': False,
            'one_fixed_finite_seed_infinite_survival_asserted': False,
            'finite_census': {'maximum_even_base': maximum_base, 'decisions': decisions,
                             'complete_graphs': graphs, 'rays': rays, 'paddings': paddings},
            'padding_controls': padding_controls(paddings),
            'finite_census_used_as_all_base_proof': False}
