"""Base-independent residue strips for repeated odd-base Q predecessors.

The exact second-predecessor NFA is linear in stationary word length.
No temporal rank bound or finite-center realizability is asserted.
"""
from collections import defaultdict
from itertools import product

from .auxiliary_stationary_rays import root_cycle


ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))


def rho(state):
    return state[4]+state[2]-state[3]


def residue_lifts(base, residue):
    """All normalized pending values in [-1,b] of one residue modulo b+1."""
    if not 0 <= residue <= base:
        raise ValueError('residue outside the canonical interval')
    return (-1, base) if residue == base else (residue,)


def candidate_states(base, residue):
    return tuple((a, d, e, f, r-e+f)
                 for r in residue_lifts(base, residue)
                 for a, d, e, f in product((0, 1), repeat=4)
                 if 0 <= r-e+f < base)


def inverse_edges(base, state, output):
    """Solve from the normalized residue, using rigidity in the strip interior."""
    if type(base) is not int or base < 3 or base % 2 == 0:
        raise ValueError('an odd base at least three is required')
    if not 0 <= output <= 2*base-2:
        return ()
    a, d, e, f, pending = state
    previous = rho(state)
    residue = (output-previous) % (base+1)
    answer = set()
    for following in residue_lifts(base, residue):
        E = f+(following+previous-output)//(base+1)
        if E not in (0, 1):
            continue
        if 1 <= following <= base-2:
            if E != f:
                continue
            choices = ((d, (following-a) % 2, F) for F in (0, 1))
        else:
            choices = product((0, 1), repeat=3)
        for A, D, F in choices:
            twice = following-a-D+base*(A+d+f)-E
            if twice % 2:
                continue
            symbol = twice//2
            low_first = symbol+a-base*A
            high_first = symbol+D-base*d
            low = low_first+high_first+e-base*E
            next_pending = following-E+F
            if not (0 <= symbol <= 2*base-2 and
                    all(0 <= digit < base for digit in
                        (low_first, high_first, low, next_pending))):
                continue
            assert low+pending == output
            assert next_pending == low_first+high_first+F-base*f
            answer.add((symbol, (A, D, E, F, next_pending)))
    return tuple(sorted(answer))


def fixed_word_graph(base, word):
    """At most sixteen reachable states per phase for a fixed output word."""
    layers, edges, residues = [list(ROOTS)], [], [1]
    for output in word:
        records, targets = [], set()
        for source, state in enumerate(layers[-1]):
            for symbol, target in inverse_edges(base, state, output):
                targets.add(target)
                records.append((source, symbol, target))
        following = sorted(targets)
        index = {state: j for j, state in enumerate(following)}
        edges.append(sorted((source, symbol, index[target])
                            for source, symbol, target in records))
        layers.append(following)
        residues.append((output-residues[-1]) % (base+1))
        assert len(following) <= 16
        assert all(rho(state) % (base+1) == residues[-1] for state in following)
    return {'base': base, 'word': list(word), 'layers': layers,
            'edges': edges, 'residues': residues}


def height_interval(previous, reference_high):
    lower, upper = previous
    return reference_high-1-upper, reference_high-lower


def defect_heights(base, reference_rho, residue):
    """Return modulus and residue for a defect height, or None if impossible."""
    if residue not in (0, base-1, base):
        raise ValueError('a defect residue is required')
    m = base//2
    difference = residue-reference_rho
    if m % 2:
        modulus = base+1
        return modulus, m*difference % modulus
    if difference % 2:
        return None
    modulus = m+1
    return modulus, -difference % modulus


def second_predecessor_graph(base, avoid_stationary=False):
    """Recognize Pre(Pre(S)), optionally excluding S as the intermediate word.

    State: alternating bit height, last two target bits, inverse carry state,
    and an optional changed flag. All terminal carry states are allowed.
    """
    walk = root_cycle(base)
    m, length = base//2, len(walk)
    critical = {i: row['state'][0] for i, row in enumerate(walk)
                if row['second_sum'] == base-1}
    layers = [[(0, (), state, False) for state in ROOTS]]
    edges, intervals = [], [(0, 0)]
    for i, row in enumerate(walk):
        records, targets = [], set()
        d, stationary = row['state'][1], row['input_symbol']
        for source, (height, history, state, changed) in enumerate(layers[-1]):
            for bit in (0, 1):
                if i-1 in critical:
                    left, middle = history
                    if critical[i-1] == 0 and middle and not (left and bit):
                        continue
                    if critical[i-1] == 1 and not middle and (left or bit):
                        continue
                epsilon = bit+d-1
                output = stationary+m*epsilon
                following_height = epsilon-height
                flag = avoid_stationary and (changed or epsilon != 0)
                for symbol, target in inverse_edges(base, state, output):
                    key = (following_height, (history+(bit,))[-2:], target, flag)
                    targets.add(key)
                    records.append((source, symbol, bit, key))
        following = sorted(targets)
        index = {state: j for j, state in enumerate(following)}
        edges.append(sorted((source, symbol, bit, index[target])
                            for source, symbol, bit, target in records))
        layers.append(following)
        intervals.append(height_interval(intervals[-1], d))
        lo, hi = intervals[-1]
        assert hi-lo == i+1
        rr = row['target_state'][4]+row['target_state'][1]-row['target_state'][0]
        for height, _, state, _ in following:
            assert lo <= height <= hi
            assert rho(state) % (base+1) == (rr+m*height) % (base+1)
        assert all(height in (-1, 0, 1) for height, _, _, _ in following)
        assert len(following) <= (384 if avoid_stationary else 192)
    accepting = [i for i, state in enumerate(layers[-1])
                 if not avoid_stationary or state[-1]]
    return {'base': base, 'pattern': [row['input_symbol'] for row in walk],
            'critical_sites': sorted(critical.items()), 'layers': layers,
            'edges': edges, 'accepting': accepting, 'height_intervals': intervals,
            'avoids_stationary_intermediate': avoid_stationary,
            'total_state_bound': (384 if avoid_stationary else 192)*(length+1),
            'height_bound': [-1, 1]}


def language_root(graph, dag):
    """Determinize the finite layered NFA into the supplied canonical language DAG."""
    accepting = set(graph['accepting'])
    following = [int(i in accepting) for i in range(len(graph['layers'][-1]))]
    for phase in range(len(graph['edges'])-1, -1, -1):
        outgoing = [defaultdict(int) for _ in graph['layers'][phase]]
        for source, symbol, _, target in graph['edges'][phase]:
            outgoing[source][symbol] = dag.union(outgoing[source][symbol], following[target])
        following = [dag.node(row.items()) for row in outgoing]
    result = 0
    for node in following:
        result = dag.union(result, node)
    return result


def switching_witness(graph, kind):
    """An accepted path through a selected first- or second-carry switch, if any."""
    if kind not in ('first', 'second'):
        raise ValueError('switch kind must be first or second')
    live = [None]*(len(graph['layers']))
    live[-1] = {i: None for i in graph['accepting']}
    for phase in range(len(graph['edges'])-1, -1, -1):
        live[phase] = {}
        for edge in graph['edges'][phase]:
            if edge[-1] in live[phase+1]:
                live[phase].setdefault(edge[0], edge)
    parents = [{i: None for i in range(len(graph['layers'][0]))}]
    selected = None
    for phase, edges in enumerate(graph['edges']):
        following = {}
        for edge in edges:
            source, _, _, target = edge
            if source not in parents[-1]:
                continue
            following.setdefault(target, edge)
            old = graph['layers'][phase][source][2]
            new = graph['layers'][phase+1][target][2]
            switched = new[0] != old[1] if kind == 'first' else new[2] != old[3]
            if selected is None and switched and target in live[phase+1]:
                selected = phase, edge
        parents.append(following)
    if selected is None:
        return None
    phase, edge = selected
    path, source = [edge], edge[0]
    for earlier in range(phase-1, -1, -1):
        previous = parents[earlier+1][source]
        path.append(previous)
        source = previous[0]
    path.reverse()
    target = edge[-1]
    for later in range(phase+1, len(graph['edges'])):
        following = live[later][target]
        path.append(following)
        target = following[-1]
    states = [graph['layers'][0][path[0][0]]]
    states += [graph['layers'][i+1][e[-1]] for i, e in enumerate(path)]
    walk = root_cycle(graph['base'])
    outputs = [row['input_symbol']+(graph['base']//2)*(edge[2]+row['state'][1]-1)
               for row, edge in zip(walk, path)]
    return {'kind': kind, 'switch_phase': phase, 'input_word': [e[1] for e in path],
            'intermediate_word': outputs, 'bits': [e[2] for e in path],
            'states': states,
            'defect_phases': [i for i, state in enumerate(states[1:])
                              if rho(state[2]) % (graph['base']+1)
                              in (0, graph['base']-1, graph['base'])]}
