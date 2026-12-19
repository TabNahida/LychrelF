"""Exact third/deeper prefix products and counterexamples to inherited strips."""
from collections import defaultdict

from .auxiliary_stationary_rays import root_cycle, q_step, radial_prefix
from .critical_odd_growth import counterexample
from .odd_repeated_preimage_strips import second_predecessor_graph, inverse_edges

ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))


def coaccessible(graph):
    live = [set() for _ in graph['layers']]
    live[-1] = set(graph['accepting'])
    for i in range(len(graph['edges'])-1, -1, -1):
        live[i] = {source for source, _, _, target in graph['edges'][i]
                   if target in live[i+1]}
    return live


def lift_graph(base, graph):
    """Recognize Pre(L(graph) minus {S}), retaining all final carry states."""
    live = coaccessible(graph)
    layers = [sorted((state, carry, False) for state in live[0] for carry in ROOTS)]
    edges = []
    for i, previous in enumerate(graph['edges']):
        by_source = defaultdict(set)
        for source, output, _, target in previous:
            if target in live[i+1]:
                by_source[source].add((output, target))
        targets, records = set(), set()
        for source, (old, carry, changed) in enumerate(layers[-1]):
            for output, following in by_source[old]:
                for symbol, target in inverse_edges(base, carry, output):
                    key = (following, target, changed or output != graph['pattern'][i])
                    targets.add(key)
                    records.add((source, symbol, output, key))
        following = sorted(targets)
        index = {state: j for j, state in enumerate(following)}
        edges.append(sorted((source, symbol, output, index[target])
                            for source, symbol, output, target in records))
        layers.append(following)
    accepted = set(graph['accepting'])
    return {'layers': layers, 'edges': edges,
            'accepting': [i for i, (old, _, changed) in enumerate(layers[-1])
                          if changed and old in accepted],
            'pattern': graph['pattern']}


def chain(base, maximum_depth):
    graphs = {2: second_predecessor_graph(base, True)}
    for depth in range(3, maximum_depth+1):
        graphs[depth] = lift_graph(base, graphs[depth-1])
    return graphs


def event_witness(base, graphs, depth, event):
    """Return a complete accepted space-time prefix path through an event."""
    graph = graphs[depth]
    walk = root_cycle(base)
    live = coaccessible(graph)
    parents = [{i: None for i in range(len(graph['layers'][0]))}]
    selected = None
    modulus, half = 2*base+7, base//2
    allowed = {sign*x % modulus for sign in (-1, 1) for x in (3, 5, 6, 7, 9, 11)}
    for i, edges in enumerate(graph['edges']):
        following = {}
        reference = walk[(i+1) % len(walk)]
        ref = reference['state']
        reference_rho = ref[4]+ref[1]-ref[0]
        code = 4*reference['coordinate'] % modulus
        for edge in edges:
            source, _, _, target = edge
            following.setdefault(target, edge)
            old, new = graph['layers'][i][source][1], graph['layers'][i+1][target][1]
            normalized = new[4]+new[2]-new[3]
            bad_height = (normalized-reference_rho) % (base+1) not in (0, half, base+1-half)
            switched = new[0] != old[1] or new[2] != old[3]
            hit = bad_height if event == 'three_height_failure' else switched and code not in allowed
            if selected is None and hit and target in live[i+1]:
                selected = i, edge
        parents.append(following)
    if selected is None:
        return None
    phase, edge = selected
    path, source = [edge], edge[0]
    for i in range(phase-1, -1, -1):
        previous = parents[i+1][source]
        path.append(previous)
        source = previous[0]
    path.reverse()
    target = edge[-1]
    for i in range(phase+1, len(graph['edges'])):
        following = next(e for e in graph['edges'][i] if e[0] == target and e[-1] in live[i+1])
        path.append(following)
        target = following[-1]
    words, carries = [], []
    for current_depth in range(depth, 2, -1):
        current, lower = graphs[current_depth], graphs[current_depth-1]
        words.append([edge[1] for edge in path])
        indices = [path[0][0]]+[edge[-1] for edge in path]
        states = [current['layers'][i][index] for i, index in enumerate(indices)]
        carries.append([state[1] for state in states])
        lower_path = []
        for i, edge in enumerate(path):
            a, z = states[i][0], states[i+1][0]
            lower_path.append(next(e for e in lower['edges'][i]
                                   if e[0] == a and e[1] == edge[2] and e[-1] == z))
        path = lower_path
    second = graphs[2]
    words.append([edge[1] for edge in path])
    indices = [path[0][0]]+[edge[-1] for edge in path]
    carries.append([second['layers'][i][index][2] for i, index in enumerate(indices)])
    bits = [edge[2] for edge in path]
    words.append([row['input_symbol']+half*(bit+row['state'][1]-1)
                  for bit, row in zip(bits, walk)])
    words.append([row['input_symbol'] for row in walk])
    last_carries = []
    for i in range(len(walk)+1):
        row = walk[i % len(walk)]
        c, d, _, _, k = row['state']
        r = k+d-c
        e, f = (1 if i == 0 else bits[i-1]), (bits[i] if i < len(bits) else 0)
        last_carries.append((c, d, e, f, r-e+f))
    carries.append(last_carries)
    return {'base': base, 'depth': depth, 'event': event, 'phase': phase,
            'words': words, 'carry_rows': carries,
            'necessary_prefix_path_only': True, 'finite_center_realizability_asserted': False}


def literal_carry_row(value, width, base, pairs):
    digits = [value//base**i % base for i in range(width)]
    first_carries, first = [0], []
    for i in range(width):
        carry, digit = divmod(digits[i]+digits[width-1-i]+first_carries[-1], base)
        first_carries.append(carry)
        first.append(digit)
    assert first_carries[-1] == 0
    second_carries, second = [1], []
    for i in range(width):
        carry, digit = divmod(first[i]+first[width-1-i]+second_carries[-1], base)
        second_carries.append(carry)
        second.append(digit)
    second.append(second_carries[-1])
    return [(first_carries[i], first_carries[width-i], second_carries[i],
             second_carries[width-i], second[width-i]) for i in range(pairs+1)]


def literal_three_height_counterexample():
    old = counterexample()
    states = old['states'][3:]
    base, walk = 51, root_cycle(51)
    length, m = len(walk), 25
    words = [radial_prefix(value, width, base, length) for value, width in states]
    assert words[-1] == [row['input_symbol'] for row in walk]
    assert all(word != words[-1] for word in words[:-1])
    carries = [literal_carry_row(value, width, base, length) for value, width in states[:-1]]
    failures = []
    for i, state in enumerate(carries[0][1:]):
        ref = walk[(i+1) % length]['state']
        r = ref[4]+ref[1]-ref[0]
        normalized = state[4]+state[2]-state[3]
        delta = (normalized-r) % (base+1)
        if delta not in (0, m, base+1-m):
            failures.append({'phase': i, 'reference_rho': r, 'rho': normalized,
                             'residue_difference': delta})
    assert failures and failures[0] == {'phase': 26, 'reference_rho': 25,
                                      'rho': 13, 'residue_difference': 40}
    for state, following in zip(states, states[1:]):
        assert q_step(*state, base) == following
    return {'base': base, 'states': states, 'words': words, 'carry_rows': carries,
            'height_failures': failures, 'source_width': 74,
            'maps_to_first_stationary_prefix': 3, 'literal_finite_orbit': True,
            'infinite_survival_asserted': False}
