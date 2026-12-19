"""Exact critical-pulse reduction for complete even-half second preimages."""
from collections import defaultdict
from itertools import product

from .auxiliary_stationary_rays import root_cycle
from .odd_depth_transfer_invariants import build_chain, live_layers, normalized
from .odd_live_preimage_strips import aligned_second_predecessor_graph


def critical_sites(base):
    return [(i, 2*row['state'][0]-1) for i, row in enumerate(root_cycle(base))
            if row['second_sum'] == base-1]


def pulse_patterns(base):
    """The possible intermediate words in a complete two-preimage chain."""
    if base <= 5 or base % 4 != 1:
        raise ValueError('a stationary-positive base equal to one modulo four above five is required')
    walk = root_cycle(base)
    sites = critical_sites(base)
    rows = []
    for chosen in product((False, True), repeat=len(sites)):
        heights = [0]*(len(walk)+1)
        word = [r['input_symbol'] for r in walk]
        for take, (phase, sign) in zip(chosen, sites):
            if take:
                heights[phase] = sign
                word[phase-1] += (base//2)*sign
                word[phase] += (base//2)*sign
        carries, inputs = [(0, 0, 1, 1, 1)], []
        for phase, row in enumerate(walk):
            c, d = row['state'][:2]
            target = row['target_state']
            dd = target[1]
            r = target[4]+dd-d
            rho = r+(base//2)*heights[phase+1]
            x = (rho-c-dd+2*base*d+base-1)//2
            carries.append((d, dd, 1, 1, rho))
            inputs.append(x)
        rows.append({'selected_critical_phases': [i for take, (i, _) in zip(chosen, sites) if take],
                     'intermediate_word': word, 'heights': heights,
                     'predecessor_word': inputs, 'second_carries': carries})
    return rows


def projected_intermediate_root(base, graph, dag):
    """Project the full second-preimage NFA to its intermediate output word."""
    walk = root_cycle(base)
    accepted = set(graph['accepting'])
    following = [int(i in accepted) for i in range(len(graph['layers'][-1]))]
    for phase in range(len(graph['edges'])-1, -1, -1):
        outgoing = [defaultdict(int) for _ in graph['layers'][phase]]
        row = walk[phase]
        for source, _, bit, target in graph['edges'][phase]:
            output = row['input_symbol']+(base//2)*(bit+row['state'][1]-1)
            outgoing[source][output] = dag.union(outgoing[source][output], following[target])
        following = [dag.node(row.items()) for row in outgoing]
    root = 0
    for node in following:
        root = dag.union(root, node)
    return root


def control(base):
    from .critical_odd_growth import LanguageDAG
    graph = aligned_second_predecessor_graph(base)
    patterns = pulse_patterns(base)
    dag = LanguageDAG(base)
    expected = 0
    for row in patterns:
        expected = dag.union(expected, dag.singleton(row['intermediate_word']))
    actual = projected_intermediate_root(base, graph, dag)
    assert actual == expected
    live = live_layers(graph)
    sites = dict(critical_sites(base))
    for phase, layer in enumerate(graph['layers']):
        for index in live[phase]:
            h = layer[index][0]
            assert h == 0 or h == sites.get(phase)
    result = {'base': base, 'pair_count': len(graph['pattern']),
              'critical_sites': list(sites.items()), 'projected_words': dag.count(actual),
              'pulse_patterns': patterns}
    for name in ('union', 'difference', 'count', 'preimage', 'finite_preimage'):
        getattr(LanguageDAG, name).cache_clear()
    return result


def quotient_defect_witness(base=1205):
    """A reachable odd third-height prefix with nonzero integer lift quotient."""
    graphs = build_chain(base, 3, True)
    graph, lower = graphs[3], graphs[2]
    walk = root_cycle(base)
    parents = [{i: None for i in range(len(graph['layers'][0]))}]
    selected = None
    for phase, edges in enumerate(graph['edges']):
        following = {}
        ref = walk[phase]['target_state']
        r = ref[4]+ref[1]-ref[0]
        for edge in edges:
            if edge[0] not in parents[-1]:
                continue
            following.setdefault(edge[-1], edge)
            state = graph['layers'][phase+1][edge[-1]]
            if state[2] % 2 and normalized(state[1]) != r+(base//4)*state[2]:
                selected = phase+1, edge[-1]
                break
        parents.append(following)
        if selected:
            break
    assert selected
    length, index = selected
    path = []
    for phase in range(length-1, -1, -1):
        edge = parents[phase+1][index]
        path.append(edge)
        index = edge[0]
    path.reverse()
    states = [graph['layers'][0][index]]+[graph['layers'][i+1][edge[-1]] for i, edge in enumerate(path)]
    lower_edges = []
    for phase, edge in enumerate(path):
        a, z = states[phase][0], states[phase+1][0]
        lower_edges.append(next(item for item in lower['edges'][phase]
                                if item[0] == a and item[-1] == z and item[1] == edge[2]))
    live = live_layers(lower)
    index = states[-1][0]
    for phase in range(length, len(walk)):
        edge = next(item for item in lower['edges'][phase] if item[0] == index and item[-1] in live[phase+1])
        lower_edges.append(edge)
        index = edge[-1]
    lower_states = [lower['layers'][0][states[0][0]]]+[
        lower['layers'][i+1][edge[-1]] for i, edge in enumerate(lower_edges)]
    last = states[-1]
    ref = walk[length-1]['target_state']
    r = ref[4]+ref[1]-ref[0]
    quotient = (normalized(last[1])-r-(base//4)*last[2])//(base+1)
    return {'base': base, 'prefix_length': length, 'reference_r': r,
            'height': last[2], 'actual_normalized_carry': normalized(last[1]),
            'naive_exact_normalized_carry': r+(base//4)*last[2], 'lift_quotient': quotient,
            'outer_input_prefix': [e[1] for e in path],
            'outer_carries': [s[1] for s in states],
            'lower_input_word': [e[1] for e in lower_edges],
            'lower_bit_word': [e[2] for e in lower_edges],
            'lower_states': lower_states,
            'lower_path_complete_and_avoids_S': True,
            'outer_complete_path_asserted': False,
            'finite_center_realizability_asserted': False,
            'complete_third_avoiding_accepting_states': len(graph['accepting'])}
