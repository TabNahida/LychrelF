"""A first-site pulse seed and its exact one-row continuation relation."""
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json

from .auxiliary_stationary_rays import root_cycle
from .odd_single_critical_depth import add, constant, insert, pull_stack, scale

CONTROL_BASES = (887, 1455, 1983, 2295, 2447, 2703, 2823, 3327,
                 3495, 4191, 4247, 4727, 4911, 5463, 5847, 5927,
                 6015, 7743, 10047)


def normalized(row):
    a, d, e, f, pending = row
    return a, d, e, pending+e-f


def endpoint_exchange(base, value):
    if not -1 <= value <= base:
        return None
    return base if value == -1 else -1 if value == base else value


@lru_cache(None)
def normalized_inverse(base, row, output):
    """All projected edges from the entire legal raw fiber of one row."""
    a, d, e, rho = row
    following = endpoint_exchange(base, output-rho)
    if following is None:
        return ()
    edges = set()
    for f in (0, 1):
        if not 0 <= rho-e+f < base:
            continue
        E = 1 if following == base else 0 if following == -1 else f
        if following == base and f != 0 or following == -1 and f != 1:
            continue
        total = following-E+base*f
        if not 0 <= total+e-base*E < base:
            continue
        if not any(0 <= following-E+F < base for F in (0, 1)):
            continue
        for A, D in product((0, 1), repeat=2):
            twice = total-a-D+base*(A+d)
            if twice % 2:
                continue
            symbol = twice//2
            u, v = symbol+a-base*A, symbol+D-base*d
            if 0 <= symbol <= 2*base-2 and 0 <= u < base and 0 <= v < base:
                edges.add((symbol, (A, D, E, following)))
    return tuple(sorted(edges))


def seed_case(residue):
    """Four columns over every m=64*t+residue >=25, residue=3 mod4."""
    if residue not in range(3, 64, 4):
        raise ValueError('a residue equal to three modulo four is required')
    m, base = (64, residue), (128, 2*residue+1)
    domain = ((25-residue+63)//64, None)
    refs = [tuple(v//4 for v in add(scale(7, m), constant(3))),
            tuple(v//2 for v in add(m, constant(-1))), m,
            constant(0), add(scale(2, m), constant(-1))]
    heights = [0, 0, -1, 0, 0]
    graph = {}
    for f, e, F in product((0, 1), repeat=3):
        stack = ((1, 1, 0, f, add(refs[0], constant(f))),
                 (1, 1, e, F, add(refs[0], constant(F-e))))
        insert(graph, stack, domain)
    layers = [graph]
    for j in range(4):
        output = add(refs[j], refs[j+1], scale(heights[j]+heights[j+1], m))
        following = {}
        for stack, intervals in graph.items():
            for interval in intervals:
                for target, allowed in pull_stack(base, stack, output, interval):
                    insert(following, target, allowed)
        graph = following
        layers.append(graph)
    return {'residue': residue, 'parameter_domain': domain,
            'reference_normalized': refs, 'heights': heights,
            'state_domain_counts': [sum(map(len, layer.values())) for layer in layers],
            'layers': [[{'stack': stack, 'domains': domains}
                        for stack, domains in sorted(layer.items())] for layer in layers]}


def fingerprint(states):
    return {'count': len(states),
            'sha256': sha256(json.dumps(sorted(states), separators=(',', ':')).encode()).hexdigest()}


def pulse_tail_control(base):
    """A selected control; its extinction is not an all-base theorem."""
    walk, m = root_cycle(base), base//2
    sites = [i for i, w in enumerate(walk) if w['second_sum'] == base-1]
    if len(sites) != 2 or (base+5) % 8 != 4:
        raise ValueError('two critical sites and valuation two are required')
    start, stop = sites[0]+2, sites[1]-2
    complement = bool(walk[sites[0]]['state'][0])
    references = []
    for w in walk:
        c, d, e, f, p = w['state']
        r = p+e-f
        references.append((1-c, 1-d, 2*m-r) if complement else (c, d, r))
    assert references[start] == (0, 1, 2*m-1)
    root_states = {((0, 0, 1, 1),)*2}
    prefix = [fingerprint(root_states)]
    for phase in range(start):
        output = walk[phase]['input_symbol']
        if phase in (sites[0]-1, sites[0]):
            output += m*(1 if complement else -1)
        following = set()
        for stack in root_states:
            paths = [((), output)]
            for row in stack:
                paths = [(prefix+(target,), x) for prefix, y in paths
                         for x, target in normalized_inverse(base, row, y)]
            following.update(target for target, _ in paths)
        root_states = following
        prefix.append(fingerprint(root_states))
    if complement:
        root_states = {tuple((1-a, 1-d, 1-e, 2*m-r) for a, d, e, r in stack)
                       for stack in root_states}
    assert root_states == {((0, 0, 1, 2*m-1), (1, 0, e, (m-1)//2)) for e in (0, 1)}
    a, d = 0, 0
    states = {(1, 0, e, (m-1)//2) for e in (0, 1)}
    layers = [{'phase': start, 'inner_first': [a, d],
               'reference': references[start], 'states': sorted(states)}]
    columns = []
    for phase in range(start, stop):
        rho_next = references[phase+1][2]
        A, D = d, (rho_next-a) % 2
        C = (rho_next-a-D)//2+base*d
        outputs = [C, C+m]
        following = {target for row in states for y in outputs
                     for _, target in normalized_inverse(base, row, y)}
        columns.append({'phase': phase, 'outputs': outputs})
        a, d, states = A, D, following
        layers.append({'phase': phase+1, 'inner_first': [a, d],
                       'reference': references[phase+1], 'states': sorted(states)})
        if not states:
            break
    normalized_inverse.cache_clear()
    return {'base': base, 'pair_count': len(walk), 'critical_phases': sites,
            'complement_first_site': complement, 'start_phase': start,
            'target_phase': stop, 'root_to_seed_layers': prefix,
            'columns': columns, 'layers': layers,
            'extinction_phase': layers[-1]['phase'] if not states else None,
            'parameter_sample_is_uniform_proof': False}


def failed_equal_reset():
    base, stop = 887, 22
    walk = root_cycle(base)
    states = {((0, 0, 1, 1),)*3}
    layers = [fingerprint(states)]
    for w in walk[:stop]:
        following = set()
        for stack in states:
            paths = [((), w['input_symbol'])]
            for row in stack:
                paths = [(prefix+(target,), x) for prefix, y in paths
                         for x, target in normalized_inverse(base, row, y)]
            following.update(target for target, _ in paths)
        states = following
        layers.append(fingerprint(states))
    normalized_inverse.cache_clear()
    return {'base': base, 'phase': stop, 'reference_normalized': 121,
            'prefix_layers': layers, 'frontier': sorted(states),
            'outer_offsets': sorted({stack[-1][3]-121 for stack in states})}


def build():
    return {'schema': 'odd-pulse-memory-v1',
            'base_scope': 'stationary-positive odd b>=51, q=2, v2(b+5)=2',
            'uniform_three_history_reduction': True,
            'uniform_four_column_seed': True,
            'uniform_half_period_congruent_two_mod_four': True,
            'exact_tail_from_reset_superset': True,
            'uniform_tail_extinction_asserted': False,
            'uniform_three_row_normalized_reset_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'symbolic_cases': [seed_case(r) for r in range(3, 64, 4)],
            'controls': [pulse_tail_control(base) for base in CONTROL_BASES],
            'failed_equal_reset': failed_equal_reset()}
