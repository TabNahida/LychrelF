"""Uniform odd-pulse obstruction: affine modes and exact finite controls."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
import json

from .auxiliary_stationary_rays import root_cycle
from .odd_noncritical_growth import integer_witness
from .odd_repeated_preimage_strips import ROOTS, fixed_word_graph, inverse_edges
from .odd_rigid_depth_pulses import critical_sites, pulse_patterns
from .odd_rigid_depth_symbolic import add, mul, scalar, sub, equal, reference

MODES = {(0, 0): (-1, 1), (0, 1): (-3, -1),
         (1, 0): (1, 3), (1, 1): (-1, 1)}


def normal_range(value, t):
    return [value, sub(mul(4, t), value)]


def affine_cases():
    """All 96 unbounded normal-mode successors, including impossible ones."""
    t = (1, 0, 0)
    for c, d, dd in product((0, 1), repeat=3):
        _, b, r, rp, common = reference(c, d, dd)
        for height, bit, switch in product(MODES[c, d], (0, 1), (-1, 0, 1)):
            following = 2*(d+bit-1)-height
            rho = add(r, mul(height, t))
            proposed = add(rp, mul(following, t))
            rows = common+normal_range(rho, t)
            rows += (equal(proposed, scalar(-1) if switch == 1 else b)
                     if switch else normal_range(proposed, t))
            if switch == 0 and following in MODES[d, dd]:
                kind = 'normal'
            elif (switch, d, dd, following) in ((1, 0, 0, -1), (-1, 1, 1, 1)):
                kind = 'dead_endpoint'
            elif (switch, d, dd, following) in ((1, 0, 1, -3), (-1, 1, 0, 3)):
                kind = 'forbidden_orbit_landmark'
            else:
                kind = 'excluded'
            yield {'id': [c, d, dd, height, bit, switch],
                   'following_height': following, 'classification': kind,
                   'inequalities': rows}


def elementary_cases():
    """Pulse entry, old-switch boundary, and the two root barriers."""
    t, zero = (1, 0, 0), scalar(0)
    b, modulus = add(mul(4, t), scalar(1)), add(mul(4, t), scalar(2))
    lower = [sub(t, scalar(2))]
    for c, bit, switch in product((0, 1), (0, 1), (-1, 0, 1)):
        height = 2*c-1+2*(c+bit-1)
        rho = add(mul(2+height, t), mul(switch, modulus))
        rows = lower+(equal(rho, b if switch == 1 else scalar(-1))
                      if switch else normal_range(rho, t))
        kind = 'entry' if switch == 0 and bit == 1-c else 'excluded'
        yield {'id': ['pulse_entry', c, bit, switch], 'classification': kind,
               'following_height': height, 'inequalities': rows}
    for c in (0, 1):
        precritical = mul(1+2*c, t)
        old_switch = add(mul(2, t), scalar(2*c-1))
        yield {'id': ['old_switch_at_precritical', c], 'classification': 'excluded',
               'inequalities': lower+equal(precritical, old_switch)}
    for complement in (0, 1):
        for height, bit in product(MODES[0, 1] if complement else MODES[1, 0], (0, 1)):
            following = 2*(complement+bit-1)-height
            target_r = sub(mul(4, t), scalar(1)) if complement else scalar(1)
            rho = add(target_r, mul(following, t))
            yield {'id': ['barrier', complement, height, bit],
                   'classification': 'excluded', 'following_height': following,
                   'inequalities': lower+normal_range(rho, t)}


def symbolic_certificate():
    records, counts = [], Counter()
    for case in list(affine_cases())+list(elementary_cases()):
        witness = integer_witness(case['inequalities'])
        if case['classification'] == 'excluded':
            assert witness is None
        counts[case['classification'] if witness is not None else 'infeasible'] += 1
        records.append({key: value for key, value in case.items() if key != 'inequalities'} |
                       {'integer_witness': witness})
    assert len(records) == 118
    # At a positive dead endpoint low=(2*bit-3)*t; the other branch
    # exceeds the digit ceiling by (1+2*bit)*t. Both violations are >=t.
    dead = [[switch, bit, 3-2*bit if switch == 1 else 1+2*bit]
            for switch, bit in product((-1, 1), (0, 1))]
    return {'cases': records, 'feasibility_counts': dict(sorted(counts.items())),
            'dead_endpoint_violation_coefficients': dead,
            'parameter_scope': 'all integers t>=2 and k, with b=4t+1; no upper bounds',
            'finite_sampling_used_as_proof': False}


def exact_product(base, pattern):
    """Exact Pre(Pre(P)), with the lower complete-path language retained."""
    lower = fixed_word_graph(base, pattern['intermediate_word'])
    live = [set() for _ in lower['layers']]
    live[-1] = set(range(len(lower['layers'][-1])))
    for phase in range(len(lower['edges'])-1, -1, -1):
        live[phase] = {source for source, _, target in lower['edges'][phase]
                       if target in live[phase+1]}
    layers = [sorted((index, carry) for index in live[0] for carry in ROOTS)]
    edges = []
    for phase, lower_edges in enumerate(lower['edges']):
        allowed = defaultdict(set)
        for source, symbol, target in lower_edges:
            if target in live[phase+1]:
                allowed[source].add((symbol, target))
        targets, records = set(), set()
        for source, (index, carry) in enumerate(layers[-1]):
            for symbol, target in allowed[index]:
                for outer_input, outer_target in inverse_edges(base, carry, symbol):
                    key = target, outer_target
                    targets.add(key)
                    records.add((source, outer_input, symbol, key))
        following = sorted(targets)
        indices = {state: i for i, state in enumerate(following)}
        edges.append(sorted((source, outer, middle, indices[target])
                            for source, outer, middle, target in records))
        layers.append(following)
    canonical = json.dumps({'layers': layers, 'edges': edges}, separators=(',', ':')).encode()
    return {'selected_critical_phases': pattern['selected_critical_phases'],
            'lower_layer_state_counts': [len(layer) for layer in lower['layers']],
            'product_layer_state_counts': [len(layer) for layer in layers],
            'product_edge_counts': [len(row) for row in edges],
            'complete_double_predecessor_states': len(layers[-1]),
            'first_empty_phase': next((i for i, row in enumerate(layers) if not row), None),
            'canonical_graph_digest': sha256(canonical).hexdigest()}


def control(base):
    walk, sites = root_cycle(base), critical_sites(base)
    length, modulus = len(walk), 2*base+7
    coordinate = [row['coordinate'] for row in walk]
    barrier = next((i for i, w in enumerate(coordinate)
                    if w == -coordinate[0] % modulus), None)
    if sites:
        assert all(8*w % modulus not in (15 % modulus, -15 % modulus) for w in coordinate)
        if len(sites) == 2:
            assert barrier == length//2
            assert sites[1][0]-sites[0][0] == length//2
            assert sites[0][0] < barrier < sites[1][0]
    graphs = [exact_product(base, pattern) for pattern in pulse_patterns(base)[1:]]
    assert all(row['complete_double_predecessor_states'] == 0 for row in graphs)
    return {'base': base, 'pair_count': length, 'critical_sites': sites,
            'complementary_root_phase': barrier,
            'nonstationary_patterns': graphs}
