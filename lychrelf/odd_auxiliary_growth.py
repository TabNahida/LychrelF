"""Finite carry premises for an all-width odd-base stationary-growth obstruction.

The conditional temporal theorem is proved in docs/odd-auxiliary-growth.md.
A bounded list of bases is classified by complete finite carry DAGs; it is
not used to assert the obstruction for all odd bases.
"""
from functools import lru_cache
from itertools import product

from .auxiliary_stationary_rays import (
    positive_odd_base, root_cycle, q_step, radial_prefix,
)
from .stationary_arithmetic_classification import signed_powers

ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))
MERGING_BOUNDARIES = {
    (0, 0, 0, 0, 1), (0, 0, 0, 1, 2),
    (0, 0, 1, 0, 0), (0, 0, 1, 1, 1),
}


@lru_cache(None)
def inverse_edges(base, state, output):
    """Solve twice the input from the low second-column equation."""
    c, d, e, f, k = state
    answer = set()
    for cc, dd, ee, ff in product((0, 1), repeat=4):
        twice = output-k-c-dd-e+base*(cc+d+ee)
        if twice % 2:
            continue
        symbol = twice//2
        u, v = symbol+c-base*cc, symbol+dd-base*d
        a, kk = u+v+e-base*ee, u+v+ff-base*f
        if 0 <= symbol <= 2*base-2 and all(0 <= digit < base for digit in (u, v, a, kk)):
            assert a+k == output
            answer.add((symbol, (cc, dd, ee, ff, kk)))
    return tuple(sorted(answer))


def layered_relation(base, pattern, options, output_product=False):
    """Retain the entire necessary relation; changed tracks a non-S output."""
    states = [(q, False) for q in ROOTS]
    layers, all_edges = [states], []
    input_is_in_product = True
    for required, choices in zip(pattern, options):
        records = []
        targets = set()
        for index, (state, changed) in enumerate(states):
            for output in choices if output_product else (required,):
                for symbol, target in inverse_edges(base, state, output):
                    key = target, changed or output != required
                    targets.add(key)
                    records.append((index, symbol, output, key))
                    if not output_product and symbol not in choices:
                        input_is_in_product = False
        following = sorted(targets)
        indices = {key: i for i, key in enumerate(following)}
        all_edges.append(sorted((a, s, o, indices[z]) for a, s, o, z in records))
        layers.append(following)
        states = following
    return {'layers': layers, 'edges': all_edges,
            'every_input_in_product': input_is_in_product if not output_product else None,
            'output_product': output_product}


def central_closures(base, options, image_relation):
    """Exact width 2L-1 source closure for a target in the product language."""
    closures = []
    for state, changed in image_relation['layers'][-2]:
        c, d, e, f, pending = state
        for center in range(base):
            dd, first = divmod(2*center+c, base)
            ff, low = divmod(2*first+e, base)
            if (dd, ff) == (d, f) and low+pending in options[-1]:
                closures.append({'state': state, 'changed_before_center': changed,
                                 'source_center': center, 'output_last_pair': low+pending})
    return closures


def analyze_base(base):
    walk = root_cycle(base)
    pattern = [row['input_symbol'] for row in walk]
    half = base//2
    options = [sorted((s, s-half if s < base-1 else s+half)) for s in pattern]
    assert all(0 <= x <= 2*base-2 for pair in options for x in pair)
    preimage = layered_relation(base, pattern, options)
    image = layered_relation(base, pattern, options, True)
    closures = central_closures(base, options, image)
    finals = {state for state, _ in preimage['layers'][-1]}
    premises = {
        'preimage_S_inputs_are_in_T': preimage['every_input_in_product'],
        'preimage_S_final_states_are_merging_boundaries': bool(finals) and finals <= MERGING_BOUNDARIES,
        'Q_image_intersection_T_only_S': bool(image['layers'][-1]) and
                                      all(not changed for _, changed in image['layers'][-1]),
        'short_source_cannot_output_T': not closures,
    }
    critical = [i for i, row in enumerate(walk) if row['second_sum'] == base-1]
    group = signed_powers(2*base+7)
    arithmetic_critical = 3 in {5*x % (2*base+7) for x in group}
    assert bool(critical) == arithmetic_critical
    return {'base': base, 'pattern': pattern, 'pair_count': len(pattern), 'T_options': options,
            'critical_second_sum_indices': critical,
            'critical_arithmetic_criterion': arithmetic_critical,
            'preimage_relation': preimage, 'image_product_relation': image,
            'short_source_closures': closures, 'premises': premises,
            'all_width_growth_obstruction_proved': all(premises.values())}


def base_five_counterexample():
    base, value, width = 5, 558671775, 16
    states = [(value, width)]
    for _ in range(2):
        states.append(q_step(*states[-1], base))
        assert states[-1] is not None
    prefixes = [radial_prefix(*state, base, 8) for state in states]
    pattern = [row['input_symbol'] for row in root_cycle(base)]
    assert prefixes[1] != pattern and prefixes[2] == pattern
    return {'base': base, 'states': states, 'radial_prefixes': prefixes,
            'stationary_pattern': pattern, 'backward_S_persistence_is_false': True,
            'depth_bound_counterexample': False, 'infinite_survival_asserted': False}


def build_evidence(maximum_base=201):
    rows = [analyze_base(base) for base in range(3, maximum_base+1, 2)
            if positive_odd_base(base)]
    return {'schema': 'odd-auxiliary-growth-v1', 'maximum_base': maximum_base,
            'bases': rows,
            'proved_obstruction_bases': [r['base'] for r in rows if r['all_width_growth_obstruction_proved']],
            'unresolved_bases': [r['base'] for r in rows if not r['all_width_growth_obstruction_proved']],
            'base_five_counterexample': base_five_counterexample(),
            'obstruction_for_all_noncritical_bases_asserted': False,
            'all_odd_Q_orbits_terminate_asserted': False,
            'ordinary_lychrel_existence_asserted': False}
