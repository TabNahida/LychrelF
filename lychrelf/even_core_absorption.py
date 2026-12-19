"""Even-base absorption carries and the quaternary image obstruction."""
from .odd_core_descent import (
    encoded, endpoints, guard_then_last, inverse_core_stage, preadd,
)


def absorbing_target(base):
    alphabet = base*base+base+1
    universal = ([(0,)*(base*base)+(1,)*(base+1), (-1,)*alphabet], {1}, 0)
    return endpoints(universal, base, base-1, [0])


def build_certificate():
    current = absorbing_target(4)
    target, stages = encoded(current), []
    for last in (2, 1):
        current, stage = inverse_core_stage(current, 4, last)
        stages.append(stage)
    filtered, counts = preadd(current, 4, 'L', 0)
    assert not filtered[1]
    two_guard_batches = []
    for base in (4, 6):
        forbidden = guard_then_last(base, 2, base-2)
        result, stage = inverse_core_stage(forbidden, base, base//2)
        assert not result[1]
        two_guard_batches.append({'base': base, 'target': encoded(forbidden), 'stage': stage})
    return {
        'schema': 'even-core-absorption-v1', 'state_cap': 20000,
        'even_guard_carry_transitions': [
            {'source': [0, 0], 'target': [0, 1], 'pair_sum_in_q': [1, -1]},
            {'source': [0, 1], 'target': [0, 1], 'pair_sum_in_q': [2, -1]},
            {'source': [0, 1], 'target': [1, 1], 'pair_sum_in_q': [3, -1]},
            {'source': [1, 0], 'target': [0, 0], 'pair_sum_in_q': [1, -1]},
            {'source': [1, 0], 'target': [1, 0], 'pair_sum_in_q': [2, -1]},
            {'source': [1, 1], 'target': [1, 0], 'pair_sum_in_q': [3, -1]},
        ],
        'first_guard_inner_carries': [0, 0], 'second_guard_inner_carries': [0, 1],
        'exact_two_guards_then_normalized_last_one_impossible_all_even_bases': True,
        'exact_two_guard_obstruction_source_last_digit': 'b/2',
        'two_guard_batches': two_guard_batches,
        'quaternary_obstruction': {
            'base': 4, 'target': target, 'reverse_source_itinerary': [2, 1], 'stages': stages,
            'overflowing_image_inverse': {'operation': 'L', 'alpha': 0,
                                         'counts': counts, 'automaton': encoded(filtered)},
            'last_inverse_empty': True,
        },
        'normalized_overflowing_image_closed_under_guard_stripping': True,
        'quaternary_normalized_image_one_two_absorption_excluded': True,
        'quaternary_normalized_core_cycles_excluded': True,
        'quaternary_all_width_termination_asserted': False,
        'quaternary_infinite_core_orbit_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'finite_controls': [
            {'base': 4, 'source': [9, 2], 'normalized_orbit': [[26, 3, 0], [1, 2, 1]],
             'role': 'actual_image_one_guard_absorption'},
            {'base': 6, 'source': [14, 2], 'normalized_orbit': [[135, 3, 0], [29, 2, 1]],
             'role': 'actual_image_one_guard_absorption'},
            {'base': 4, 'source': [29, 3], 'normalized_orbit': [[106, 4, 0], [9, 3, 1]],
             'role': 'endpoint_admissible_source_one_two_absorption'},
            {'base': 6, 'source': [13, 3], 'normalized_orbit': [[211, 4, 0], [1658, 5, 0], [21981, 6, 0], [1693, 5, 1]],
             'role': 'actual_image_one_two_three_absorption'},
            {'base': 4, 'source': [3338, 6], 'normalized_orbit': [[1, 1, 3]],
             'role': 'three_guards_then_last_one'},
            {'base': 6, 'source': [41493, 6], 'normalized_orbit': [[1, 1, 3]],
             'role': 'three_guards_then_last_one'},
            {'base': 2, 'source': [6, 4], 'normalized_orbit': [[1, 1, 2]],
             'role': 'zero_ending_source_outside_obstruction_domain'},
            {'base': 4, 'source': [44, 4], 'normalized_orbit': [[1, 1, 2]],
             'role': 'zero_ending_source_outside_obstruction_domain'},
            {'base': 6, 'source': [138, 4], 'normalized_orbit': [[1, 1, 2]],
             'role': 'zero_ending_source_outside_obstruction_domain'},
        ],
    }
