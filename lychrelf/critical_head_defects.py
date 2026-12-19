"""Critical Q heads: complete failure branches and exact image-prefix rigidity.

The proofs retain arbitrary center widths. Finite literal controls are
separate from the finite carry-language proofs and from open persistence.
"""
from functools import lru_cache
from itertools import product

from .auxiliary_even_stationarity import construct_ray
from .auxiliary_image_restrictions import all_prefix_states, center, radial_step
from .even_auxiliary_growth import critical_head_constants, decode, pad, prefix, q, reverse
from .stationary_plateau_buffers import transitions

BASES = (6, 122, 140)
CHECKPOINT = 'results/transport_checkpoint_verification.json'
CHECKPOINT_SHA = '26e9af7d4f08a2276aa75f7a023d6abef7d872e0b1493084646c12920d7d12d6'


def complete_constants(base):
    """Normalize a first-entry head ending at (0,1,1,0,b-1)."""
    ray = construct_ray(base)
    length = len(ray['prefix'])
    assert length and tuple(ray['states'][length]) == (0, 1, 1, 0, base-1)
    assert tuple(ray['states'][length-1]) != (0, 1, 1, 0, base-1)
    data = critical_head_constants(base)
    power = base**length
    assert data['pattern'][-1] == base//2-1
    assert data['V'] % base == base//2-1
    assert data['D'] < power//base
    assert data['J'] % base == base//2-1
    assert data['U']+reverse(data['V'], length, base)+1 == data['D']+(base-1)*(power//base)
    assert data['V']+reverse(data['U'], length, base) == base*data['J']+base-2
    return data


def all_center_output(data, value, width):
    """Return the exact literal Q output and its branch, without outer Q."""
    base, length = data['base'], data['pair_count']
    power, block = base**width, base**length
    overflow, h = divmod(value+reverse(value, width, base), power)
    z = h+reverse(h, width, base)+1
    low, high = data['D'], data['J']
    if not overflow:
        branch = 'first_sum_does_not_overflow'
        low += (base-1)*(block//base)
        middle = (base-2)*power+z-1
    elif z < power:
        branch = 'critical_domain'
        middle = (base-1)*power+z
    else:
        branch = 'second_sum_overflows'
        high += 1
        middle = z-power
    assert 0 <= low < block and 0 <= high < block
    assert 0 <= middle < base*power
    output = high*base**(width+length+1)+middle*block+low
    return {'branch': branch, 'value': output, 'width': width+2*length+1,
            'center': middle, 'first_overflow': overflow,
            'second_normalized_sum': z}


def literal_controls():
    rows = []
    for base in BASES:
        data = complete_constants(base)
        cases = []
        for width in range(3):
            count = (2*base-1)**(width//2)*(base if width % 2 else 1)
            cases.extend((decode(code, width, base)[0], width) for code in range(count))
        for width in (3, 4, 8, 17):
            power = base**width
            cases.extend((value, width) for value in sorted({0, 1, power//3, power//2, power-2, power-1}))
        counts = {'first_sum_does_not_overflow': 0, 'critical_domain': 0,
                  'second_sum_overflows': 0}
        examples = {}
        for value, width in cases:
            expected = all_center_output(data, value, width)
            for endpoint in (0, 1):
                source = pad(data['pattern'], value, width, base, endpoint)
                actual = q(*source, base)
                assert actual == (expected['value'], expected['width'])
                unchanged = prefix(*actual, data['pair_count'], base) == tuple(data['pattern'])
                assert unchanged == (expected['branch'] == 'critical_domain')
                counts[expected['branch']] += 1
            examples.setdefault(expected['branch'], {'source_value': value, 'source_width': width, **expected})
        assert all(counts.values())
        rows.append({'base': base, 'complete_radial_widths': [0, 1, 2],
                     'additional_sampled_widths': [3, 4, 8, 17], 'endpoint_splits': 2,
                     'branch_counts': counts, 'examples': examples})
    return rows


def image_tail(base):
    """Exact reachable Q-image states after A followed by zero or more tails."""
    word = tuple(construct_ray(base)['prefix'])
    states = all_prefix_states(base, word)
    seen, layers = {}, []
    while states not in seen:
        seen[states] = len(layers)
        layers.append({'tail_pairs': len(layers), 'states': sorted(states),
                       'empty_residual_accepted': any(center(base, st, None) for st in states),
                       'single_digit_residuals': [d for d in range(base) if any(center(base, st, d) for st in states)]})
        states = all_prefix_states(base, (base-1,), states)
    cycle_start = seen[states]
    assert len(layers)-cycle_start == 1
    universal = frozenset((1, 0, a, c, 0) for a, c in product((0, 1), repeat=2))
    assert states == universal
    assert all(not row['empty_residual_accepted'] and not row['single_digit_residuals'] for row in layers)
    two_digit_centers = []
    for low in range(base):
        following = all_prefix_states(base, (base-1+low,), states)
        if any(center(base, st, None) for st in following):
            two_digit_centers.append(low)
    assert two_digit_centers == list(range(1, base, 2))
    return {'base': base, 'head': word, 'layers': layers, 'cycle_start': cycle_start,
            'cycle_length': 1, 'two_digit_center_low_digits_at_stability': two_digit_centers,
            'literal_tail_high_digit': base-1, 'literal_tail_low_digit': 0,
            'residual_minimum_width': 2, 'residual_high_digit': base-1}


def image_predecessor_product(base):
    """Complete prefix relation: an image source and a successor with head A.

Each layer retains every forward carry state, every source-image inverse
state, and whether the source prefix has already differed from A. No
finite-center acceptance is assumed; emptiness is a necessary obstruction.
"""
    word = tuple(construct_ray(base)['prefix'])

    @lru_cache(None)
    def incoming(state, required):
        return tuple((symbol, target) for symbol in range(2*base-1)
                     for output, target in transitions(base, state, symbol)
                     if output == required)

    states = {((0, 0, 1, carry, carry), None, False) for carry in (0, 1)}
    layers = []
    for required in word:
        states = {(target, image_target, wrong or symbol != required)
                  for state, image_state, wrong in states
                  for symbol, target in incoming(state, required)
                  for image_target in radial_step(base, image_state, symbol)}
        layers.append({'depth': len(layers)+1, 'states': sorted(states),
                       'state_count': len(states),
                       'deviating_state_count': sum(wrong for _, _, wrong in states)})
    forbidden = not any(wrong for _, _, wrong in states)
    assert forbidden == (base in (6, 140))
    return {'base': base, 'head': word, 'layers': layers,
            'image_source_prefix_forced_equal_to_head': forbidden,
            'unclosed_path_used_as_finite_witness': False}


def base122_entry_witness():
    initial = (3542541852974267854442105111775921373851458990272822061132181561885045, 35)
    expected_first = (20643283795185208584837328667642942011996932820541104264899420941325773992, 36)
    expected_second = (2518479921072659206892145489385638274070638593312706334364872396510322502336, 37)
    first, second = q(*initial, 122), q(*expected_first, 122)
    assert first == expected_first and second == expected_second
    head = tuple(construct_ray(122)['prefix'])
    first_prefix = prefix(*first, len(head), 122)
    assert first_prefix != head and prefix(*second, len(head), 122) == head
    return {'base': 122, 'initial': initial, 'first': first, 'second': second,
            'head': head, 'first_prefix': first_prefix,
            'second_residual': (second[0]//122**len(head) % 122**3, 3),
            'backward_head_persistence_refuted': True,
            'exit_then_reentry_asserted': False,
            'infinite_orbit_asserted': False}


def certificate():
    return {'schema': 'critical-head-defects-v1',
            'complete_head_branches': [complete_constants(base) for base in BASES],
            'literal_controls': literal_controls(),
            'image_tail_languages': [image_tail(base) for base in BASES],
            'image_predecessor_products': [image_predecessor_product(base) for base in BASES],
            'base122_entry_witness': base122_entry_witness(),
            'all_width_three_branch_identity': True,
            'unchanged_output_head_iff_critical_domain': True,
            'outer_source_domain_equivalence': False,
            'backward_persistence_bases': [6, 140],
            'base122_backward_persistence': False,
            'ordinary_lychrel_existence_asserted': False,
            'infinite_finite_Q_seed_asserted': False}
