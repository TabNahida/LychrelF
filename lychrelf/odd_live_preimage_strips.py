"""Exact integer strips and four landmarks for complete second preimages.

Second-addition carry switches have no successor. Only base five permits
one at the final boundary of a complete stationary root word.
"""
from itertools import product

from .auxiliary_stationary_rays import root_cycle
from .odd_repeated_preimage_strips import ROOTS, inverse_edges, rho


def exact_height_states(base, reference_rho):
    """Candidate (height, carry) pairs using an equality, not a congruence."""
    if type(base) is not int or base < 5 or base % 2 == 0:
        raise ValueError('an odd base at least five is required')
    if type(reference_rho) is not int or not 0 <= reference_rho < base:
        raise ValueError('reference rho must be in [0,b-1]')
    return tuple((height, (a, d, e, f, pending))
                 for height in (-1, 0, 1)
                 for a, d, e, f in product((0, 1), repeat=4)
                 for pending in (reference_rho+(base//2)*height-e+f,)
                 if 0 <= pending < base)


def aligned_second_predecessor_graph(base, avoid_stationary=False):
    """For b>5 this recognizes the complete exact second-preimage language.

For b=5 it deliberately recognizes the proper sublanguage with no second
carry switch. That exception is exposed in the returned scope flag.
"""
    walk = root_cycle(base)
    m = base//2
    critical = {i: row['state'][0] for i, row in enumerate(walk)
                if row['second_sum'] == base-1}
    layers = [[(0, (), carry, False) for carry in ROOTS]]
    edges = []
    for phase, reference in enumerate(walk):
        targets, pending = set(), []
        target_ref = reference['target_state']
        rr = target_ref[4]+target_ref[1]-target_ref[0]
        for source, (height, history, carry, changed) in enumerate(layers[-1]):
            for bit in (0, 1):
                if phase-1 in critical:
                    left, middle = history
                    if critical[phase-1] == 0 and middle and not (left and bit):
                        continue
                    if critical[phase-1] == 1 and not middle and (left or bit):
                        continue
                offset = bit+reference['state'][1]-1
                following_height = offset-height
                output = reference['input_symbol']+m*offset
                for x, target in inverse_edges(base, carry, output):
                    if target[2] != carry[3]:
                        continue
                    assert rho(target) == rr+m*following_height
                    assert following_height in (-1, 0, 1)
                    key = (following_height, (history+(bit,))[-2:], target,
                           bool(avoid_stationary and (changed or offset)))
                    targets.add(key)
                    pending.append((source, x, bit, key))
        following = sorted(targets)
        index = {state: i for i, state in enumerate(following)}
        edges.append(sorted((source, x, bit, index[target])
                            for source, x, bit, target in pending))
        layers.append(following)
        assert len(following) <= (320 if avoid_stationary else 160)
    return {'base': base, 'pattern': [row['input_symbol'] for row in walk],
            'layers': layers, 'edges': edges,
            'accepting': [i for i, state in enumerate(layers[-1])
                          if not avoid_stationary or state[-1]],
            'avoids_stationary_intermediate': avoid_stationary,
            'equals_complete_second_preimage_language': base > 5,
            'phase_state_bound': 320 if avoid_stationary else 160}


def dead_endpoint_inequalities():
    """Sixteen positive affine violations for all integer m>=2.

For quotient +1 the violation is -low; for -1 it is low-(b-1).
Each row records coefficient*m+constant, without sampling m.
"""
    rows = []
    for quotient, c, following_d, bit in product((-1, 1), (0, 1), (0, 1), (0, 1)):
        if quotient == 1:
            coefficient, constant = 2-bit, -1+c+following_d
        else:
            coefficient, constant = 1+bit, 1-c-following_d
        assert coefficient >= 0 and 2*coefficient+constant > 0
        rows.append([quotient, c, following_d, bit, coefficient, constant])
    return rows


def first_switch_landmarks(base):
    walk = root_cycle(base)
    m, modulus = base//2, 2*base+7
    result = []
    for phase, row in enumerate(walk):
        c, d, _, _, k = row['state']
        if k+d-c in (0, m, 2*m):
            code = 4*row['coordinate'] % modulus
            assert code in {sign*x % modulus for sign in (-1, 1) for x in (3, 6)}
            result.append([phase, code])
    assert len(result) <= 4
    assert len(result) == 2*sum(row['second_sum'] == base-1 for row in walk)
    return result
