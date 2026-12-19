"""Exact preimage automata prove padding after arbitrary finite waits.

The bad-output preimage vanishes after three waiting preimages. The exact
last-four image is disjoint from the remaining zero-, one-, and two-wait
bad-source languages. Every automaton retains explicit finite centers.
"""
from collections import defaultdict
import gzip
import json
from pathlib import Path

from .binary_output_language import CAP, StateLimit, determinize, encoded_dfa

ROOT = Path(__file__).resolve().parents[1]
REVERSED_SUFFIX = (("F", 0), ("Z", 0), ("R", 1), ("L", 0))
REVERSED_WAIT = (("P", 1), ("L", 0))


def unsafe_output_dfa():
    """Valid finite encodings except words of the form 000 W 000."""
    return ([(1, 3, 3, 3, 4, 4, 4), (2, 3, 3, 3, 4, 4, 4),
             (-1, 3, 3, 3, 4, 4, 4), (3, 3, 3, 3, 4, 4, 4), (-1,)*7], {4}, 0)


def preimage(dfa, operation, alpha):
    """Invert one partial reverse/add operation, without a width bound."""
    if operation not in ('F', 'L', 'Z', 'P', 'R') or alpha not in (0, 1):
        raise ValueError('a supported operation and binary low carry are required')
    old, accepting, start = dfa
    grows = operation in ('F', 'P', 'R')
    rows = [defaultdict(set)]
    keys, index = [], {}

    def add(key):
        if key not in index:
            index[key] = len(rows)
            rows.append(defaultdict(set))
            keys.append(key)
            if len(rows) > CAP:
                raise StateLimit('product_state_cap', len(rows), 0)
        return index[key]

    high_choices = (0, 1) if operation == 'F' else (int(operation in ('L', 'R')),)
    initial = {add((start, alpha, high, high if operation == 'F' else int(operation == 'P')))
               for high in high_choices}

    def output_accepts(state, word):
        for symbol in word:
            state = old[state][symbol]
            if state < 0:
                return False
        return state in accepting

    for key in keys:
        q, c, d, memory = key
        row = rows[index[key]]
        for symbol in range(4):
            low, high = symbol & 1, symbol >> 1
            new_c, low_digit = divmod(low + high + c, 2)
            for inward in (0, 1):
                high_digit = low + high + inward - 2*d
                if high_digit not in (0, 1):
                    continue
                output_symbol = low_digit + 2*(memory if grows else high_digit)
                following = old[q][output_symbol]
                if following >= 0:
                    row[symbol].add(add((following, new_c, inward, high_digit if grows else 0)))
        for width, value, symbol in ((0, 0, 4), (1, 0, 5), (1, 1, 6)):
            total = 2*value + c
            if total >> width != d:
                continue
            output_value = total % (1 << width) + ((memory << width) if grows else 0)
            output_width = width + grows
            output_word = ([4] if output_width == 0 else [5 + output_value]
                           if output_width == 1 else [output_value, 4])
            if output_accepts(q, output_word):
                row[symbol].add(0)
    reduced, subsets = determinize(rows, {0}, initial)
    return reduced, {'nfa': len(rows), 'subset': subsets, 'reduced': len(reduced[0])}


def intersection_certificate(left, right):
    left_rows, left_accepting, left_start = left
    right_rows, right_accepting, right_start = right
    states, index, rows = [(left_start, right_start)], {(left_start, right_start): 0}, []
    accepted = []
    for i, (a, b) in enumerate(states):
        if a in left_accepting and b in right_accepting:
            accepted.append(i)
        row = []
        for symbol in range(7):
            following = left_rows[a][symbol], right_rows[b][symbol]
            if min(following) < 0:
                row.append(-1)
                continue
            if following not in index:
                if len(states) >= CAP:
                    raise StateLimit('intersection_state_cap', len(states), 0)
                index[following] = len(states)
                states.append(following)
            row.append(index[following])
        rows.append(row)
    return {'complete': True, 'states': states, 'successors': rows,
            'accepting_indices': accepted, 'empty': not accepted}


def direct_wait_recovery(value, width, gap):
    trace = []
    for operation, alpha in (('L', 0), ('P', 1))*gap + (('L', 0), ('R', 1), ('Z', 0), ('F', 0)):
        reverse = int(format(value, f'0{width}b')[::-1], 2) if width else 0
        modulus = 1 << width
        total = value + reverse + alpha
        if ((operation in ('L', 'R') and total < modulus)
                or (operation in ('Z', 'P') and total >= modulus)):
            return None
        value = total + (modulus if operation == 'P' else -modulus if operation in ('L', 'R') else 0)
        width += operation in ('F', 'P', 'R')
        trace.append([value, width])
    return {'output': [value, width], 'trace': trace}


def build_certificate():
    unsafe = unsafe_output_dfa()
    current, stages, intersections = unsafe, [], []
    image_data = json.loads(gzip.decompress((ROOT / 'results/binary_output_language_certificate.json.gz').read_bytes()))
    encoded = image_data['stages'][-1]['automaton']
    image = encoded['rows'], set(encoded['accepting']), encoded['start']
    for phase, (operation, alpha) in enumerate(REVERSED_SUFFIX + REVERSED_WAIT*3):
        current, counts = preimage(current, operation, alpha)
        stages.append({'phase': phase, 'operation': operation, 'alpha': alpha,
                       'counts': counts, 'automaton': encoded_dfa(current)})
        if phase in (3, 5, 7):
            intersection = intersection_certificate(current, image)
            assert intersection['empty']
            intersections.append({'gap': (phase - 3)//2, 'product': intersection})
    assert [stage['counts']['reduced'] for stage in stages] == [5, 7, 13, 28, 48, 111, 132, 251, 382, 1]
    assert not current[1]
    controls = []
    for gap, value, width in ((0, 3, 2), (1, 1, 1), (2, 173, 8), (3, 73, 7), (0, 30, 5)):
        result = direct_wait_recovery(value, width, gap)
        assert result is not None
        out, n = result['output']
        guarded = n >= 6 and out % 8 == 0 and out < 1 << (n - 3)
        assert guarded == (gap == 3)
        controls.append({'gap': gap, 'input': [value, width], 'result': result, 'three_zero_guards': guarded})
    return {'schema': 'binary-backward-padding-v1', 'state_cap': CAP,
            'unsafe_output_automaton': encoded_dfa(unsafe), 'backward_stages': stages,
            'short_gap_intersections_with_I': intersections, 'whole_integer_controls': controls,
            'universal_three_wait_recovery_padding_proved': True,
            'arbitrary_finite_wait_padding_after_I_proved': True,
            'arbitrary_wait_infinite_return_exclusion_asserted': False,
            'palindrome_avoidance_assumed': False}
