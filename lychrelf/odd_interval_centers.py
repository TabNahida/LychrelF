"""Actual two-map realizations and minimum widths for odd interval words.

The complete interval list and raw paths are frozen inputs. This module
closes their centers and replays literal digits, without large integers.
"""
import gzip
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
PRIOR = 'results/odd_interval_pulses_certificate.json.gz'


def realize(pairs, base, middle=None):
    low = [min(x, base-1) for x in pairs]
    high = [x-y for x, y in zip(pairs, low)]
    return low+([] if middle is None else [middle])+high[::-1]


def step(word, base):
    """Retained-width literal Q; digits are ordered from low to high."""
    def add_reverse(digits, carry):
        result = []
        for index in range(len(digits)):
            value = digits[index]+digits[-index-1]+carry
            result.append(value % base)
            carry = value//base
        return result, carry
    first, overflow = add_reverse(word, 0)
    if overflow:
        return None
    output, carry = add_reverse(first, 1)
    return output+[carry]


def radial(word):
    return {'width': len(word),
            'pairs': [word[i]+word[-1-i] for i in range(len(word)//2)],
            'middle': word[len(word)//2] if len(word) % 2 else None}


def witness(base, source_pairs, middle):
    digits = realize(source_pairs, base, middle)
    rows = [radial(digits)]
    for _ in range(2):
        digits = step(digits, base)
        assert digits is not None
        rows.append(radial(digits))
    return rows


def symbolic_centers():
    return {'parameter_scope': 'all integers m>=4, b=2m+1',
            'odd_source_cases': [
                {'first_carries': [a, d], 'first_middle': (a+d) % 2,
                 'source_middle_coefficients': [d, ((a+d) % 2-a+d)//2],
                 'new_pair': 1+2*((a+d) % 2)}
                for a in (0, 1) for d in (0, 1)],
            'following_even_source_cases': [
                {'source_pair': t, 'new_pair': 2*t+1, 'new_middle': 2*t}
                for t in (1, 3)],
            'finite_parameter_cutoff_used_as_proof': False}


def close_control(control):
    base, length = control['base'], control['pair_count']
    stationary = control['patterns'][0]['intermediate_word']
    rows = []
    for pattern in control['patterns']:
        a, d, e, f, pending = pattern['predecessor_carries'][-1]
        assert (e, f, pending) == (0, 0, 1)
        parity = (base//2*sum(pattern['interval_lengths'])) % 2
        assert (a+d) % 2 == parity
        middle = (parity-a+base*d)//2
        odd = witness(base, pattern['predecessor_word'], middle)
        even = witness(base, pattern['predecessor_word'], None) if parity == 0 else None
        target = pattern['intermediate_word']
        assert odd[1]['pairs'] == target+[1+2*parity]
        assert odd[2]['pairs'][:length] == stationary
        if even is not None:
            assert even[1]['pairs'] == target and even[1]['middle'] == 1
            assert even[2]['pairs'] == stationary+[5]
        nonstationary = target != stationary
        for trajectory in (odd, even):
            if trajectory is not None and nonstationary:
                assert all(row['pairs'][:length] != stationary for row in trajectory[:2])
        rows.append({'interval_lengths': pattern['interval_lengths'],
                     'intermediate_word': target,
                     'source_pairs': pattern['predecessor_word'],
                     'source_carries': pattern['predecessor_carries'],
                     'parity': parity, 'minimum_initial_width': 2*length+parity,
                     'odd_source_middle': middle, 'odd_width_witness': odd,
                     'even_width_witness': even,
                     'first_entry_time': 2 if nonstationary else 1})
    return {'base': base, 'pair_count': length,
            'valuation_b_plus_5': control['valuation_b_plus_5'],
            'critical_sites': control['critical_sites'],
            'stationary_word': stationary,
            'even_width_patterns': sum(row['parity'] == 0 for row in rows),
            'patterns': rows}


def family_controls():
    return [{'r': r, 'nu': 24*r+9, 'base': 5*2**(24*r+9)-5,
             'modulus': 5*2**(24*r+10)-3,
             'interval_count': 24*r+10, 'even_width_interval_count': 12*r+5}
            for r in range(3)]


def build():
    previous = json.loads(gzip.decompress((ROOT/PRIOR).read_bytes()))
    return {'schema': 'odd-interval-centers-v1',
            'base_scope': 'all stationary-positive odd b>5',
            'finite_interval_realizability_asserted': True,
            'minimum_width': '2L+(m*sum(interval_lengths) mod 2)',
            'nonstationary_first_entry_time': 2,
            'uniform_temporal_entry_bound_asserted': False,
            'arbitrary_Q_termination_asserted': False,
            'infinite_finite_center_orbit_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'short_boundary': 'finite Pre_(2L-1)(Pre(S)) is empty',
            'symbolic_centers': symbolic_centers(),
            'unbounded_family_controls': family_controls(),
            'controls': [close_control(row) for row in previous['controls']]}
