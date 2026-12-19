#!/usr/bin/env python3
"""Independent carry-bit enumeration and exhaustive literal Q controls.

This validator does not import the producer, its arithmetic, or its graph.
"""
from collections import Counter
from functools import lru_cache
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKPOINT = 'results/auxiliary_checkpoint_verification.json'
CHECKPOINT_SHA = '659f70e8a32e23fd2cd4cdf484853e726942db2f8413aa9f71354f9c306be8c1'
SOURCES = {
    'lychrelf/quaternary_auxiliary_defects.py',
    'scripts/certify_quaternary_auxiliary_defects.py',
    'scripts/validate_quaternary_auxiliary_defects.py',
    'docs/quaternary-auxiliary-defects.md',
    'tests/test_quaternary_auxiliary_defects.py',
}


def preserve(record):
    total = 0
    for key, value in record.items():
        if key == 'overview_documents_sha256':
            continue
        if key.endswith('sha256') and isinstance(value, dict):
            for name, expected in value.items():
                assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
                total += 1
        elif key.endswith('_sha256') and isinstance(value, str) and isinstance(record.get(key[:-7]), str):
            assert sha256((ROOT/record[key[:-7]]).read_bytes()).hexdigest() == value
            total += 1
        elif isinstance(value, dict):
            total += preserve(value)
    return total


@lru_cache(None)
def independent_rows(state, symbol):
    c, d, e, f, pending = state
    result = set()
    for cc, dd, ee, ff in product((0, 1), repeat=4):
        u, v = symbol+c-4*cc, symbol+dd-4*d
        low, high = u+v+e-4*ee, u+v+ff-4*f
        if all(0 <= digit < 4 for digit in (u, v, low, high)):
            result.add((low+pending, (cc, dd, ee, ff, high)))
    return result


@lru_cache(None)
def middle_outputs(state, digit):
    c, d, e, f, pending = state
    if digit is None:
        return {pending} if c == d and e == f else set()
    return {a+pending for z, a in product(range(4), repeat=2)
            if 2*digit+c == z+4*d and 2*z+e == a+4*f}


def acceptance(state, digit):
    first, second, previous = state
    for middle in middle_outputs(first, digit):
        if digit is None:
            if previous in middle_outputs(second, middle):
                return True
        elif any(output == previous and digit in middle_outputs(target, None)
                 for output, target in independent_rows(second, middle)):
            return True
    return False


def unpack_state(state):
    return tuple(state[0]), tuple(state[1]), state[2]


def verify_graph(graph):
    states = [frozenset(unpack_state(s) for s in subset) for subset in graph['states']]
    assert len(states) == len(set(states)) == graph['state_count'] == 41
    assert len(set().union(*states)) == graph['nfa_state_count'] == 112
    roots = [(0, 0, 1, h, h) for h in (0, 1)]
    assert states[0] == frozenset((a, b, 2) for a, b in product(roots, repeat=2))
    index = {state: i for i, state in enumerate(states)}
    assert len(graph['transitions']) == len(graph['even_acceptance']) == len(graph['odd_accepting_digits']) == len(states)
    for i, state in enumerate(states):
        assert len(graph['transitions'][i]) == 7
        for symbol in range(7):
            following = frozenset((aa, bb, symbol) for a, b, previous in state
                                 for middle, aa in independent_rows(a, symbol)
                                 for output, bb in independent_rows(b, middle) if output == previous)
            assert graph['transitions'][i][symbol] == index[following]
        assert graph['even_acceptance'][i] == any(acceptance(q, None) for q in state)
        assert graph['odd_accepting_digits'][i] == [d for d in range(4) if any(acceptance(q, d) for q in state)]
    reached, pending = {0}, [0]
    for source in pending:
        for target in graph['transitions'][source]:
            if target not in reached:
                reached.add(target)
                pending.append(target)
    assert len(reached) == len(states)
    return {'reachable_dfa_states': len(states), 'reconstructed_transitions': 7*len(states),
            'separate_even_and_odd_center_closures_verified': True}


def literal_step(word):
    """Words are most-significant-digit first; addition is column-by-column."""
    carry, first = 0, []
    for a, b in zip(reversed(word), word):
        carry, digit = divmod(a+b+carry, 4)
        first.append(digit)
    if carry:
        return None
    carry, second = 1, []
    for a, b in zip(first, reversed(first)):
        carry, digit = divmod(a+b+carry, 4)
        second.append(digit)
    return tuple([carry]+list(reversed(second)))


def description(word):
    n = len(word)
    return tuple(word[i]+word[-1-i] for i in range(n//2)), word[n//2] if n % 2 else None


def graph_accepts(graph, pairs, digit):
    state = 0
    for symbol in pairs:
        state = graph['transitions'][state][symbol]
    return graph['even_acceptance'][state] if digit is None else digit in graph['odd_accepting_digits'][state]


def two_map_growth(word):
    result = literal_step(word)
    if result is not None:
        result = literal_step(result)
    pairs, digit = description(word)
    return result is not None and description(result) == ((2,)+pairs, digit)


def verify_census(data):
    rows = data['bounded_accepted_codes']
    assert [row['width'] for row in rows] == list(range(13))
    total, accepted_total = 0, 0
    for row in rows:
        n, codes = row['width'], []
        for code in range(7**(n//2)*4**(n % 2)):
            value, pairs = code, []
            for _ in range(n//2):
                value, s = divmod(value, 7)
                pairs.append(s)
            digit = value if n % 2 else None
            word = tuple(max(s-3, 0) for s in pairs)+(tuple([digit]) if digit is not None else ())
            word += tuple(min(s, 3) for s in reversed(pairs))
            result = two_map_growth(word)
            assert graph_accepts(data['dfa'], pairs, digit) == result, (n, code)
            if result:
                codes.append(code)
            total += 1
        assert row['codes'] == codes
        accepted_total += len(codes)
    literal_total = 0
    for n in range(8):
        for word in product(range(4), repeat=n):
            assert graph_accepts(data['dfa'], *description(word)) == two_map_growth(word)
            literal_total += 1
    return {'radial_width_range': [0, 12], 'all_radial_sources_checked': total,
            'accepted_radial_sources': accepted_total, 'full_literal_width_range': [0, 7],
            'all_literal_sources_checked': literal_total, 'complete_sets_compared': True}


def verify_counts(data):
    graph, population = data['dfa'], Counter({0: 1})
    rows = []
    for radius in range(21):
        rows.append({'width': 2*radius, 'radial_growth_seeds': sum(n*graph['even_acceptance'][i] for i, n in population.items())})
        if radius < 20:
            rows.append({'width': 2*radius+1, 'radial_growth_seeds': sum(n*len(graph['odd_accepting_digits'][i]) for i, n in population.items())})
        following = Counter()
        for source, number in population.items():
            for target in graph['transitions'][source]:
                following[target] += number
        population = following
    assert data['counts'] == rows
    return {'exact_graph_count_width_range': [0, 40], 'largest_width_count': rows[-1]['radial_growth_seeds']}


def verify_defects(data):
    assert data['defect_pattern'] == [1, 4, 0] and data['stationary_padding'] == [2]
    assert [r['ones_center_width'] for r in data['defect_examples']] == list(range(5))
    for row in data['defect_examples']:
        m = row['ones_center_width']
        word = tuple(map(int, '010'+'1'*m+'031'))
        assert len(row['orbit']) == 9
        for time, record in enumerate(row['orbit']):
            value = sum(d*4**i for i, d in enumerate(reversed(word)))
            assert record == {'time': time, 'value': value, 'width': len(word), 'word': ''.join(map(str, word))}
            word = literal_step(word)
            assert word is not None
    states_checked = 0
    for m in range(33):
        initial = tuple(map(int, '010'+'1'*m+'031'))
        first, second = literal_step(initial), literal_step(literal_step(initial))
        y = '1' if m == 0 else '2'+'1'*(m-1)+'0'
        assert first == tuple(map(int, '030'+y+'110'))
        assert second == tuple(map(int, '0110'+'1'*m+'0302'))
        word = initial
        for time in range(65):
            assert word != word[::-1]
            if time:
                k, base_word = ((time-1)//2, first) if time % 2 else ((time-2)//2, second)
                assert word == (1,)*k+base_word+(1,)*k
            word = literal_step(word)
            assert word is not None
            states_checked += 1
    predecessor = data['smaller_predecessor']
    assert predecessor == {'value': 52, 'width': 5, 'word': '00310', 'Q_value': 269, 'Q_width': 6}
    assert literal_step((0, 0, 3, 1, 0)) == (0, 1, 0, 0, 3, 1)
    return {'family_center_width_range': [0, 32], 'literal_states_checked': states_checked,
            'all_recorded_examples_replayed': True, 'bounded_tests_used_as_unbounded_proof': False}


def validate(data, controls=True, hashes=True):
    assert data['schema'] == 'quaternary-auxiliary-defects-v1' and data['base'] == 4 and data['map'] == 'Q'
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1169
    assert set(data['source_hashes']) == SOURCES
    if hashes:
        for name, expected in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    for flag in ('retained_leading_zeros', 'empty_source_included', 'all_width_growth_language_proved',
                 'infinite_nonpalindromic_Q_finite_seeds_proved'):
        assert data[flag] is True
    for flag in ('ordinary_lychrel_existence_asserted', 'all_infinite_Q_orbits_classified',
                 'periodic_finite_head_P_obstruction_evaded'):
        assert data[flag] is False
    assert data['growth_equation'] == 'radial(Q^2(C)) = (2) radial(C)'
    result = {'status': 'quaternary_auxiliary_defects_independently_verified' if controls else 'structural_checks_passed',
              'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
              'preserved_non_overview_bindings': 1169, 'imports_producer_arithmetic': False,
              'graph': verify_graph(data['dfa']), 'counts': verify_counts(data),
              'infinite_nonpalindromic_Q_finite_seeds_proved': True,
              'ordinary_lychrel_existence_asserted': False,
              'all_infinite_Q_orbits_classified': False}
    if controls:
        result['exhaustive_controls'] = verify_census(data)
        result['defect_controls'] = verify_defects(data)
    return result


def main():
    name = 'results/quaternary_auxiliary_defects_certificate.json.gz'
    result = validate(json.loads(gzip.decompress((ROOT/name).read_bytes())))
    result.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/quaternary_auxiliary_defects_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
