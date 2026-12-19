#!/usr/bin/env python3
"""Independently reconstruct the entire quaternary Q period-four carry proof.

This checker imports no new producer arithmetic. It enumerates every inward
carry bit independently and closes centers by deleting the first Q layer,
whereas the C++ producer solves columns directly and advances whole suffixes.
"""
from functools import lru_cache
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_quaternary_auxiliary_defects import (
    description, independent_rows, literal_step, middle_outputs, preserve, verify_graph,
)

CHECKPOINT = 'results/closure_checkpoint_verification.json'
CHECKPOINT_SHA = '8df73a60e3c6976c4323b7decfb5fc1d8bd2edd2b246530556757fe3c26c1980'
FROZEN_DFA = 'results/quaternary_auxiliary_defects_certificate.json.gz'
FROZEN_DFA_SHA = 'de279835b19aad497c7bf5c59a9aadce0d4640a272399a23b2a2c989793ac1f7'
SOURCES = {
    'lychrelf/quaternary_period_four.py', 'scripts/quaternary_period_four.cpp',
    'scripts/certify_quaternary_period_four.py', 'scripts/validate_quaternary_period_four.py',
    'tests/test_quaternary_period_four.py', 'docs/quaternary-period-four.md',
    'lychrelf/quaternary_auxiliary_defects.py', 'scripts/validate_quaternary_auxiliary_defects.py',
    'docs/quaternary-period-exclusions.md', 'docs/quaternary-auxiliary-normalization.md',
}
CENTERS = (None, 0, 1, 2, 3)


@lru_cache(None)
def independent_tables():
    """Enumerate all four inward bits, unlike the producer's solved columns."""
    columns, centers = [], []
    for code in range(64):
        state = tuple((code >> bit) & 1 for bit in range(4))+(code >> 4,)
        columns.append(tuple(tuple((out, sum(value << bit for bit, value in enumerate(target[:4]))
                                   +16*target[4]) for out, target in independent_rows(state, symbol))
                             for symbol in range(7)))
        centers.append(tuple(tuple(middle_outputs(state, center)) for center in CENTERS))
    return tuple(columns), tuple(centers)


@lru_cache(None)
def frozen_dfa():
    raw = (ROOT/FROZEN_DFA).read_bytes()
    assert sha256(raw).hexdigest() == FROZEN_DFA_SHA
    graph = json.loads(gzip.decompress(raw))['dfa']
    verify_graph(graph)
    return graph


def key(encoded):
    assert len(encoded) == 3 and all(type(value) is int for value in encoded)
    rows, queue, dfa = encoded
    assert 0 <= rows < 1 << 48 and 0 <= queue < 2401 and 0 <= dfa < 41
    return rows | (queue << 48) | (dfa << 60)


def propagate(rows, count, symbol):
    """Iterative propagation through all saved inward carry rows."""
    columns, _ = independent_tables()
    paths = [(0, symbol)]
    for layer in range(count):
        row = (rows >> (6*layer)) & 63
        shift = 6*layer
        paths = [(following | (target << shift), output)
                 for following, middle in paths for output, target in columns[row][middle]]
        if not paths:
            break
    return paths


def closes(rows, count, center, queue, pairs_left, required_center):
    """Delete the first layer and route each newly created pair through the rest."""
    if not count:
        return not pairs_left and center == required_center
    _, centers = independent_tables()
    for output in centers[rows & 63][center]:
        if center == 0:
            if closes(rows >> 6, count-1, output+1, queue, pairs_left, required_center):
                return True
        elif pairs_left:
            for following, last in propagate(rows >> 6, count-1, output):
                if last == queue % 7 and closes(following, count-1, 0, queue//7,
                                               pairs_left-1, required_center):
                    return True
    return False


def check_node(record, number, index):
    rows, queue, dfa = record['states'][number]
    mask = sum(1 << center for center in range(5) if closes(rows, 8, center, queue, 4, center))
    assert type(record['terminal_masks'][number]) is int
    assert record['terminal_masks'][number] == mask, ('middle', number)
    transitions = frozen_dfa()['transitions']
    expected = set()
    for symbol in range(7):
        for following, output in propagate(rows, 8, symbol):
            if output == queue % 7:
                target_key = following | ((queue//7+343*symbol) << 48) | (transitions[dfa][symbol] << 60)
                assert target_key in index, ('missing state', number, symbol)
                expected.add((symbol, index[target_key]))
    reported = record['transitions'][number]
    assert [tuple(edge) for edge in reported] == sorted(expected), ('edge', number)
    return mask, len(expected)


def verify_period_four(record):
    assert record['period'] == 4 and record['maps'] == 8
    states = record['states']
    index = {key(encoded): number for number, encoded in enumerate(states)}
    assert len(states) == len(index) == record['state_count']
    roots = record['roots']
    assert len(roots) == len(set(roots)) == 256
    assert all(type(number) is int and 0 <= number < len(states) for number in roots)
    expected_roots = {sum(row << (6*layer) for layer, row in enumerate(rows)) | (800 << 48)
                      for rows in product((4, 28), repeat=8)}
    assert {key(states[number]) for number in roots} == expected_roots
    assert len(record['transitions']) == len(record['terminal_masks']) == len(states)
    dfa = frozen_dfa()
    masks = [int(even)+sum(1 << (x+1) for x in odd)
             for even, odd in zip(dfa['even_acceptance'], dfa['odd_accepting_digits'])]
    edges = accepting_states = accepting_labels = complement = 0
    for number, encoded in enumerate(states):
        mask, count = check_node(record, number, index)
        edges += count
        accepting_states += bool(mask)
        accepting_labels += mask.bit_count()
        complement += (mask & ~masks[encoded[2]]).bit_count()
    # Closure alone is insufficient: ensure no disconnected claimed states remain.
    reached = bytearray(len(states))
    pending = list(roots)
    for number in roots:
        reached[number] = 1
    for source in pending:
        for _, target in record['transitions'][source]:
            if not reached[target]:
                reached[target] = 1
                pending.append(target)
    assert len(pending) == len(states)
    assert edges == record['transition_count']
    assert accepting_states == record['accepting_state_count']
    assert accepting_labels == record['accepting_center_labels']
    assert complement == record['complement_accepting_center_labels'] == 0
    assert (len(states), edges, accepting_states, accepting_labels) == (1094574, 1271500, 54, 78)
    return {'all_reachable_product_states': len(states), 'reconstructed_transitions': edges,
            'accepting_states': accepting_states, 'accepting_center_labels': accepting_labels,
            'complement_accepting_center_labels': complement,
            'both_parities_and_empty_word_checked': True}


def literal_controls(record, maximum_width=10):
    """Control the graph against direct additions, independently of the proof."""
    @lru_cache(None)
    def read_pairs(pairs):
        if not pairs:
            return frozenset(record['roots'])
        return frozenset(target for source in read_pairs(pairs[:-1])
                         for symbol, target in record['transitions'][source] if symbol == pairs[-1])
    count = positives = 0
    digest = sha256()
    for width in range(maximum_width+1):
        for code in range(7**(width//2)*4**(width % 2)):
            remaining, pairs = code, []
            for _ in range(width//2):
                remaining, symbol = divmod(remaining, 7)
                pairs.append(symbol)
            center = remaining if width % 2 else None
            pairs = tuple(pairs)
            word = tuple(max(symbol-3, 0) for symbol in pairs)
            if center is not None:
                word += (center,)
            word += tuple(min(symbol, 3) for symbol in reversed(pairs))
            following = word
            for _ in range(8):
                following = literal_step(following)
                if following is None:
                    break
            literal = following is not None and description(following) == ((2,)*4+pairs, center)
            recognized = any(record['terminal_masks'][number] & (1 << CENTERS.index(center))
                             for number in read_pairs(pairs))
            assert literal == recognized, (width, code)
            digest.update(f'{width},{code},{int(literal)}\n'.encode())
            count += 1
            positives += literal
    return {'source_width_range': [0, maximum_width], 'all_radial_sources': count,
            'accepted_sources': positives, 'decisions_sha256': digest.hexdigest()}


def validate(data, controls=True, hashes=True):
    assert data['schema'] == 'quaternary-period-four-v1' and data['base'] == 4 and data['map'] == 'Q'
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1277
    assert set(data['source_hashes']) == SOURCES
    if hashes:
        for name, expected in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    for flag in ('retained_leading_zeros', 'empty_source_included', 'all_width_period_four_exclusion_proved'):
        assert data[flag] is True
    for flag in ('state_or_width_cap_used', 'all_temporal_periods_excluded',
                 'every_infinite_orbit_enters_two_map_growth_language_asserted',
                 'ordinary_lychrel_existence_asserted'):
        assert data[flag] is False
    assert data['stationary_pair'] == 2
    assert data['growth_language_equality'] == 'L_4 = L_1 at every finite retained width'
    assert data['excluded_least_normalized_periods_with_predecessor'] == [2, 3, 4]
    result = {'status': ('quaternary_period_four_independently_verified' if controls else 'structural_checks_passed'),
              'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
              'preserved_non_overview_bindings': 1277, 'imports_new_producer_arithmetic': False,
              'frozen_two_map_dfa_independently_reconstructed': True,
              'graph': verify_period_four(data['graph']),
              'all_width_period_four_exclusion_proved': True,
              'all_temporal_periods_excluded': False,
              'every_infinite_orbit_enters_two_map_growth_language_asserted': False,
              'ordinary_lychrel_existence_asserted': False}
    if controls:
        result['literal_controls'] = literal_controls(data['graph'])
        assert result['literal_controls']['all_radial_sources'] == 30812
        assert result['literal_controls']['accepted_sources'] == 29
        assert result['literal_controls']['decisions_sha256'] == '7c3812ded762351f2aa70bf7f3676fbe9ff5832e7bac1065da056e7a39f3851d'
    return result


def main():
    name = 'results/quaternary_period_four_certificate.json.gz'
    raw = (ROOT/name).read_bytes()
    result = validate(json.loads(gzip.decompress(raw)))
    result.update(certificate=name, certificate_sha256=sha256(raw).hexdigest())
    (ROOT/'results/quaternary_period_four_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
