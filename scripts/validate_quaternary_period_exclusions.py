#!/usr/bin/env python3
"""Independently verify exact quaternary Q period-two/three exclusions.

The new producer is not imported. Local arithmetic uses the frozen checker's
full carry-bit enumeration. Middle closure recursively removes the first Q
layer and propagates its extra pair through the remaining layers.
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
    description, independent_rows, literal_step, middle_outputs, preserve,
    verify_graph,
)

CHECKPOINT = 'results/rigidity_checkpoint_verification.json'
CHECKPOINT_SHA = '7b7c56b30e906365ada7fe64fa5b09a3396b37a4327a355915a6d30965230273'
FROZEN_GRAPH = 'results/quaternary_auxiliary_defects_certificate.json.gz'
FROZEN_GRAPH_SHA = 'de279835b19aad497c7bf5c59a9aadce0d4640a272399a23b2a2c989793ac1f7'
SOURCES = {
    'lychrelf/quaternary_period_exclusions.py',
    'scripts/certify_quaternary_period_exclusions.py',
    'scripts/validate_quaternary_period_exclusions.py',
    'tests/test_quaternary_period_exclusions.py',
    'docs/quaternary-period-exclusions.md',
    'lychrelf/quaternary_auxiliary_defects.py',
    'scripts/validate_quaternary_auxiliary_defects.py',
    'docs/quaternary-auxiliary-defects.md',
    'docs/quaternary-auxiliary-normalization.md',
}
CENTERS = (None, 0, 1, 2, 3)
Q_ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))


@lru_cache(None)
def frozen_dfa():
    raw = (ROOT/FROZEN_GRAPH).read_bytes()
    assert sha256(raw).hexdigest() == FROZEN_GRAPH_SHA
    graph = json.loads(gzip.decompress(raw))['dfa']
    verify_graph(graph)
    return graph


def decode_state(encoded, period):
    assert len(encoded) == 3 and all(type(item) is int for item in encoded)
    carries, pending, dfa = encoded
    assert 0 <= carries < 64**(2*period)
    assert 0 <= pending < 7**period and 0 <= dfa < 41
    rows = []
    for position in range(2*period):
        code = (carries//64**position) % 64
        rows.append(tuple((code >> bit) & 1 for bit in range(4))+(code >> 4,))
    queue = tuple((pending//7**position) % 7 for position in range(period))
    return tuple(rows), queue, dfa


@lru_cache(None)
def propagate(rows, symbol):
    """Propagate one paired input through a stack of independent Q rows."""
    paths = {((), symbol)}
    for row in rows:
        paths = {(states+(target,), output)
                 for states, middle in paths
                 for output, target in independent_rows(row, middle)}
    return frozenset(paths)


@lru_cache(None)
def close_stack(rows, center, required_pairs, required_center):
    """Close at the middle by deleting one layer at each recursive call.

    An even input closes to a central digit, with no extra pair. An odd input
    closes to an extra pair; that pair traverses the remaining Q layers before
    their even-input middle can be closed. This is a direct exact boundary
    construction and does not consult any reported terminal mask.
    """
    if not rows:
        return not required_pairs and center == required_center
    for output in middle_outputs(rows[0], center):
        if center is None:
            if close_stack(rows[1:], output, required_pairs, required_center):
                return True
        elif required_pairs:
            for following, last in propagate(rows[1:], output):
                if last == required_pairs[0] and close_stack(
                        following, None, required_pairs[1:], required_center):
                    return True
    return False


def verify_period(record):
    period = record['period']
    assert type(period) is int and period in (2, 3)
    assert record['maps'] == 2*period
    graph = frozen_dfa()
    states = [decode_state(encoded, period) for encoded in record['states']]
    assert len(states) == len(set(states)) == record['state_count']
    index = {state: number for number, state in enumerate(states)}
    expected_roots = {(rows, (2,)*period, 0)
                      for rows in product(Q_ROOTS, repeat=2*period)}
    assert len(record['roots']) == len(set(record['roots'])) == 2**(2*period)
    assert {states[number] for number in record['roots']} == expected_roots
    assert len(record['transitions']) == len(record['terminal_masks']) == len(states)
    edge_count = accepted_states = accepted_labels = complement_labels = 0
    for number, (rows, queue, dfa) in enumerate(states):
        mask = sum(1 << bit for bit, center in enumerate(CENTERS)
                   if close_stack(rows, center, queue, center))
        assert type(record['terminal_masks'][number]) is int
        assert record['terminal_masks'][number] == mask, ('middle', period, number)
        accepted_states += bool(mask)
        accepted_labels += mask.bit_count()
        for bit, center in enumerate(CENTERS):
            if mask & (1 << bit):
                old_accepts = (graph['even_acceptance'][dfa] if center is None
                               else center in graph['odd_accepting_digits'][dfa])
                complement_labels += not old_accepts
        expected = set()
        for symbol in range(7):
            for following, output in propagate(rows, symbol):
                if output == queue[0]:
                    target = following, queue[1:]+(symbol,), graph['transitions'][dfa][symbol]
                    assert target in index, ('missing target', period, number, symbol)
                    expected.add((symbol, index[target]))
        reported = record['transitions'][number]
        assert [tuple(edge) for edge in reported] == sorted(expected), ('edge', period, number)
        edge_count += len(expected)
    reachable, pending = set(record['roots']), list(record['roots'])
    for source in pending:
        for _, target in record['transitions'][source]:
            if target not in reachable:
                reachable.add(target)
                pending.append(target)
    assert len(reachable) == len(states)
    assert edge_count == record['transition_count']
    assert accepted_states == record['accepting_state_count']
    assert accepted_labels == record['accepting_center_labels']
    assert complement_labels == record['complement_accepting_center_labels'] == 0
    assert (len(states), edge_count, accepted_labels) == {
        2: (2866, 3586, 22), 3: (54836, 65850, 42)}[period]
    return {'period': period, 'all_reachable_product_states': len(states),
            'reconstructed_transitions': edge_count,
            'accepted_center_labels': accepted_labels,
            'complement_accepting_center_labels': complement_labels,
            'both_parities_and_empty_word_checked': True}


def verify_literal_controls(records):
    """Compare both complete languages with direct addition through width ten."""
    controls = []
    for record in records:
        period = record['period']

        @lru_cache(None)
        def read_pairs(pairs):
            if not pairs:
                return frozenset(record['roots'])
            return frozenset(target for source in read_pairs(pairs[:-1])
                             for symbol, target in record['transitions'][source]
                             if symbol == pairs[-1])

        total = positives = 0
        digest = sha256()
        for width in range(11):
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
                for _ in range(2*period):
                    following = literal_step(following)
                    if following is None:
                        break
                literal = (following is not None and
                           description(following) == ((2,)*period+pairs, center))
                bit = CENTERS.index(center)
                recognized = any(record['terminal_masks'][state] & (1 << bit)
                                 for state in read_pairs(pairs))
                assert literal == recognized, (period, width, code)
                digest.update(f'{width},{code},{int(literal)}\n'.encode())
                total += 1
                positives += literal
        assert total == 30812
        controls.append({'period': period, 'source_width_range': [0, 10],
                         'all_radial_sources': total, 'accepted_sources': positives,
                         'decisions_sha256': digest.hexdigest()})
    return controls


def validate(data, controls=True, hashes=True):
    assert data['schema'] == 'quaternary-period-exclusions-v1'
    assert data['base'] == 4 and data['map'] == 'Q'
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1248
    assert set(data['source_hashes']) == SOURCES
    if hashes:
        for name, expected in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    for flag in ('retained_leading_zeros', 'empty_source_included',
                 'all_width_period_two_and_three_exclusions_proved'):
        assert data[flag] is True
    for flag in ('all_temporal_periods_excluded',
                 'every_infinite_orbit_enters_two_map_growth_language_asserted',
                 'ordinary_lychrel_existence_asserted'):
        assert data[flag] is False
    assert data['stationary_pair'] == 2
    assert data['excluded_least_normalized_periods'] == [2, 3]
    assert data['growth_language_equality'] == 'L_2 = L_3 = L_1 at every finite retained width'
    assert [record['period'] for record in data['periods']] == [2, 3]
    scout = data['unfinished_period_four_scout']
    assert scout['completed'] is False and scout['mathematical_conclusion'] == 'none'
    assert scout['state_cap'] == 1000000 and scout['states_reached'] == 1000060
    assert scout['unprocessed_states'] == 134364
    result = {
        'status': ('quaternary_period_exclusions_independently_verified'
                   if controls else 'structural_checks_passed'),
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': 1248,
        'imports_new_producer_arithmetic': False,
        'frozen_two_map_dfa_independently_reconstructed': True,
        'periods': [verify_period(record) for record in data['periods']],
        'all_width_period_two_and_three_exclusions_proved': True,
        'all_temporal_periods_excluded': False,
        'every_infinite_orbit_enters_two_map_growth_language_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
    }
    if controls:
        result['literal_controls'] = verify_literal_controls(data['periods'])
    return result


def main():
    name = 'results/quaternary_period_exclusions_certificate.json.gz'
    result = validate(json.loads(gzip.decompress((ROOT/name).read_bytes())))
    result.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/quaternary_period_exclusions_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
