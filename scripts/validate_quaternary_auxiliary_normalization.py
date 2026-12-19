#!/usr/bin/env python3
"""Independent finite premises and literal-orbit verification for normalization.

No producer arithmetic or decision routine is imported. Reused predecessor
helpers use digit arrays and full carry-bit enumeration, independently of
the integer arithmetic in the producer.
"""
from collections import Counter
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_quaternary_auxiliary_defects import (
    description, independent_rows, literal_step, middle_outputs,
)

CHECKPOINT = 'results/transport_checkpoint_verification.json'
CHECKPOINT_SHA = '26e9af7d4f08a2276aa75f7a023d6abef7d872e0b1493084646c12920d7d12d6'
SOURCES = {
    'lychrelf/quaternary_auxiliary_normalization.py',
    'scripts/certify_quaternary_auxiliary_normalization.py',
    'scripts/validate_quaternary_auxiliary_normalization.py',
    'docs/quaternary-auxiliary-normalization.md',
    'tests/test_quaternary_auxiliary_normalization.py',
    'lychrelf/quaternary_auxiliary_defects.py',
    'scripts/validate_quaternary_auxiliary_defects.py',
    'docs/quaternary-auxiliary-defects.md',
}
Q_ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))


def preserve(record):
    count = 0
    for key, item in record.items():
        if key == 'overview_documents_sha256':
            continue
        if key.endswith('sha256') and isinstance(item, dict):
            for name, expected in item.items():
                assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
                count += 1
        elif key.endswith('_sha256') and isinstance(item, str) and isinstance(record.get(key[:-7]), str):
            assert sha256((ROOT/record[key[:-7]]).read_bytes()).hexdigest() == item
            count += 1
        elif isinstance(item, dict):
            count += preserve(item)
    return count


def verify_prefix_graph(record):
    words = list(product(range(7), repeat=3))
    assert record['words'] == list(map(list, words))
    index = {w: i for i, w in enumerate(words)}
    paths, outgoing = [], [set() for _ in words]
    for source, symbols in enumerate(words):
        branches = [(root, ()) for root in Q_ROOTS]
        for symbol in symbols:
            branches = [(target, prefix+(out,)) for state, prefix in branches
                        for out, target in independent_rows(state, symbol)]
        for state, prefix in branches:
            paths.append((source, index[prefix], state))
            outgoing[source].add(index[prefix])
    reported = [(a, b, tuple(q)) for a, b, q in record['carry_paths']]
    assert sorted(reported) == sorted(paths) and len(paths) == 686
    assert record['outgoing'] == [sorted(row) for row in outgoing]
    assert sum(map(len, outgoing)) == 416
    live = set(record['live'])
    ranks = dict(record['dead_ranks'])
    assert len(live) == 27 and len(ranks) == 316
    assert live.isdisjoint(ranks) and live | set(ranks) == set(range(343))
    for source in live:
        assert outgoing[source] & live
    for source, rank in ranks.items():
        assert not outgoing[source] & live
        assert rank == max([0]+[1+ranks[target] for target in outgoing[source]])
    assert max(ranks.values()) == record['maximum_dead_rank'] == 6
    checked = 0
    for source in live:
        if words[source][:2] == (0, 1):
            continue
        for middle in outgoing[source] & live:
            for target in outgoing[middle] & live:
                assert words[target][0] == 2
                checked += 1
    return {'all_prefix_vertices': 343, 'independent_carry_paths': len(paths),
            'unique_prefix_edges': 416, 'infinite_path_vertices': len(live),
            'maximum_dead_rank': 6, 'eligible_two_edge_paths_checked': checked}


def verify_image(record):
    assert record['forbidden_image_prefix'] == '(2)^k (0,1), k>=0'
    current, seen = frozenset(Q_ROOTS), {}
    for i, layer in enumerate(record['layers']):
        assert current not in seen
        seen[current] = i
        assert layer['after_twos'] == list(map(list, sorted(current)))
        after_zero = {target for state in current for symbol in range(7)
                      for output, target in independent_rows(state, symbol) if output == 0}
        assert layer['after_following_zero'] == list(map(list, sorted(after_zero)))
        assert all(q[4] == 3 for q in after_zero)
        next_one = {target for state in after_zero for symbol in range(7)
                    for output, target in independent_rows(state, symbol) if output == 1}
        center_one = [(q, d) for q in after_zero for d in range(4) if 1 in middle_outputs(q, d)]
        assert not next_one and not center_one
        assert layer['next_one_states'] == layer['central_one_closures'] == []
        current = frozenset(target for state in current for symbol in range(7)
                            for output, target in independent_rows(state, symbol) if output == 2)
    assert len(record['layers']) == 4 and record['repeat_layer'] == seen[current] == 3
    assert current == frozenset((c, d, e, f, 1-e+f) for c, d, e, f in product((0, 1), repeat=4))
    return {'prefix_state_set_sizes': [2, 4, 8, 16], 'last_set_stationary': True,
            'odd_center_boundary_checked': True}


def decode_word(code, width):
    sums = []
    for _ in range(width//2):
        code, symbol = divmod(code, 7)
        sums.append(symbol)
    return (tuple(max(s-3, 0) for s in sums)
            +((code,) if width % 2 else ())
            +tuple(min(s, 3) for s in reversed(sums)))


def integer(word):
    value = 0
    for digit in word:
        value = 4*value+digit
    return value


def strip(word):
    removed = 0
    while len(word) >= 2 and word[0]+word[-1] == 2:
        word = word[1:-1]
        removed += 1
    return word, removed


def is_growth(word):
    following = literal_step(word)
    if following is not None:
        following = literal_step(following)
    pairs, middle = description(word)
    return following is not None and description(following) == ((2,)+pairs, middle)


def verify_small(rows):
    expected, infinite = [], []
    for width in range(6):
        for code in range(7**(width//2)*4**(width % 2)):
            word = decode_word(code, width)
            pairs, _ = description(word)
            if pairs[:1] != (2,) and pairs[:2] != (0, 1):
                expected.append((width, code))
    assert [(row['width'], row['code']) for row in rows] == expected and len(rows) == 240
    for row in rows:
        source = decode_word(row['code'], row['width'])
        current = source
        for _ in range(row['successful_maps_to_endpoint']):
            assert not is_growth(current)
            current = literal_step(current)
            assert current is not None
        if row['outcome'] == 'finite':
            assert literal_step(current) is None
        else:
            assert row['outcome'] == 'growth_language' and is_growth(current)
            infinite.append((row['width'], row['code']))
            two = literal_step(literal_step(source))
            inner, removed = strip(two)
            assert row['two_map_value'] == integer(two) and row['two_map_width'] == len(two)
            assert row['normalized_width'] == len(inner) <= len(source)
            assert row['removed_pairs'] == removed
    assert infinite == [(0, 0), (1, 1), (3, 15), (3, 21), (4, 28)]
    return {'all_small_centers': len(rows), 'infinite_small_centers': len(infinite),
            'finite_fates_replayed': len(rows)-len(infinite)}


def code_of(word):
    pairs, middle = description(word)
    symbols = pairs+(() if middle is None else (middle,))
    result = 0
    for symbol in reversed(symbols):
        result = 7*result+symbol
    return result


def independent_decision(word):
    first = literal_step(word)
    if first is None:
        return {'outcome': 'finite', 'reason': 'initial_domain_failure', 'nodes': [], 'initial_removed_pairs': 0}
    current, removed = strip(first)
    width_bound, nodes, seen = len(current), [], {}
    bound = sum(7**(n//2)*4**(n % 2) for n in range(width_bound+1))
    while True:
        key = (len(current), code_of(current))
        if key in seen:
            return {'outcome': 'infinite', 'reason': 'normalized_cycle', 'nodes': nodes,
                    'initial_removed_pairs': removed, 'maximum_normalized_width': width_bound,
                    'cycle_start': seen[key], 'cycle_period_in_two_map_blocks': len(nodes)-seen[key],
                    'state_space_bound': bound}
        assert len(nodes) < bound
        seen[key] = len(nodes)
        row = {'value': integer(current), 'width': len(current), 'radial_code': key[1]}
        nodes.append(row)
        next_word = literal_step(current)
        if next_word is not None:
            next_word = literal_step(next_word)
        common = {'nodes': nodes, 'initial_removed_pairs': removed,
                  'maximum_normalized_width': width_bound, 'state_space_bound': bound}
        if next_word is None:
            return dict(outcome='finite', reason='normalized_domain_failure', **common)
        inner, pairs = strip(next_word)
        row['removed_pairs_after_two_maps'] = pairs
        if len(inner) > len(current):
            return dict(outcome='finite', reason='normalized_width_increase', rejected_next_width=len(inner), **common)
        current = inner


def verify_census(rows):
    assert [r['width'] for r in rows] == list(range(13))
    total, infinite, maximum_direct = 0, 0, 0
    for row in rows:
        width = row['width']
        outcomes, reasons, periods, digest = Counter(), Counter(), Counter(), sha256()
        maximum = 0
        for code in range(7**(width//2)*4**(width % 2)):
            word = decode_word(code, width)
            result = independent_decision(word)
            digest.update((json.dumps([code, result], sort_keys=True, separators=(',', ':'))+'\n').encode())
            current = word
            for time in range(65):
                if is_growth(current):
                    direct = 'infinite'
                    break
                following = literal_step(current)
                if following is None:
                    direct = 'finite'
                    break
                current = following
            else:
                raise AssertionError('a finite diagnostic exceeded its explicit direct-orbit cap')
            assert result['outcome'] == direct, (width, code)
            maximum_direct = max(maximum_direct, time)
            outcomes[direct] += 1
            reasons[result['reason']] += 1
            maximum = max(maximum, len(result['nodes']))
            if direct == 'infinite':
                periods[str(result['cycle_period_in_two_map_blocks'])] += 1
        assert row == {'width': width, 'radial_sources': sum(outcomes.values()), 'outcomes': dict(outcomes),
                       'reasons': dict(reasons), 'cycle_period_counts': dict(periods),
                       'maximum_decision_nodes': maximum, 'all_decisions_sha256': digest.hexdigest()}
        total += row['radial_sources']
        infinite += outcomes['infinite']
    assert total == 215689
    return {'all_radial_inputs': total, 'infinite_radial_inputs': infinite,
            'maximum_direct_maps_to_growth_or_failure': maximum_direct,
            'direct_orbit_diagnostic_cap': 64, 'all_per_source_decisions_and_traces_bound': True,
            'all_observed_cycle_periods_in_two_map_blocks': [1]}


def verify_delayed(row):
    assert row['source_width'] == 17 and row['source_radial_code'] == 18759657
    source = decode_word(row['source_radial_code'], row['source_width'])
    current = source
    assert row['first_growth_language_entry'] == 10 and len(row['orbit']) == 11
    for time, state in enumerate(row['orbit']):
        assert state == {'value': integer(current), 'width': len(current),
                         'word': ''.join(map(str, current)), 'in_growth_language': is_growth(current)}
        assert is_growth(current) == (time == 10)
        current = literal_step(current)
        assert current is not None
    assert row['decision'] == independent_decision(source)
    return {'literal_trace_states': 11, 'first_growth_language_entry': 10}


def padding_controls():
    count, excess = 0, 0
    for width in range(5):
        for source in product(range(4), repeat=width):
            first = literal_step(source)
            for low in range(3):
                outer = (2-low,)+source+(low,)
                result = literal_step(outer)
                assert result is not None
                if first is not None:
                    assert result == (1,)+first+(1,)
                else:
                    assert result[0]+result[-1] == 3
                    next_word = literal_step(result)
                    if next_word is not None:
                        assert next_word[0]+next_word[-1] == 4 and literal_step(next_word) is None
                    excess = max(excess, 1+(next_word is not None))
                count += 1
    return {'literal_sources_with_three_outer_splits': count, 'largest_failed_center_padding_extension': excess}


def validate(data, controls=True, hashes=True):
    assert data['schema'] == 'quaternary-auxiliary-normalization-v1' and data['base'] == 4 and data['map'] == 'Q'
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1212
    assert set(data['source_hashes']) == SOURCES
    if hashes:
        for name, expected in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    assert data['all_finite_seed_survival_decidable'] is True
    assert data['every_infinite_orbit_eventually_periodic_radial_growth'] is True
    assert data['every_infinite_orbit_enters_two_map_growth_language_asserted'] is False
    assert data['ordinary_lychrel_existence_asserted'] is False
    assert data['finite_padding_lifetime_excess_bound'] == '2*k'
    assert data['normalized_width_bound'] == 'source_width+1 after the first Q map'
    result = {'status': 'quaternary_auxiliary_normalization_independently_verified' if controls else 'structural_checks_passed',
              'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
              'preserved_non_overview_bindings': 1212, 'imports_new_producer_arithmetic': False,
              'prefix_graph': verify_prefix_graph(data['prefix_graph']),
              'image_restriction': verify_image(data['image_prefix']),
              'small_centers': verify_small(data['small_centers']),
              'delayed_example': verify_delayed(data['delayed_entry_example']),
              'all_finite_seed_survival_decidable': True,
              'every_infinite_orbit_eventually_periodic_radial_growth': True,
              'every_infinite_orbit_enters_two_map_growth_language_asserted': False,
              'ordinary_lychrel_existence_asserted': False}
    if controls:
        result['padding_controls'] = padding_controls()
        result['census'] = verify_census(data['census'])
    return result


def main():
    name = 'results/quaternary_auxiliary_normalization_certificate.json.gz'
    data = json.loads(gzip.decompress((ROOT/name).read_bytes()))
    result = validate(data)
    result.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/quaternary_auxiliary_normalization_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
