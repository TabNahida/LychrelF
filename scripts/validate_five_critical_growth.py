"""Independently rebuild the base-five basin, rank, and every boundary orbit.

Forward digit/carry enumeration reconstructs all necessary predecessors.
Literal digit arrays replay the complete finite boundary closure. The
all-width theorem additionally uses the induction in the bound document.
"""
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/transport_checkpoint_verification.json'
CHECKPOINT_SHA = '26e9af7d4f08a2276aa75f7a023d6abef7d872e0b1493084646c12920d7d12d6'
BOUND_FILES = {CHECKPOINT, 'docs/five-critical-growth.md', 'lychrelf/five_critical_growth.py',
    'scripts/certify_five_critical_growth.py', 'scripts/validate_five_critical_growth.py',
    'tests/test_five_critical_growth.py', 'docs/auxiliary-stationary-rays.md',
    'docs/odd-auxiliary-growth.md', 'lychrelf/auxiliary_stationary_rays.py',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py'}
PATTERN = (3, 2, 3, 6, 5, 6, 5, 2)
ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))


@lru_cache(None)
def forward(state):
    c, d, e, f, pending = state
    result = []
    for symbol in range(9):
        cc, low_first = divmod(symbol+c, 5)
        for dd in (0, 1):
            high_first = symbol+dd-5*d
            if not 0 <= high_first < 5:
                continue
            ee, low_second = divmod(low_first+high_first+e, 5)
            for ff in (0, 1):
                high_second = low_first+high_first+ff-5*f
                if 0 <= high_second < 5:
                    result.append((symbol, low_second+pending, (cc, dd, ee, ff, high_second)))
    return result


def paths_emitting(word):
    current = {(state, ()) for state in ROOTS}
    for output in word:
        current = {(target, inputs+(symbol,)) for state, inputs in current
                   for symbol, actual, target in forward(state) if actual == output}
    return current


def verify_graph(record):
    words = [tuple(word) for word in record['words']]
    assert words == sorted(set(words))
    assert all(len(word) == 8 and all(type(s) is int and 0 <= s <= 8 for s in word) for word in words)
    index = {word: i for i, word in enumerate(words)}
    word_set = set(index)
    root = record['stationary_vertex']
    assert words[root] == PATTERN and record['only_cyclic_edge'] == [root, root]
    expected = set()
    for target, word in enumerate(words):
        sources = {inputs for _, inputs in paths_emitting(word)}
        assert sources <= word_set
        expected.update((index[source], target) for source in sources)
    assert [tuple(edge) for edge in record['edges']] == sorted(expected)
    assert record['complete_necessary_preimage_relation'] is True
    assert record['unclosed_paths_asserted_realizable'] is False
    successors = {i: set() for i in range(len(words))}
    predecessors = {i: set() for i in range(len(words))}
    for a, z in expected:
        successors[a].add(z)
        predecessors[z].add(a)
    assert successors[root] == {root}
    ranks = record['ranks']
    assert len(ranks) == len(words) and all(type(rank) is int and rank >= 0 for rank in ranks)
    assert ranks[root] == 0
    for source in range(len(words)):
        if source != root:
            assert successors[source]
            assert all(ranks[source] > ranks[target] for target in successors[source])
            assert ranks[source] == 1+max(ranks[target] for target in successors[source])
    assert record['maximum_rank'] == max(ranks) == 14
    assert record['rank_histogram'] == [ranks.count(rank) for rank in range(15)]
    current, sizes = {root}, [1]
    while True:
        following = current | {source for target in current for source in predecessors[target]}
        sizes.append(len(following))
        if following == current:
            break
        current = following
    assert current == set(range(len(words))) and record['backward_layer_sizes'] == sizes
    return words, index


def verify_boundary_source_set(words, record):
    expected = set()
    for target in words:
        for (c, d, e, f, pending), inputs in paths_emitting(target[:-1]):
            for middle in range(5):
                intermediate = 2*middle+c-5*d
                low_output = 2*intermediate+e-5*f
                if 0 <= intermediate < 5 and 0 <= low_output < 5 and low_output+pending == target[-1]:
                    expected.add((inputs, middle))
    saved = [(tuple(row['input_pairs']), row['center_digit']) for row in record['sources']]
    assert saved == sorted(expected)
    assert record['source_width'] == 15 and record['source_count'] == len(expected) == 3129
    assert record['complete_boundary_closure'] is True
    return expected


def word_value(word):
    value = 0
    for digit in reversed(word):
        value = 5*value+digit
    return value


def word_from_integer(value, width):
    assert type(width) is int and width >= 0 and 0 <= value < 5**width
    word = []
    for _ in range(width):
        value, digit = divmod(value, 5)
        word.append(digit)
    return word


def literal_q(word):
    carry, intermediate = 0, []
    for low, high in zip(word, reversed(word)):
        carry, digit = divmod(low+high+carry, 5)
        intermediate.append(digit)
    if carry:
        return None
    carry, output = 1, []
    for low, high in zip(intermediate, reversed(intermediate)):
        carry, digit = divmod(low+high+carry, 5)
        output.append(digit)
    return output+[carry]


def radial(word):
    return tuple(word[i]+word[-1-i] for i in range(len(word)//2))


def stationary_depth(word):
    pairs, blocks = radial(word), 0
    while pairs[8*blocks:8*(blocks+1)] == PATTERN:
        blocks += 1
    return blocks


def verify_boundary_orbits(record, index):
    outputs, successful, hits, total, max_depth = set(), [], 0, 0, 0
    for row in record['sources']:
        pattern, center = row['input_pairs'], row['center_digit']
        low = [min(symbol, 4) for symbol in pattern]
        high = [symbol-digit for symbol, digit in zip(pattern, low)]
        word = low+[center]+list(reversed(high))
        assert len(word) == 15 and word_value(word) == row['source_value']
        times, depth_max = [], 0
        assert type(row['successful_maps']) is int and 0 <= row['successful_maps'] <= 23
        for elapsed in range(row['successful_maps']+1):
            depth = stationary_depth(word)
            depth_max = max(depth_max, depth)
            if depth:
                times.append(elapsed)
            following = literal_q(word)
            if elapsed == row['successful_maps']:
                assert following is None
                break
            assert following is not None
            word = following
            if elapsed == 0:
                outputs.add(index[radial(word)[:8]])
        assert row['S_times'] == times and row['maximum_S_depth'] == depth_max
        assert row['failure_value'] == word_value(word) and row['failure_width'] == len(word)
        successful.append(row['successful_maps'])
        hits += bool(times)
        total += len(times)
        max_depth = max(max_depth, depth_max)
    assert record['maximum_successful_maps'] == max(successful) == 23
    assert record['sources_hitting_S'] == hits == 240
    assert record['total_S_appearances'] == total == 912
    assert record['maximum_S_depth'] == max_depth == 1
    assert record['output_basin_vertices'] == sorted(outputs)
    assert record['output_prefix_count'] == len(outputs) == 76
    assert record['every_boundary_orbit_replayed_to_failure'] is True
    return {'complete_boundary_sources': len(successful), 'maximum_successful_maps': 23,
            'sources_hitting_S': hits, 'total_S_appearances': total,
            'maximum_S_depth': max_depth, 'all_boundary_orbits_replayed_to_failure': True}


def verify_counterexample(record):
    states = record['states']
    assert states[0] == [117209275, 15] and len(states) == 4
    word = word_from_integer(*states[0])
    prefixes = [list(radial(word)[:8])]
    for state in states[1:]:
        word = literal_q(word)
        assert word is not None and state == [word_value(word), len(word)]
        prefixes.append(list(radial(word)[:8]))
    assert record['radial_prefixes'] == prefixes and stationary_depth(word) == 1
    assert record['source_width'] == 15 < 16 and record['target_S_depth'] == 1
    assert record['old_sixteen_digits_per_block_bound_is_false'] is True
    assert record['new_depth_bound_satisfied'] is True


def check_scope(data):
    assert data['schema'] == 'five-critical-growth-v1' and data['base'] == 5
    assert data['stationary_pattern'] == list(PATTERN)
    assert data['depth_bound'] == {'formula': '1+max(0,floor((n-14)/2))',
        'outer_digits_removed': 16, 'maximum_entry_delay': 14,
        'minimum_initial_width_decrease': 2, 'small_width_maximum': 15,
        'small_width_depth_bound': 1, 'valid_for_every_nonnegative_initial_width': True,
        'valid_at_every_defined_iteration': True}
    for key in ('all_finite_seed_S_growth_cycles_excluded', 'mixed_block_count_growth_cycles_excluded'):
        assert data[key] is True
    for key in ('arbitrary_Q_orbit_termination_asserted', 'ordinary_lychrel_existence_asserted',
                'one_fixed_finite_seed_infinite_survival_asserted',
                'finite_boundary_checks_used_as_unbounded_proof_without_rank_and_induction'):
        assert data[key] is False


def validate(data, hashes=True):
    check_scope(data)
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1212
    assert set(data['source_hashes']) == BOUND_FILES
    if hashes:
        for name, digest in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    words, index = verify_graph(data['graph'])
    verify_boundary_source_set(words, data['boundary'])
    boundary = verify_boundary_orbits(data['boundary'], index)
    verify_counterexample(data['depth_counterexample'])
    return {'status': 'five_critical_growth_independently_verified',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': 1212, 'imports_producer_arithmetic': False,
        'complete_basin_vertices': len(words), 'complete_basin_edges': len(data['graph']['edges']),
        'maximum_rank': 14, 'only_cycle_is_stationary_self_loop': True,
        'complete_boundary': boundary, 'literal_old_bound_counterexample_replayed': True,
        'uniform_depth_bound': '1+max(0,floor((n-14)/2))',
        'all_finite_seed_S_growth_cycles_excluded': True,
        'all_width_induction_is_written_mathematics_not_proof_assistant_formalization': True,
        'arbitrary_Q_orbit_termination_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'one_fixed_finite_seed_infinite_survival_asserted': False}


def main():
    name = 'results/five_critical_growth_certificate.json.gz'
    data = json.loads(gzip.decompress((ROOT/name).read_bytes()))
    report = validate(data)
    report.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/five_critical_growth_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
