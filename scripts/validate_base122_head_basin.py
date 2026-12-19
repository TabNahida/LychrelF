"""Independent forward-column and literal-digit audit of the base-122 basin.

The validator imports no new producer module. Boundary images are checked
by complete inverse coverage, independently of the producer's forward image.
"""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_critical_odd_growth import AuditLanguages, literal_q, value
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/structure_checkpoint_verification.json'
CHECKPOINT_SHA = 'd00bbeb7ad1c6141a5f30bfbfe732e7a8e75446b03598ed45eff84874b951203'
HEAD = [119, 126, 111, 141, 82, 77, 88, 66, 109, 146, 72, 96,
        171, 144, 75, 91, 60]
BOUND_FILES = {CHECKPOINT, 'docs/base122-head-basin.md',
    'lychrelf/base122_head_basin.py', 'scripts/certify_base122_head_basin.py',
    'scripts/validate_base122_head_basin.py', 'tests/test_base122_head_basin.py',
    'lychrelf/critical_odd_growth.py', 'lychrelf/odd_auxiliary_growth.py',
    'lychrelf/critical_head_defects.py', 'lychrelf/even_auxiliary_growth.py',
    'lychrelf/stationary_plateau_buffers.py', 'lychrelf/auxiliary_even_stationarity.py',
    'lychrelf/auxiliary_stationary_rays.py', 'lychrelf/auxiliary_image_restrictions.py',
    'scripts/validate_critical_odd_growth.py', 'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py', 'docs/critical-head-defects.md',
    'docs/auxiliary-head-embeddings.md', 'results/critical_head_defects_certificate.json.gz'}


def digits(number, width):
    assert type(number) is int and type(width) is int and width >= 0
    assert 0 <= number < 122**width
    result = []
    for _ in range(width):
        number, digit = divmod(number, 122)
        result.append(digit)
    return result


def radial(word):
    return [word[i]+word[-1-i] for i in range(len(word)//2)]


def replay(saved):
    assert saved and all(len(row) == 2 for row in saved)
    word = digits(*saved[0])
    for number, width in saved:
        assert [value(word, 122), len(word)] == [number, width]
        yield word
        word = literal_q(word, 122)


def verify_mathematics(data):
    assert data['schema'] == 'base122-head-basin-v1' and data['base'] == 122
    assert data['head'] == HEAD
    assert data['maximum_entry_delay_at_width_at_least_34'] == 4
    assert data['proved_minimum_initial_width_for_any_head_occurrence'] == 34
    for key in ('head_occurrence_times_form_one_interval',
                'infinitely_many_head_occurrences_reduce_to_raw_core_persistence'):
        assert data[key] is True
    for key in ('all_Q_orbits_eventually_enter_the_head_asserted',
                'all_Q_orbits_terminate_asserted', 'infinite_finite_Q_seed_asserted',
                'ordinary_lychrel_existence_asserted', 'unclosed_prefix_paths_asserted_realizable'):
        assert data[key] is False
    audit = AuditLanguages(122)
    ids, lengths = audit.import_nodes(data['nodes'])

    def imported(index, length):
        assert type(index) is int and 0 <= index < len(ids)
        assert index == 0 or lengths[index] == length
        return ids[index]

    roots = data['avoiding_roots']
    assert len(roots) == 6
    levels = [imported(index, 17) for index in roots]
    target = audit.singleton(HEAD)
    assert levels[0] == target and levels[-1] == 0 and all(levels[:-1])
    flags = []
    for current, following in zip(levels, levels[1:]):
        preimage = audit.predecessor(current)
        flags.append(audit.accepts(preimage, HEAD))
        assert audit.subtract(preimage, target) == following
    assert flags == data['head_in_preimage'] == [True, False, False, False, False]
    counts = [audit.cardinality(root) for root in levels]
    assert counts == data['avoiding_counts'] == [1, 49151, 73728, 327680, 868352, 0]
    basin = 0
    for root in levels:
        basin = audit.join(basin, root)
    assert imported(data['basin_root'], 17) == basin == audit.predecessor(basin)
    assert data['basin_word_count'] == audit.cardinality(basin) == 1318912
    assert data['basin_node_count'] == audit.node_count(basin) == 159
    assert data['boundary_width'] == 33
    boundary = imported(data['boundary_root'], 17)
    assert boundary == audit.predecessor(basin, 33)
    assert data['boundary_count'] == audit.cardinality(boundary) == 356352
    assert imported(data['width32_preimage_root'], 16) == audit.predecessor(boundary, 32) == 0
    image = imported(data['boundary_image_root'], 17)
    image_words = data['boundary_image_words']
    assert len(image_words) == 11 and image_words == sorted(image_words)
    assert len({tuple(word) for word in image_words}) == 11
    expected_image, preimage_counts = 0, []
    for word in image_words:
        assert len(word) == 17 and all(type(x) is int and 0 <= x < 243 for x in word)
        singleton = audit.singleton(word)
        expected_image = audit.join(expected_image, singleton)
        preimage = audit.predecessor(singleton, 33)
        assert preimage and audit.subtract(preimage, boundary) == 0
        preimage_counts.append(audit.cardinality(preimage))
    assert image == expected_image
    assert audit.predecessor(image, 33) == boundary
    assert data['boundary_image_preimage_counts'] == preimage_counts
    assert sum(preimage_counts) == audit.cardinality(boundary)
    traces = data['boundary_exit_traces']
    assert len(traces) == len(image_words)
    exit_counts = {}
    for image_word, trace in zip(image_words, traces):
        assert trace['initial_radial_word'] == image_word
        saved = trace['states']
        assert saved[0][1] == 34 and 2 <= len(saved) <= 4
        assert trace['maps_until_basin_exit'] == len(saved)-1
        trajectory = list(replay(saved))
        assert radial(trajectory[0]) == image_word
        for i, word in enumerate(trajectory):
            actual_prefix = radial(word)[:17]
            assert actual_prefix != HEAD
            assert audit.accepts(basin, actual_prefix) == (i != len(trajectory)-1)
        exit_counts[len(saved)-1] = exit_counts.get(len(saved)-1, 0)+1
    delayed = data['four_map_first_entry_witness']
    assert len(delayed) == 5 and delayed[0][1] >= 34
    trajectory = list(replay(delayed))
    assert all(radial(word)[:17] != HEAD for word in trajectory[:-1])
    assert radial(trajectory[-1])[:17] == HEAD
    return {'complete_avoiding_language_counts': counts,
            'basin_word_count': audit.cardinality(basin), 'basin_node_count': audit.node_count(basin),
            'certificate_nodes': len(data['nodes']), 'boundary_source_count': audit.cardinality(boundary),
            'boundary_image_count': len(image_words), 'boundary_image_preimage_counts': preimage_counts,
            'boundary_image_exit_counts': exit_counts,
            'literal_four_map_first_entry_witness_verified': True,
            'image_completeness_method': 'exact inverse coverage of every boundary source'}


def validate(data, hashes=True):
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1315
    assert set(data['source_hashes']) == BOUND_FILES
    if hashes:
        for name, digest in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    row = verify_mathematics(data)
    scout = data['failed_forward_scout']
    assert scout['state_cap'] == 100000 and scout['discovered_states'] >= scout['state_cap']
    assert scout['pending_states'] > 0 and scout['exhausted'] is False
    assert scout['used_as_a_nonreturn_proof'] is False
    return {'status': 'base122_head_basin_independently_verified',
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 1315, 'mathematical_checks': row,
            'proved_maximum_first_entry_time': 4, 'proved_minimum_initial_width': 34,
            'all_width_no_departure_and_return': True,
            'boundary_image_completeness_independently_checked': True,
            'forward_scout_counts_independently_reenumerated': False,
            'forward_scout_used_for_any_theorem': False,
            'imports_new_producer_arithmetic': False,
            'all_time_consequences_are_written_mathematics_not_proof_assistant_formalization': True,
            'infinite_finite_Q_seed_asserted': False, 'ordinary_lychrel_existence_asserted': False}


def main():
    name = 'results/base122_head_basin_certificate.json.gz'
    data = json.loads(gzip.decompress((ROOT/name).read_bytes()))
    report = validate(data)
    report.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/base122_head_basin_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
