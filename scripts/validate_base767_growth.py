"""Independently rebuild the base-767 basin and exact entry exclusions.

The frozen audit language engine uses forward column enumeration and
subtracted central carry equations; the producer uses inverse columns.
"""
from collections import defaultdict
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_critical_odd_growth import AuditLanguages, forward
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/closure_checkpoint_verification.json'
CHECKPOINT_SHA = '8df73a60e3c6976c4323b7decfb5fc1d8bd2edd2b246530556757fe3c26c1980'
BOUND_FILES = {CHECKPOINT, 'docs/base767-growth.md',
    'scripts/certify_base767_growth.py', 'scripts/validate_base767_growth.py',
    'tests/test_base767_growth.py', 'lychrelf/critical_odd_growth.py',
    'lychrelf/odd_auxiliary_growth.py', 'lychrelf/auxiliary_stationary_rays.py',
    'scripts/validate_critical_odd_growth.py', 'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py', 'docs/critical-odd-growth.md',
    'docs/auxiliary-stationary-rays.md'}


def stationary_word():
    """Find the unique returning fixed-label path using forward arithmetic."""
    root = (0, 0, 1, 1, 1)
    states, seen, edges, reverse = [root], {root}, defaultdict(list), defaultdict(set)
    for state in states:
        for x, y, target in forward(767, state):
            if x != y:
                continue
            edges[state].append((x, target))
            reverse[target].add(state)
            if target not in seen:
                seen.add(target)
                states.append(target)
    live, queue = {root}, [root]
    for target in queue:
        for source in reverse[target]:
            if source not in live:
                live.add(source)
                queue.append(source)
    state, word, visited = root, [], set()
    while state not in visited:
        visited.add(state)
        choices = [(x, target) for x, target in edges[state] if target in live]
        assert len(choices) == 1
        x, state = choices[0]
        word.append(x)
    assert state == root and len(word) == len(live) == 66
    return word


def verify_base(row, patterns=None):
    base = row['base']
    assert base == 767
    pattern = row['stationary_pattern']
    if patterns is None:
        patterns = {767: stationary_word()}
    assert pattern == patterns[base]
    length = len(pattern)
    assert row['pair_count'] == length
    audit = AuditLanguages(base)
    ids, lengths = audit.import_nodes(row['nodes'])
    roots = row['avoiding_roots']
    assert 3 <= len(roots) <= 2*length
    assert all(type(i) is int and 0 <= i < len(ids) for i in roots)
    assert all(i == 0 or lengths[i] == length for i in roots)
    stationary = audit.singleton(pattern)
    assert ids[roots[0]] == stationary and roots[-1] == 0
    assert all(root != 0 for root in roots[:-1])
    flags, basin = [], 0
    for i, root in enumerate(roots):
        actual = ids[root]
        assert row['avoiding_counts'][i] == audit.cardinality(actual)
        basin = audit.join(basin, actual)
        if i+1 < len(roots):
            preimage = audit.predecessor(actual)
            flags.append(audit.accepts(preimage, pattern))
            assert audit.subtract(preimage, stationary) == ids[roots[i+1]]
    assert len(row['avoiding_counts']) == len(roots)
    assert flags == row['stationary_in_preimage'] and flags[0] and not any(flags[1:])
    delay = len(roots)-2
    assert row['maximum_entry_delay'] == delay == 3
    assert 0 <= row['basin_root'] < len(ids) and basin == ids[row['basin_root']]
    assert audit.predecessor(basin) == basin
    assert row['basin_word_count'] == audit.cardinality(basin)
    assert row['basin_node_count'] == audit.node_count(basin)
    boundary = row['boundary']
    assert len(boundary) == 2
    width, current = 2*length, basin
    for entry in boundary:
        width -= 1
        assert entry['source_width'] == width
        root = entry['root']
        assert type(root) is int and 0 <= root < len(ids)
        current = audit.predecessor(current, width)
        assert current == ids[root]
        assert entry['radial_source_count'] == audit.cardinality(current)
    assert current == 0
    threshold = width+1
    assert threshold == 131
    assert row['minimum_initial_width_for_positive_depth'] == threshold > delay
    assert row['minimum_width_decrease_per_stripping'] == 2*length-delay > 0
    assert row['all_finite_width_S_growth_cycles_excluded'] is True
    assert row['exact_finite_boundary_language'] is True
    assert row['unclosed_prefix_paths_asserted_realizable'] is False
    return {'base': base, 'pair_count': length, 'maximum_entry_delay': delay,
        'minimum_initial_width_for_positive_depth': threshold,
        'minimum_width_decrease_per_stripping': 2*length-delay,
        'complete_basin_word_count': row['basin_word_count'],
        'complete_basin_node_count': row['basin_node_count'],
        'certificate_nodes': len(row['nodes']),
        'boundary_source_counts': [entry['radial_source_count'] for entry in boundary]}


def verify_entry_exclusions(records, pattern):
    assert [row['maps'] for row in records] == [1, 2, 3, 4]
    summaries = []
    for row in records:
        assert row['source_width'] == 131
        t, audit = row['maps'], AuditLanguages(767)
        ids, lengths = audit.import_nodes(row['nodes'])
        roots = row['roots']
        assert len(roots) == t+1
        assert all(type(i) is int and 0 <= i < len(ids) for i in roots)
        width, target = 131+t, 1
        if width % 2:
            target = audit.intern((x, target) for x in range(767))
        for _ in range(width//2-66):
            target = audit.intern((x, target) for x in range(1533))
        for x in reversed(pattern):
            target = audit.intern(((x, target),))
        assert ids[roots[0]] == target
        counts = [audit.cardinality(target)]
        for j, root in enumerate(roots[1:], 1):
            target = audit.predecessor(target, width-j)
            assert target == ids[root]
            counts.append(audit.cardinality(target))
        assert target == 0 and row['word_counts'] == counts
        summaries.append({'maps': t, 'source_width': 131,
                          'exact_source_count': 0, 'certificate_nodes': len(row['nodes'])})
    return summaries


def check_scope(data):
    assert data['schema'] == 'base767-growth-v1'
    assert data['proved_minimum_initial_width'] == 132
    assert data['depth_theorem'] == 'S-depth k>=1 implies n>=132+129*(k-1)'
    assert data['mixed_block_count_growth_cycles_excluded'] is True
    assert data['width131_necessary_basin_boundary_is_not_realized_by_S_entry'] is True
    for key in ('arbitrary_Q_orbit_termination_asserted', 'ordinary_lychrel_existence_asserted',
                'all_critical_odd_bases_without_base_bound_asserted'):
        assert data[key] is False


def validate(data, hashes=True):
    check_scope(data)
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1277
    assert set(data['source_hashes']) == BOUND_FILES
    if hashes:
        for name, digest in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    pattern = stationary_word()
    row = verify_base(data['base_result'], {767: pattern})
    entries = verify_entry_exclusions(data['entry_exclusions'], pattern)
    return {'status': 'base767_growth_independently_verified',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': 1277, 'base_result': row,
        'exact_width131_entry_exclusions': entries,
        'proved_minimum_initial_width': 132, 'minimum_width_decrease_per_stripping': 129,
        'imports_producer_arithmetic': False, 'mixed_block_count_growth_cycles_excluded': True,
        'all_width_induction_is_written_mathematics_not_proof_assistant_formalization': True,
        'ordinary_lychrel_existence_asserted': False,
        'arbitrary_Q_orbit_termination_asserted': False}


def main():
    name = 'results/base767_growth_certificate.json.gz'
    data = json.loads(gzip.decompress((ROOT/name).read_bytes()))
    report = validate(data)
    report.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/base767_growth_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
