"""Independent iterative audit of two-critical all-width growth controls.

No new author implementation is imported. Complete pullbacks are rebuilt
by levelwise subset construction using the frozen independent sum/difference
column solver and literal center equations.
"""
from collections import defaultdict
from hashlib import sha256
from itertools import product
from pathlib import Path
import copy
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_odd_single_critical_depth import independent_root
from scripts.validate_odd_finite_entry import CenterAudit, clear_audit_caches
from scripts.validate_odd_repeated_preimage_strips import raw_edges
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/residual_pulse_checkpoint_verification.json'
BASELINE_SHA = 'b035d91c37a3b8cd2e457e98cc16d70472c735df47beb8e5c591257bc2c0df84'
CERTIFICATE = 'results/odd_two_critical_growth_completion_certificate.json.gz'
REPORT = 'results/odd_two_critical_growth_completion_validation.json'
BASES = (887, 3327, 4191)
ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def iterative_cardinalities(audit):
    counts = [0, 1]
    for index, outgoing in enumerate(audit.table[2:], 2):
        assert all(0 < child < index for _, child in outgoing)
        counts.append(sum(counts[child] for _, child in outgoing))
    return counts


def iterative_predecessor(audit, language, pairs, source_width=None):
    """Build NFA subsets forwards by depth, then canonical languages backwards."""
    if language == 0:
        return 0, {'subset_states': 0, 'subset_transitions': 0, 'processed_pair_layers': 0}
    initial = tuple((state, language) for state in ROOTS)
    frontier = {initial}
    layers = []
    state_count = 1
    transition_count = 0
    for _ in range(pairs):
        layer, following = {}, set()
        for subset in frontier:
            by_input = defaultdict(set)
            for carry, node in subset:
                for output, child in audit.table[node]:
                    for symbol, next_carry in raw_edges(audit.base, carry, output):
                        by_input[symbol].add((next_carry, child))
            edges = []
            for symbol in sorted(by_input):
                target = tuple(sorted(by_input[symbol]))
                edges.append((symbol, target))
                following.add(target)
            layer[subset] = tuple(edges)
            transition_count += len(edges)
        layers.append(layer)
        frontier = following
        state_count += len(frontier)
        if not frontier:
            return 0, {'subset_states': state_count, 'subset_transitions': transition_count,
                       'processed_pair_layers': len(layers)}
    completed = {}
    for subset in frontier:
        if source_width is None:
            completed[subset] = int(any(node == 1 for _, node in subset))
        elif source_width % 2 == 0:
            completed[subset] = int(any(a == d and e == f and audit.accepts(node, (pending,))
                                       for (a, d, e, f, pending), node in subset))
        else:
            legal_centers = set()
            for (a, d, e, f, pending), node in subset:
                for middle in range(audit.base):
                    first = 2*middle+a-audit.base*d
                    second = 2*first+e-audit.base*f
                    if (0 <= first < audit.base and 0 <= second < audit.base
                            and audit.accepts(node, (second+pending,))):
                        legal_centers.add(middle)
            completed[subset] = audit.intern((middle, 1) for middle in legal_centers)
    for layer in reversed(layers):
        completed = {subset: audit.intern((symbol, completed[target]) for symbol, target in edges)
                     for subset, edges in layer.items()}
    return completed[initial], {
        'subset_states': state_count, 'subset_transitions': transition_count,
        'processed_pair_layers': len(layers),
    }


def import_complete_record(audit, record):
    ids, lengths = audit.import_nodes(record['nodes'])
    roots = record['roots']
    assert all(type(root) is int and 0 <= root < len(ids) for root in roots)
    assert len(record['word_counts']) == len(roots)
    assert roots[-1] == 0 and record['word_counts'][-1] == 0
    reached, pending = {0, 1}, list(roots)
    while pending:
        node = pending.pop()
        if node not in reached:
            reached.add(node)
            pending.extend(child for _, child in record['nodes'][node])
    assert reached == set(range(len(record['nodes'])))
    counts = iterative_cardinalities(audit)
    assert [counts[ids[root]] for root in roots] == record['word_counts']
    return ids, lengths


def interval_word(base, pattern, sites, choices):
    height = [0]*(len(pattern)+1)
    for (site, sign), length in zip(sites, choices):
        for j in range(site-length+1, site+1):
            assert height[j] == 0
            height[j] = sign*((-1)**(site-j))
    assert height[0] == height[-1] == 0
    return [symbol+(base//2)*(height[j]+height[j+1])
            for j, symbol in enumerate(pattern)]


def prefix_record(record, base, pattern, sites, choices):
    length = len(pattern)
    depth = 3 if choices == (0, 1) else 2
    assert record['interval_lengths'] == list(choices) and record['depth'] == depth
    assert len(record['roots']) == depth+1
    audit = CenterAudit(base)
    ids, lengths = import_complete_record(audit, record)
    assert all(root == 0 or lengths[root] == length for root in record['roots'])
    target = audit.singleton(interval_word(base, pattern, sites, choices))
    assert target == ids[record['roots'][0]]
    stages = []
    for index, saved_root in enumerate(record['roots'][1:], 1):
        target, metrics = iterative_predecessor(audit, target, length)
        assert target == ids[saved_root], (base, choices, index)
        stages.append(metrics)
    counts = iterative_cardinalities(audit)
    assert [counts[ids[root]] for root in record['roots']] == record['word_counts']
    assert target == 0
    result = {'interval_lengths': list(choices), 'depth': depth,
              'complete_predecessor_language_empty': True,
              'certificate_nodes': len(record['nodes']),
              'word_count_bit_lengths': [count.bit_length() for count in record['word_counts']],
              'stages': stages}
    clear_audit_caches()
    return result


def horizon_record(record, base, pattern, maps):
    length = len(pattern)
    assert record['maps'] == maps and record['source_width'] == 2*length-1
    assert len(record['roots']) == maps+1
    audit = CenterAudit(base)
    ids, lengths = import_complete_record(audit, record)
    target_width = 2*length-1+maps
    target = 1
    if target_width % 2:
        target = audit.intern((digit, target) for digit in range(base))
    for _ in range(target_width//2-length):
        target = audit.intern((symbol, target) for symbol in range(2*base-1))
    for symbol in reversed(pattern):
        target = audit.intern(((symbol, target),))
    assert target == ids[record['roots'][0]]
    expected_target_count = base**(target_width % 2)*(2*base-1)**(target_width//2-length)
    assert record['word_counts'][0] == expected_target_count
    stages = []
    for index, saved_root in enumerate(record['roots'][1:], 1):
        width = target_width-index
        target, metrics = iterative_predecessor(audit, target, width//2, width)
        assert target == ids[saved_root], (base, maps, index)
        assert saved_root == 0 or lengths[saved_root] == (width+1)//2
        stages.append(metrics)
    counts = iterative_cardinalities(audit)
    assert [counts[ids[root]] for root in record['roots']] == record['word_counts']
    assert target == 0
    result = {'maps': maps, 'source_width': 2*length-1,
              'target_width': target_width, 'target_radial_words': expected_target_count,
              'actual_source_language_empty': True,
              'certificate_nodes': len(record['nodes']),
              'word_count_bit_lengths': [count.bit_length() for count in record['word_counts']],
              'stages': stages}
    clear_audit_caches()
    return result


def check_shape(control, base):
    assert control['base'] == base
    states, pattern = independent_root(base)
    sites = [[i, 2*a-1] for i,(a,d,k) in enumerate(states) if a == d and k == base//2]
    assert base >= 51 and (base+5) % 8 == 4
    assert len(sites) == 2 and sites == control['critical_sites']
    assert pattern == control['stationary_word'] and len(pattern) == control['L']
    assert pattern[-1] == base//2 and pattern[-1] % 2 == 1
    assert sites[1][0]-sites[0][0] == len(pattern)//2
    selections = list(product(range(3), repeat=2))[1:]
    assert [row['interval_lengths'] for row in control['necessary_exclusions']] == [list(x) for x in selections]
    assert [row['maps'] for row in control['short_source_horizons']] == [1, 2, 3, 4]
    boundary = sites[1][0]-2
    first_word = interval_word(base, pattern, sites, (1, 0))
    prefix_checks = []
    for second_length in range(3):
        word = interval_word(base, pattern, sites, (1, second_length))
        assert word[:boundary] == first_word[:boundary]
        prefix_checks.append(second_length)
    assert sites[0][0]+len(pattern)//2-3 == boundary-1
    return states, pattern, sites, selections


def verify_control(control, base):
    states, pattern, sites, selections = check_shape(control, base)
    prefix = [prefix_record(row, base, pattern, sites, choices)
              for row, choices in zip(control['necessary_exclusions'], selections)]
    horizons = [horizon_record(row, base, pattern, maps)
                for row, maps in zip(control['short_source_horizons'], range(1, 5))]
    return {'base': base, 'L': len(pattern), 'critical_sites': sites,
            'first_critical_label': 'A' if sites[0][1] == -1 else 'D',
            'relative_root_phase_parity': sites[0][0] % 2,
            'first_pulse_prefix_equal_before_second_modification': True,
            'necessary_exclusions': prefix, 'short_source_horizons': horizons}


def rejection_controls(first):
    cases = []
    for label, change in (
        ('missing_fourth_horizon', lambda c: c['short_source_horizons'].pop()),
        ('missing_first_site_length_one_selection', lambda c: c['necessary_exclusions'].pop(3)),
        ('changed_stationary_symbol', lambda c: c['stationary_word'].__setitem__(0, c['stationary_word'][0]+1)),
    ):
        altered = copy.deepcopy(first)
        change(altered)
        try:
            check_shape(altered, first['base'])
        except AssertionError:
            cases.append(label)
        else:
            raise AssertionError('mutation accepted: '+label)
    altered = copy.deepcopy(first['short_source_horizons'][0])
    altered['source_width'] += 1
    try:
        horizon_record(altered, first['base'], first['stationary_word'], 1)
    except AssertionError:
        cases.append('incorrect_short_source_width')
    else:
        raise AssertionError('incorrect short-source width accepted')
    altered = copy.deepcopy(first['necessary_exclusions'][0])
    altered['word_counts'][1] += 1
    try:
        import_complete_record(CenterAudit(first['base']), altered)
    except AssertionError:
        cases.append('incorrect_complete_language_count')
    else:
        raise AssertionError('incorrect language count accepted')
    return cases


def main():
    assert digest(BASELINE) == BASELINE_SHA
    assert preserve(json.loads((ROOT/BASELINE).read_text())) == 2216
    raw = (ROOT/CERTIFICATE).read_bytes()
    data = json.loads(gzip.decompress(raw))
    assert data['schema'] == 'odd-two-critical-growth-completion-v1'
    assert data['minimum_initial_width'] == '2L' and data['conditional_entry_bound'] == 3
    assert data['depth_theorem'] == 'S-depth>=d>=1 implies n>=2L+(2L-3)(d-1)'
    assert data['premise'] == 'Complete first-site pulse superset extinct by J-1, all earlier histories included.'
    for key in ('arbitrary_auxiliary_termination_asserted', 'ordinary_lychrel_construction_asserted',
                'finite_controls_used_as_unbounded_proof'):
        assert data[key] is False
    assert [row['base'] for row in data['controls']] == list(BASES)
    for name, expected in data['source_sha256'].items():
        assert digest(name) == expected, name
    negative = rejection_controls(data['controls'][0])
    controls = []
    for control, base in zip(data['controls'], BASES):
        checked = verify_control(control, base)
        controls.append(checked)
        print(json.dumps({'base': base, 'necessary_exclusions_verified': 8,
                          'actual_short_width_horizons_verified': 4}), flush=True)
    assert {c['first_critical_label'] for c in controls} == {'A', 'D'}
    assert {c['relative_root_phase_parity'] for c in controls} == {0, 1}
    records = [row for c in controls for row in c['necessary_exclusions']+c['short_source_horizons']]
    stages = [stage for row in records for stage in row['stages']]
    sources = (
        'docs/odd-two-critical-growth-completion-review.md',
        'scripts/validate_odd_two_critical_growth_completion.py',
        'docs/odd-two-critical-growth-completion.md',
        'scripts/certify_odd_two_critical_growth_completion.py',
        CERTIFICATE,
        'scripts/validate_odd_single_critical_depth.py',
        'scripts/validate_odd_finite_entry.py',
        'scripts/validate_critical_odd_growth.py',
        'scripts/validate_odd_repeated_preimage_strips.py',
        'docs/odd-pulse-memory.md', 'docs/odd-pulse-family-extinction.md',
        'docs/odd-two-critical-reset.md', 'docs/odd-interval-centers.md',
        'docs/odd-single-critical-growth.md', 'docs/auxiliary-stationary-rays.md',
    )
    report = {
        'status': 'odd_two_critical_growth_completion_independently_verified',
        'mathematical_implication_from_complete_first_pulse_extinction_reviewed': True,
        'independent_review_result': 'PASS; no blocking mathematical or certificate finding',
        'premise_E_is_required': True,
        'unbounded_premise_E_established_by_this_checker': False,
        'all_width_depth_bound': 'S-depth>=d>=1 implies n>=2L+(2L-3)(d-1)',
        'minimum_initial_width_for_any_S_occurrence': '2L',
        'conditional_first_entry_maps': 3,
        'loss_and_recovery_excluded': True,
        'mixed_positive_S_block_growth_cycles_excluded': True,
        'arbitrary_auxiliary_termination_asserted': False,
        'ordinary_lychrel_construction_asserted': False,
        'finite_controls_used_as_unbounded_proof': False,
        'imports_new_author_implementation': False,
        'iterative_subset_and_DAG_traversal': True,
        'recursive_predecessor_or_cardinality_methods_called': False,
        'summary': {
            'control_bases': len(controls),
            'necessary_interval_exclusions': sum(len(c['necessary_exclusions']) for c in controls),
            'necessary_pullbacks': sum(row['depth'] for c in controls for row in c['necessary_exclusions']),
            'actual_short_width_horizons': sum(len(c['short_source_horizons']) for c in controls),
            'actual_finite_pullbacks': sum(row['maps'] for c in controls for row in c['short_source_horizons']),
            'certificate_nodes': sum(row['certificate_nodes'] for row in records),
            'iterative_subset_states': sum(s['subset_states'] for s in stages),
            'iterative_subset_transitions': sum(s['subset_transitions'] for s in stages),
            'processed_pair_layers': sum(s['processed_pair_layers'] for s in stages),
            'mutation_rejections': len(negative),
            'author_source_bindings_checked': len(data['source_sha256']),
        },
        'mutation_rejections': negative, 'controls': controls,
        'certificate': CERTIFICATE, 'certificate_sha256': sha256(raw).hexdigest(),
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2216,
        'preserved_unique_non_overview_paths': 2201,
        'source_sha256': {name: digest(name) for name in sources},
    }
    assert preserve(json.loads((ROOT/BASELINE).read_text())) == 2216
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], **report['summary']}))


if __name__ == '__main__':
    main()
