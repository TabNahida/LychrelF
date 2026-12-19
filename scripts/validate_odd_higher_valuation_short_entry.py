"""Independently reconstruct complete base-3507 finite languages and literal maps."""
from hashlib import sha256
from pathlib import Path
import copy
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_odd_single_critical_depth import independent_root
from scripts.validate_odd_finite_entry import CenterAudit, clear_audit_caches
from scripts.validate_odd_two_critical_growth_completion import (
    import_complete_record, iterative_cardinalities, iterative_predecessor, interval_word)
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/complete_pulse_checkpoint_verification.json'
BASELINE_SHA = '25aca0abeb31ec09960bd6fbce0030bcc8f7b2dc361d99b606bebe0c3c4adba5'
CERTIFICATE = 'results/odd_higher_valuation_short_entry_certificate.json.gz'
CERTIFICATE_SHA = '62c83d110e22bfae01d935c0ede01cbe7cb6eeecceead1e61d2b5c237bcbf3a8'
REPORT = 'results/odd_higher_valuation_short_entry_validation.json'
NOTE = 'docs/odd-higher-valuation-short-entry-review.md'
SCRIPT = 'scripts/validate_odd_higher_valuation_short_entry.py'
BASE, LENGTH = 3507, 696


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def preserve_baseline():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2242
    paths = set(baseline['inherited_non_overview_files_sha256']) | set(baseline['new_files_sha256'])
    assert len(paths) == 2229


def shape(data):
    assert data['schema'] == 'odd-higher-valuation-short-entry-v1'
    assert (data['base'], data['L'], data['valuation_b_plus_5']) == (BASE, LENGTH, 3)
    assert data['critical_sites'] == [681]
    assert data['minimum_initial_retained_width'] == 1391
    assert data['conditional_entry_bound_all_widths'] == 4
    assert data['depth_bound'] == 'S-depth>=d>=1 implies n>=1391+1388(d-1)'
    for key in ('all_defined_times_including_zero', 'loss_and_recovery_excluded',
                'mixed_positive_S_growth_cycles_excluded'):
        assert data[key] is True
    for key in ('uniform_valuation_three_theorem_asserted', 'arbitrary_auxiliary_termination_asserted',
                'ordinary_lychrel_construction_asserted'):
        assert data[key] is False
    minimum = data['minimum_width_languages']
    assert minimum['widths'] == list(range(1395, 1389, -1))
    assert len(minimum['roots']) == len(minimum['word_counts']) == 6
    assert minimum['roots'][-2] != 0 and minimum['roots'][-1] == 0
    assert [r['horizon'] for r in data['short_horizon_controls']] == [1, 2, 3]
    for h, row in zip((1, 2, 3), data['short_horizon_controls']):
        assert row['widths'] == list(range(1391+h, 1390, -1))
        assert len(row['roots']) == len(row['word_counts']) == h+1
    states, pattern = independent_root(BASE)
    sites = [(i, 2*a-1) for i, (a, d, k) in enumerate(states) if a == d and k == BASE//2]
    assert sites == [(681, -1)] and len(pattern) == LENGTH
    assert pattern == data['stationary_word']
    assert (BASE+5) % 16 == 8
    return pattern, sites


def complete_target(audit, pattern, width):
    assert width >= 2*len(pattern)
    node = 1
    if width % 2:
        node = audit.intern((z, node) for z in range(audit.base))
    for _ in range(width//2-len(pattern)):
        node = audit.intern((x, node) for x in range(2*audit.base-1))
    for symbol in reversed(pattern):
        node = audit.intern(((symbol, node),))
    return node


def verify_language(row, pattern, witness=None):
    audit = CenterAudit(BASE)
    ids, lengths = import_complete_record(audit, row)
    widths, roots = row['widths'], row['roots']
    for width, root in zip(widths, roots):
        assert root == 0 or lengths[root] == (width+1)//2
    target = complete_target(audit, pattern, widths[0])
    assert target == ids[roots[0]]
    expected_count = BASE**(widths[0] % 2)*(2*BASE-1)**(widths[0]//2-LENGTH)
    assert row['word_counts'][0] == expected_count
    stages = []
    for width, root in zip(widths[1:], roots[1:]):
        target, metrics = iterative_predecessor(audit, target, width//2, width)
        assert target == ids[root], width
        stages.append(dict(source_width=width, **metrics))
    counts = iterative_cardinalities(audit)
    assert [counts[ids[root]] for root in roots] == row['word_counts']
    assert target == 0
    if witness is not None:
        accepted = ids[roots[-2]]
        assert audit.accepts(accepted, tuple(witness))
        first, node = [], accepted
        while node > 1:
            symbol, node = audit.table[node][0]
            first.append(symbol)
        assert node == 1 and first == witness
    result = dict(widths=widths, certificate_nodes=len(row['nodes']),
                  exact_word_counts=row['word_counts'], target_radial_word_count=expected_count,
                  all_saved_roots_independently_equal=True, final_source_language_empty=True,
                  penultimate_source_language_nonempty=bool(roots[-2]), stages=stages)
    clear_audit_caches()
    return result


def reverse_add_digits(digits, initial_carry):
    carry, result, carries = initial_carry, [], [initial_carry]
    for low, high in zip(digits, reversed(digits)):
        carry, digit = divmod(low+high+carry, BASE)
        assert carry in (0, 1)
        result.append(digit)
        carries.append(carry)
    return result, carries


def literal(witness, pattern, sites):
    assert witness['initial_width'] == 1391 and witness['first_entry_time'] == 4
    radial = witness['source_radial_word']
    assert len(radial) == 696 and radial[-1] == 206 and radial[0] == 1751
    assert all(0 <= x <= 2*BASE-2 for x in radial[:-1])
    low = [max(0, x-BASE+1) for x in radial[:-1]]
    high = [x-y for x, y in zip(radial[:-1], low)]
    reconstructed = low+[radial[-1]]+list(reversed(high))
    saved = witness['literal_digits']
    assert len(saved) == 5 and saved[0] == reconstructed
    assert reconstructed[-1] == witness['initial_leading_digit'] == 1751
    flags, center_rows, columns = [], [], 0
    for time, digits in enumerate(saved):
        width = 1391+time
        assert len(digits) == width and all(type(z) is int and 0 <= z < BASE for z in digits)
        has_prefix = width >= 2*LENGTH and [digits[j]+digits[-j-1] for j in range(LENGTH)] == pattern
        flags.append(has_prefix)
        if time == 4:
            continue
        first, first_carries = reverse_add_digits(digits, 0)
        assert first_carries[-1] == 0, 'undefined first addition'
        second, second_carries = reverse_add_digits(first, 1)
        assert second+[second_carries[-1]] == saved[time+1]
        columns += 2*width
        if width >= 2*LENGTH:
            center_rows.append(dict(time=time, source_width=width, center=digits[LENGTH:width-LENGTH],
                first_carries=[first_carries[LENGTH], first_carries[width-LENGTH]],
                second_carries=[second_carries[LENGTH], second_carries[width-LENGTH]],
                first_center=first[LENGTH:width-LENGTH], second_center=second[LENGTH:width-LENGTH],
                appended_pending_digit=second[width-LENGTH]))
    assert flags == witness['stationary_prefix_flags'] == [False]*4+[True]
    penultimate = [saved[3][j]+saved[3][-j-1] for j in range(LENGTH)]
    assert penultimate == interval_word(BASE, pattern, sites, (1,))
    assert center_rows[1] == dict(time=2, source_width=1393, center=[871],
        first_carries=[1, 0], second_carries=[0, 0], first_center=[1743], second_center=[3486],
        appended_pending_digit=1)
    assert [word[LENGTH:len(word)-LENGTH] for word in saved[1:]] == [[], [871], [3486, 1], [3468, 3468, 1]]
    assert columns == 11140
    return dict(literal_maps=4, literal_digit_stages=5, digit_addition_columns=columns,
                source_radial_symbols=len(radial), initial_width=1391, initial_leading_digit=1751,
                first_entry_time=4, stationary_prefix_flags=flags,
                penultimate_interval_length=1, center_rows=center_rows,
                empty_center_parity_argument_fails_at_one_digit_center=True)


def frozen_prefix_premise():
    name = 'results/odd_higher_valuation_entries_validation.json'
    saved = json.loads((ROOT/name).read_text())
    assert saved['status'] == 'odd_higher_valuation_entries_independently_verified'
    assert digest(saved['certificate']) == saved['certificate_sha256']
    rows = saved['product_summaries']
    assert [(r['interval_length'], r['inverse_depth'], r['first_empty_phase']) for r in rows] == [
        (2, 2, 686), (3, 3, 684), (1, 4, 692)]
    assert all(r['first_empty_phase'] < LENGTH for r in rows)
    assert saved['all_saved_reachable_layers_compared'] is True
    return dict(frozen_independent_report=name, inverse_empty_depths={'P1': 4, 'P2': 2, 'P3': 3},
                unrestricted_penultimate_stationary_edge_count=5,
                historical_prefix_products_rerun=False)


def mutations(data, pattern, sites):
    cases = []
    for label, alter in (
        ('missing_fifth_pullback', lambda d: d['minimum_width_languages']['widths'].pop()),
        ('missing_third_short_horizon', lambda d: d['short_horizon_controls'].pop()),
        ('incorrect_short_source_width', lambda d: d['short_horizon_controls'][0]['widths'].__setitem__(-1, 1390)),
    ):
        changed = copy.deepcopy(data)
        alter(changed)
        try:
            shape(changed)
        except AssertionError:
            cases.append(label)
        else:
            raise AssertionError('mutation accepted: '+label)
    changed = copy.deepcopy(data['minimum_width_languages'])
    changed['word_counts'][-2] += 1
    try:
        import_complete_record(CenterAudit(BASE), changed)
    except AssertionError:
        cases.append('incorrect_nonempty_complete_language_count')
    else:
        raise AssertionError('changed count accepted')
    changed = copy.deepcopy(data['literal_witness'])
    changed['literal_digits'][3][696] += 1
    try:
        literal(changed, pattern, sites)
    except AssertionError:
        cases.append('changed_literal_center_digit')
    else:
        raise AssertionError('changed literal digit accepted')
    clear_audit_caches()
    return cases


def main():
    preserve_baseline()
    assert digest(CERTIFICATE) == CERTIFICATE_SHA
    data = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    for name, expected in data['source_sha256'].items():
        assert digest(name) == expected, name
    assert len(data['source_sha256']) == 13
    pattern, sites = shape(data)
    premise = frozen_prefix_premise()
    digit_check = literal(data['literal_witness'], pattern, sites)
    negative = mutations(data, pattern, sites)
    minimum = verify_language(data['minimum_width_languages'], pattern, data['literal_witness']['source_radial_word'])
    print(json.dumps({'minimum_width_language_reconstructed': True, 'width_1391_nonempty': True,
                      'width_1390_empty': True}), flush=True)
    short = []
    for row in data['short_horizon_controls']:
        short.append(dict(horizon=row['horizon'], **verify_language(row, pattern)))
        print(json.dumps({'empty_short_horizon': row['horizon']}), flush=True)
    records, stages = [minimum]+short, minimum['stages']+[s for r in short for s in r['stages']]
    sources = (NOTE, SCRIPT, CERTIFICATE, 'docs/odd-higher-valuation-short-entry.md',
        'scripts/certify_odd_higher_valuation_short_entry.py', BASELINE,
        'docs/odd-higher-valuation-entries.md', 'results/odd_higher_valuation_entries_validation.json',
        'results/odd_higher_valuation_entries_certificate.json.gz',
        'docs/odd-interval-pulses.md', 'docs/odd-interval-centers.md', 'docs/auxiliary-stationary-rays.md',
        'scripts/validate_odd_single_critical_depth.py', 'scripts/validate_odd_finite_entry.py',
        'scripts/validate_odd_two_critical_growth_completion.py', 'scripts/validate_critical_odd_growth.py',
        'scripts/validate_odd_repeated_preimage_strips.py')
    report = dict(status='odd_higher_valuation_short_entry_independently_verified', blocking_findings=[],
        base=BASE, L=LENGTH, valuation_b_plus_5=3, minimum_initial_retained_width=1391,
        conditional_entry_bound_all_widths=4, all_width_depth_bound='S-depth>=d>=1 implies n>=1391+1388(d-1)',
        exact_minimum_width_and_all_time_reduction_reviewed=True,
        unrestricted_five_edge_and_no_recovery_deduction_reviewed=True,
        strong_width_induction_and_padding_reviewed=True,
        reusable_boundary_language_criterion_proved_in_review=True,
        finite_time_checks_alone_used_to_exclude_all_future_entries=False,
        uniform_higher_valuation_theorem_asserted=False, arbitrary_auxiliary_termination_asserted=False,
        ordinary_lychrel_construction_asserted=False, proof_assistant_formalization_asserted=False,
        imports_new_producer_implementation=False, recursive_predecessor_or_cardinality_methods_called=False,
        frozen_prefix_premise=premise, minimum_width_languages=minimum, short_horizon_controls=short,
        literal_witness=digit_check, mutation_rejections=negative,
        summary=dict(complete_language_records=len(records), complete_saved_language_roots=sum(len(r['widths']) for r in records),
            actual_finite_pullbacks=len(stages), certificate_nodes=sum(r['certificate_nodes'] for r in records),
            iterative_subset_states=sum(s['subset_states'] for s in stages),
            iterative_subset_transitions=sum(s['subset_transitions'] for s in stages),
            processed_pair_layers=sum(s['processed_pair_layers'] for s in stages),
            literal_maps=4, literal_digit_addition_columns=digit_check['digit_addition_columns'],
            mutation_rejections=len(negative), author_source_bindings_checked=13),
        certificate=CERTIFICATE, certificate_sha256=CERTIFICATE_SHA,
        baseline=BASELINE, baseline_sha256=BASELINE_SHA,
        preserved_non_overview_direct_bindings=2242, preserved_unique_non_overview_paths=2229,
        source_sha256={p: digest(p) for p in sources})
    preserve_baseline()
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({'status': report['status'], **report['summary']}))


if __name__ == '__main__':
    main()
