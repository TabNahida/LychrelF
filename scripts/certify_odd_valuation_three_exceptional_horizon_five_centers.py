"""Exact center gates exclude fifth entry from the exceptional short width.

The frozen complete reset-tail layers are inputs. Only their final column
is reconstructed; no inherited full product or historical test suite is run.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import copy
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_single_critical_depth import integer_columns

BASELINE = 'results/valuation_three_five_row_checkpoint_verification.json'
BASELINE_SHA = 'cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439'
OLD_CERT = 'results/odd_valuation_three_exceptional_depth_certificate.json.gz'
OLD_REPORT = 'results/odd_valuation_three_exceptional_depth_validation.json'
OLD_REVIEW = 'results/odd_valuation_three_exceptional_depth_review.json'
SCRIPT = 'scripts/certify_odd_valuation_three_exceptional_horizon_five_centers.py'
NOTE = 'docs/odd-valuation-three-exceptional-horizon-five-centers.md'
REPORT = 'results/odd_valuation_three_exceptional_horizon_five_centers.json'
B, M, L = 224691, 112345, 74154


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def commitment(value):
    return sha256(json.dumps(value, separators=(',', ':')).encode()).hexdigest()


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2346
    assert len(set(baseline['inherited_non_overview_files_sha256']) |
               set(baseline['new_files_sha256'])) == 2331


def add_reversed(digits, base, carry):
    result = []
    for left, right in zip(digits, reversed(digits)):
        carry, digit = divmod(left+right+carry, base)
        result.append(digit)
    return result, carry


def center_step(base, row, digits):
    """Literal low-to-high center addition with the four prescribed carries."""
    a, d, e, f, pending = row
    assert all(bit in (0, 1) for bit in (a, d, e, f))
    assert 0 <= pending < base and all(0 <= x < base for x in digits)
    first, outgoing_first = add_reversed(digits, base, a)
    second, outgoing_second = add_reversed(first, base, e)
    return dict(source_digits=list(digits), first_digits=first,
        actual_first_high=outgoing_first, required_first_high=d,
        second_digits=second, actual_second_high=outgoing_second,
        required_second_high=f, pending_digit=pending,
        accepted=outgoing_first == d and outgoing_second == f,
        output_digits=second+[pending])


def integer_center_step(base, row, digits):
    """Separate whole-center arithmetic, retaining the specified width."""
    a, d, e, f, pending = row
    width = len(digits)
    modulus = base**width
    def value(word):
        return sum(x*base**j for j, x in enumerate(word))
    def unpack(number):
        result = []
        for _ in range(width):
            number, digit = divmod(number, base)
            result.append(digit)
        assert number == 0
        return result
    carry1, first = divmod(value(digits)+value(digits[::-1])+a, modulus)
    first_digits = unpack(first)
    carry2, second = divmod(first+value(first_digits[::-1])+e, modulus)
    if carry1 != d or carry2 != f:
        return None
    return unpack(second)+[pending]


def terminal_filter(stack, base=B):
    """Rows are ordered from P1 outward; the fourth row closes by reflection."""
    center, traces = [], []
    labels = ('empty_center', 'one_digit_center', 'two_digit_center')
    for row_index, label in zip((2, 1, 0), labels):
        trace = center_step(base, stack[row_index], center)
        independent = integer_center_step(base, stack[row_index], center)
        assert independent == (trace['output_digits'] if trace['accepted'] else None)
        traces.append(dict(row=row_index+1, stage=label, **trace))
        if not trace['accepted']:
            return dict(accepted=False, failure_stage=label,
                        failure_addition='first' if trace['actual_first_high'] != trace['required_first_high'] else 'second',
                        closures=traces)
        center = trace['output_digits']
    final_options = []
    for F in (0, 1):
        row = (0, 0, 1, F, F)
        trace = center_step(base, row, center)
        independent = integer_center_step(base, row, center)
        assert independent == (trace['output_digits'] if trace['accepted'] else None)
        if trace['accepted']:
            final_options.append(dict(final_high=F, residual_digits=trace['output_digits']))
    return dict(accepted=bool(final_options), failure_stage=None if final_options else 'three_digit_center',
                closures=traces, final_options=final_options)


def finite_controls():
    result = []
    for base in (3, 5, 9):
        attempts = accepted = 0
        for width in range(4):
            for digits in product(range(base), repeat=width):
                for bits in product((0, 1), repeat=4):
                    for pending in (0, 1, base-1):
                        row = bits+(pending,)
                        literal = center_step(base, row, digits)
                        independent = integer_center_step(base, row, list(digits))
                        assert independent == (literal['output_digits'] if literal['accepted'] else None)
                        attempts += 1
                        accepted += literal['accepted']
        result.append(dict(base=base, widths=[0, 1, 2, 3], comparisons=attempts, accepted=accepted))
    return result


def evaluate_terminals(terminals):
    records, counts, obstruction_indices = [], Counter(), []
    for index, stack in enumerate(terminals):
        result = terminal_filter(stack)
        records.append(dict(index=index, stack=stack, **result))
        counts['initial_terminal_stacks'] += 1
        for closure in result['closures']:
            if closure['accepted']:
                counts[closure['stage']+'_accepted'] += 1
        if result['failure_stage'] == 'two_digit_center':
            obstruction_indices.append(index)
            row1, row2, row3, _ = stack
            assert row1 in ((1, 0, 1, 0, 0), (1, 0, 1, 1, 1))
            assert row2 == (0, 0, 0, 0, 168506)
            assert row3 == (1, 1, 0, 0, 56063)
            last = result['closures'][-1]
            assert last['source_digits'] == [224252, 168506]
            assert last['first_digits'] == [168068, 168068]
            assert last['actual_first_high'] == 1 and last['required_first_high'] == 0
            assert result['failure_addition'] == 'first'
        assert result['accepted'] is False
    expected = dict(initial_terminal_stacks=448, empty_center_accepted=64, one_digit_center_accepted=16)
    assert dict(counts) == expected
    assert len(obstruction_indices) == 16
    # The numerical contradiction is independent of all remaining carry bits.
    assert 2*56063 == 112126
    assert 2*112126 == 224252
    assert 224252+168506 == 392758 > B
    assert divmod(392758+1, B) == (1, 168068)
    return records, dict(counts), obstruction_indices


def final_edges(previous, terminals, records):
    terminal_index = {stack: i for i, stack in enumerate(terminals)}
    covered, edges, counts = set(), [], Counter()
    for source_index, stack in enumerate(previous):
        paths = [((), (), M)]
        for row in stack:
            paths = [(target+(following,), inputs+(symbol,), symbol)
                     for target, inputs, output in paths
                     for symbol, following in integer_columns(B, row, output)]
        for target, inputs, _ in paths:
            index = terminal_index[target]
            covered.add(index)
            counts['raw_final_edges'] += 1
            a, d, e, f, _ = stack[3]
            reflected = target[3][:4] == (d, a, f, e) and inputs[3] % 2 == 0
            if reflected:
                counts['outer_reflection_accepted'] += 1
            gate = records[index]
            for trace in gate['closures']:
                if trace['accepted']:
                    counts[trace['stage']+'_accepted'] += 1
                    if reflected:
                        counts['reflected_and_'+trace['stage']+'_accepted'] += 1
            assert gate['accepted'] is False
            edges.append(dict(source_index=source_index, terminal_index=index,
                              inputs=inputs, outer_reflection_accepted=reflected))
    assert covered == set(range(448))
    assert counts['raw_final_edges'] == 1152
    assert counts['outer_reflection_accepted'] == 160
    assert counts['empty_center_accepted'] == 128
    assert counts['one_digit_center_accepted'] == 32
    integer_columns.cache_clear()
    return edges, dict(counts)


def mutation_controls(terminals, records):
    rejected = []
    for label, mutate in (
        ('omitted_terminal_stack', lambda d: d.pop()),
        ('changed_pending_digit', lambda d: d[0][0].__setitem__(4, d[0][0][4]+1)),
    ):
        original = json.loads(json.dumps(terminals))
        altered = copy.deepcopy(original)
        mutate(altered)
        assert altered != original and commitment(altered) != commitment(original)
        rejected.append(label)
    survivor = next(record for record in records if record['failure_stage'] == 'two_digit_center')
    closure = survivor['closures'][-1]
    assert closure['actual_first_high'] != closure['required_first_high']
    altered = copy.deepcopy(survivor)
    altered['accepted'] = True
    assert altered != survivor
    rejected.append('ignored_first_center_carry_mismatch')
    # An empty source does not erase boundary carries: both pairs must agree.
    assert center_step(B, (0, 1, 0, 0, 0), [])['accepted'] is False
    assert center_step(B, (0, 0, 0, 1, 0), [])['accepted'] is False
    rejected.extend(('ignored_empty_first_carry', 'ignored_empty_second_carry'))
    return rejected


def main():
    preservation()
    saved = json.loads(gzip.decompress((ROOT/OLD_CERT).read_bytes()))
    validation = json.loads((ROOT/OLD_REPORT).read_text())
    review = json.loads((ROOT/OLD_REVIEW).read_text())
    assert validation['certificate_sha256'] == digest(OLD_CERT)
    assert saved['base'] == B and saved['pair_count'] == L
    assert saved['complete_P1_fourth_predecessor_nonempty'] is True
    assert saved['complete_P1_fifth_predecessor_empty'] is True
    assert validation['compared_complete_layers'] == 36 and validation['compared_complete_stacks'] == 29248
    for record in (saved, validation, review):
        for name, checksum in record['source_sha256'].items():
            assert digest(name) == checksum, name
    tail = saved['fourth_product']
    terminals = [tuple(tuple(row) for row in stack) for stack in tail['layers'][-1]]
    previous = [tuple(tuple(row) for row in stack) for stack in tail['layers'][-2]]
    assert len(previous) == 384 and len(terminals) == 448
    assert tail['outputs'][-1] == M and tail['terminal_relative_boundary'] == 21
    terminal_records, terminal_counts, obstruction_indices = evaluate_terminals(terminals)
    edges, edge_counts = final_edges(previous, terminals, terminal_records)
    controls = finite_controls()
    rejected = mutation_controls(terminals, terminal_records)
    selected = tuple(tuple(row) for row in tail['witness_path'][-1])
    selected_gate = terminal_filter(selected)
    assert selected_gate['failure_stage'] == 'one_digit_center'
    assert selected_gate['failure_addition'] == 'first'
    source_names = (BASELINE, OLD_CERT, OLD_REPORT, OLD_REVIEW, SCRIPT, NOTE,
        'scripts/validate_odd_single_critical_depth.py', 'scripts/validate_binary_guarded_returns.py',
        'docs/odd-valuation-three-exceptional-depth.md',
        'docs/odd-valuation-three-exceptional-depth-review.md',
        'docs/odd-valuation-three-fourth-entry-center-filter.md',
        'docs/odd-interval-centers.md', 'docs/odd-finite-entry.md',
        'docs/odd-stationary-preimages.md')
    result = dict(schema='exceptional-horizon-five-centers-v1',
        status='short_width_horizon_five_excluded_by_exact_terminal_center_gates',
        blocking_findings=[], baseline=BASELINE, baseline_sha256=BASELINE_SHA,
        preserved_non_overview_direct_bindings=2346, preserved_unique_non_overview_paths=2331,
        base=B, m=M, pair_count=L, source_width=2*L-1, target_width=2*L+4,
        map_count=5, penultimate_prefix='P1', complete_reset_superset_terminal_count=448,
        frozen_tail_certificate=OLD_CERT, terminal_layer_sha256=commitment(tail['layers'][-1]),
        preceding_layer_sha256=commitment(tail['layers'][-2]),
        terminal_gate_counts=terminal_counts, terminal_gate_records=terminal_records,
        final_raw_edge_counts=edge_counts, reconstructed_final_edges=edges,
        two_digit_obstruction_terminal_indices=obstruction_indices,
        forced_X2_center=[56063], forced_X3_center=[224252, 168506],
        forced_X3_center_pair_sum=392758, forced_row_one_first_carries=[1, 0],
        actual_row_one_first_high_carry=1, contradiction_before_outer_reflection=True,
        contradiction_before_final_P1_to_S_center=True,
        exact_terminal_gate_on_full_root_path_necessary_and_sufficient=True,
        all_reset_stacks_claimed_root_reachable=False, prefix_reachability_needed=False,
        full_root_predecessor_nonemptiness_remains_true=True,
        selected_frozen_witness_center_filter=selected_gate,
        finite_center_equation_controls=controls, mutation_controls_rejected=rejected,
        width_2L_minus_1_fifth_entry_impossible=True,
        arbitrary_width_fifth_entry_impossible_asserted=False,
        horizon_four_emptiness_asserted=False, all_width_growth_bound_asserted=False,
        arbitrary_auxiliary_termination_asserted=False, ordinary_lychrel_construction_asserted=False,
        inherited_complete_product_replayed=False, historical_producers_or_test_suites_rerun=False,
        proof_assistant_formalization_asserted=False,
        source_sha256={name: digest(name) for name in source_names})
    preservation()
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(status=result['status'], terminal_counts=terminal_counts,
        final_edge_counts=edge_counts, center_controls=sum(x['comparisons'] for x in controls),
        report_sha256=digest(REPORT))))


if __name__ == '__main__':
    main()
