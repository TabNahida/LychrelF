"""Audit exact premises of the exceptional-base minimum and growth proof.

This binds saved evidence; the unbounded argument is in the companion note.
It does not replace that argument with finite trajectory or depth sampling.
"""
from hashlib import sha256
from pathlib import Path
import copy
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/valuation_three_five_row_checkpoint_verification.json'
BASELINE_SHA = 'cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439'
NOTE = 'docs/odd-valuation-three-exceptional-growth-completion.md'
SCRIPT = 'scripts/verify_odd_valuation_three_exceptional_growth_completion.py'
REPORT = 'results/odd_valuation_three_exceptional_growth_completion.json'
H4 = 'results/odd_valuation_three_exceptional_fourth_entry_validation.json'
H4_REVIEW = 'results/odd_valuation_three_exceptional_fourth_entry_review.json'
H5 = 'results/odd_valuation_three_exceptional_horizon_five_centers_review.json'
ACTUAL = 'results/odd_valuation_three_actual_fifth_entry_review.json'


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def read(name):
    return json.loads((ROOT/name).read_text())


def conclusion(premises):
    assert premises['six_edge_necessary_chain_penultimate_S'] is True
    assert premises['loss_then_recovery_excluded'] is True
    assert premises['source_width_for_short_horizon_exclusions'] == 148307
    assert premises['short_boundary_possible_horizons'] == [4,5]
    assert premises['short_boundary_excluded_horizons'] == [4,5]
    assert premises['D'] == premises['actual_first_entry'] == 5
    assert premises['actual_initial_width'] == 2*premises['L'] == 148308
    assert premises['new_ordinary_lychrel_construction'] is False
    assert premises['growth_inequality_attained_at_every_depth'] is False
    width, decrement = 2*premises['L'], 2*premises['L']-premises['D']
    assert decrement > 0
    return dict(base=224691,L=premises['L'],short_width=width-1,
        short_boundary_ever_entry_language_empty=True,
        exact_minimum_initial_entry_width=width,
        minimum_attained_at_time_zero=True,
        minimum_also_attained_with_first_entry_at_five=True,
        sharp_actual_conditional_entry_bound=premises['D'],
        all_width_depth_constant=decrement,
        all_width_depth_bound='depth>=d>=1 => n>=148308+148303*(d-1)',
        loss_then_recovery_excluded=True,
        compatible_positive_stationary_block_cycles_excluded=True,
        base224691_mixed_center_graph_edges_empty_without_enumeration=True,
        growth_inequality_attained_at_every_depth=False,
        arbitrary_Q_termination_proved=False,
        new_ordinary_lychrel_construction=False)


def main():
    baseline = read(BASELINE)
    assert digest(BASELINE) == BASELINE_SHA and preserve(baseline) == 2346
    frozen = baseline['scope']
    records = {name:read(name) for name in (H4,H4_REVIEW,H5,ACTUAL)}
    binding_count = 0
    for record in records.values():
        assert record['baseline'] == BASELINE and record['baseline_sha256'] == BASELINE_SHA
        assert record['blocking_findings'] == []
        for source, checksum in record['source_sha256'].items():
            assert digest(source) == checksum, source
            binding_count += 1
    h4,h4review,h5,actual = (records[name] for name in (H4,H4_REVIEW,H5,ACTUAL))
    assert h4['status'] == 'exceptional_horizon_four_center_obstruction_independently_reconstructed'
    assert h4review['status'] == 'exceptional_fourth_entry_separate_researcher_review_passed'
    assert (h4review['complete_layers_compared'],h4review['complete_stack_records_compared'],
            h4review['complete_final_edges_compared']) == (25,2688,928)
    assert h4review['strict_digit_excess'] == h4['strict_digit_excess'] == 112323
    assert h5['status'] == 'exceptional_horizon_five_centers_independently_reviewed'
    assert h5['complete_terminal_stacks_compared'] == 448
    assert h5['complete_last_edges_reconstructed'] == 1152
    assert (h5['required_first_high_carry'],h5['actual_first_high_carry']) == (0,1)
    assert h4['base'] == h5['base'] == 224691
    assert h4['source_width'] == h5['source_width'] == 148307
    assert actual['status'] == 'actual_fifth_entry_independent_mathematical_and_full_carry_review_passed'
    assert actual['stationary_mismatch_counts'] == [25,23,23,21,2,0]
    assert actual['independent_addition_digit_columns'] == 1483100
    assert actual['all_modified_witness_raw_boundary_states_compared'] == 296620
    assert actual['actual_Q_conditional_bound_five_sharp'] is True
    assert frozen['uniform_complete_P1_fifth_predecessor_empty'] is True
    assert frozen['unique_complete_P1_fourth_predecessor_exception_base'] == 224691
    premises = dict(
        six_edge_necessary_chain_penultimate_S=frozen['six_edge_necessary_chain_penultimate_S'],
        loss_then_recovery_excluded=frozen['loss_then_recovery_excluded'],
        short_boundary_possible_horizons=frozen['exceptional_short_boundary_possible_entry_horizons'],
        short_boundary_excluded_horizons=[h4['first_entry_horizon_excluded'],h5['first_entry_horizon_excluded']],
        source_width_for_short_horizon_exclusions=h4['source_width'],
        D=frozen['conditional_first_entry_from_width_at_least_2L'],
        L=actual['independently_reconstructed_reference_pairs'],
        actual_first_entry=actual['actual_first_entry_time'],
        actual_initial_width=actual['initial_retained_and_canonical_width'],
        new_ordinary_lychrel_construction=False,
        growth_inequality_attained_at_every_depth=False)
    result = conclusion(premises)
    rejected = []
    for label,key,value in (
        ('omitted_fourth_horizon','short_boundary_excluded_horizons',[5]),
        ('omitted_fifth_horizon','short_boundary_excluded_horizons',[4]),
        ('wrong_short_width','source_width_for_short_horizon_exclusions',148308),
        ('false_D4_assumption','D',4),
        ('necessary_prefix_substituted_for_actual_entry','actual_first_entry',None),
        ('unsupported_all_depth_attainment','growth_inequality_attained_at_every_depth',True),
        ('ordinary_construction_overclaim','new_ordinary_lychrel_construction',True)):
        altered = copy.deepcopy(premises)
        altered[key] = value
        try:
            conclusion(altered)
        except AssertionError:
            rejected.append(label)
        else:
            raise AssertionError('accepted '+label)
    sources = (BASELINE,NOTE,SCRIPT,H4,H4_REVIEW,H5,ACTUAL,
        'docs/odd-valuation-three-five-row-research-continuation.md',
        'docs/odd-higher-valuation-short-entry-review.md',
        'docs/auxiliary-stationary-rays.md',
        'docs/odd-valuation-three-exceptional-fourth-entry.md',
        'docs/odd-valuation-three-exceptional-fourth-entry-review.md',
        'docs/odd-valuation-three-exceptional-horizon-five-centers.md',
        'docs/odd-valuation-three-exceptional-horizon-five-centers-review.md',
        'docs/odd-valuation-three-actual-fifth-entry.md',
        'docs/odd-valuation-three-actual-fifth-entry-review.md',
        'scripts/validate_binary_guarded_returns.py')
    report = dict(status='exceptional_growth_composition_premises_and_arithmetic_verified',
        baseline=BASELINE,baseline_sha256=BASELINE_SHA,
        preserved_direct_bindings=2346,preserved_unique_paths=2331,
        premises=premises,conclusion=result,
        source_bindings_checked=binding_count,
        mathematical_proof_location=NOTE,
        proof_obligations=[
            'Unrestricted six-edge theorem gives D5 and no recovery.',
            'Reflected short source and parity leave exactly horizons four and five.',
            'Both complete center exclusions use the same short source width.',
            'Crossing the empty short language excludes all smaller initial widths.',
            'Time-zero S gives minimum attainment; the literal example gives sharp D5.',
            'Exact padding and no recovery justify stripping through the selected later event.',
            'Positive residual width decrease supports strong induction, including time zero.',
            'A positive-block cycle would violate the fixed-initial-width depth bound.'],
        finite_depth_sampling_used_as_unbounded_proof=False,
        symbolic_products_or_literal_trajectories_replayed=False,
        separate_component_reviews_bound=True,
        same_author_composition_audit=True,
        separate_paper_composition_review_claimed_by_this_script=False,
        mutation_controls_rejected=rejected,
        blocking_findings=[],
        source_sha256={name:digest(name) for name in sources})
    assert preserve(baseline) == 2346
    (ROOT/REPORT).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(status=report['status'],conclusion=result,mutation_controls=len(rejected))))


if __name__ == '__main__':
    main()
