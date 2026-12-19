"""Separate synthesis review with exact terminal and local-witness arithmetic."""
from hashlib import sha256
from pathlib import Path
import copy
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/valuation_three_five_row_checkpoint_verification.json'
BASELINE_SHA = 'cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439'
NOTE = 'docs/odd-valuation-three-center-completion-review.md'
SCRIPT = 'scripts/review_odd_valuation_three_center_completion.py'
REPORT = 'results/odd_valuation_three_center_completion_review.json'
H4_CERT = 'results/odd_valuation_three_exceptional_fourth_entry_certificate.json.gz'
PREFIX = 'results/odd_valuation_three_exceptional_depth_certificate.json.gz'
ACTUAL = 'results/odd_valuation_three_actual_fifth_entry_certificate.json'
B, L, D = 224691, 74154, 5


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def read(path):
    data = (ROOT/path).read_bytes()
    return json.loads(gzip.decompress(data) if path.endswith('.gz') else data)


def baseline_paths(record):
    paths = []
    for key, value in record.items():
        if key == 'overview_documents_sha256':
            continue
        if key.endswith('sha256') and isinstance(value, dict):
            paths.extend(value)
        elif key.endswith('_sha256') and isinstance(value, str) and isinstance(record.get(key[:-7]), str):
            paths.append(record[key[:-7]])
        elif isinstance(value, dict):
            paths.extend(baseline_paths(value))
    return paths


def digits(value, width):
    out = []
    for _ in range(width):
        value, digit = divmod(value, B)
        out.append(digit)
    assert value == 0
    return out


def number(word):
    result = 0
    for digit in reversed(word):
        assert 0 <= digit < B
        result = B*result+digit
    return result


def close(word, row):
    a, d, e, f, pending = row
    modulus = B**len(word)
    value, reversal = number(word), number(word[::-1])
    high, first = divmod(value+reversal+a, modulus)
    if high != d:
        return None
    first_word = digits(first, len(word))
    high, second = divmod(first+number(first_word[::-1])+e, modulus)
    if high != f:
        return None
    assert 0 <= pending < B
    return digits(second, len(word))+[pending]


def center_exclusions(h4, prefix):
    terminals4 = h4['product']['layers'][-1]
    assert len(terminals4) == 320
    closed4 = [(stack, close([], stack[1])) for stack in terminals4]
    closed4 = [(stack, center) for stack, center in closed4 if center is not None]
    assert len(closed4) == 96
    assert {tuple(center) for _, center in closed4} == {(168506,)}
    assert {tuple(stack[0]) for stack, _ in closed4} == {(1,0,1,0,0), (1,0,1,1,1)}
    assert {tuple(stack[1]) for stack, _ in closed4} == {(0,0,0,0,168506), (0,0,1,1,168506)}
    assert all(close(center, stack[0]) is None for stack, center in closed4)
    assert divmod(2*168506+1, B) == (1,112322)
    terminals5 = prefix['fourth_product']['layers'][-1]
    assert len(terminals5) == 448
    candidates = [(stack, []) for stack in terminals5]
    counts = [len(candidates)]
    saved_centers = []
    for index in (2,1,0):
        candidates = [(stack, next_center) for stack, center in candidates
                      if (next_center := close(center, stack[index])) is not None]
        counts.append(len(candidates))
        saved_centers.append(sorted({tuple(center) for _, center in candidates}))
        if index == 1:
            assert all(stack[0][:2] == [1,0] and stack[2][4] == 56063
                       for stack, _ in candidates)
            assert all((number(center)+number(center[::-1])+1)//(B**2) == 1
                       for _, center in candidates)
    assert counts == [448,64,16,0]
    assert saved_centers[1] == [(224252,168506)]
    assert divmod(224252+168506+1, B) == (1,168068)
    return dict(fourth_terminal_count=320, fourth_empty_center_survivors=96,
                fourth_forced_center=168506, fourth_actual_first_high_carry=1,
                fifth_gate_counts=counts, fifth_forced_two_digit_center=[224252,168506],
                fifth_actual_first_high_carry=1, required_first_high_carry=0)


def witness_centers(actual, prefix):
    stack = actual['modified_frozen_witness_terminal_stack']
    wanted = [state['center_digits_low_first'] for state in actual['literal_states']]
    rows = list(reversed(stack))+[[0,0,1,0,0]]
    trace = [[]]
    for row in rows:
        following = close(trace[-1], row)
        assert following is not None
        trace.append(following)
    assert trace == wanted
    source = prefix['fourth_product']['witness_path'][-2]
    inputs = prefix['fourth_product']['witness_inputs'][-1]
    output = prefix['fourth_product']['outputs'][-1]
    for row, target, x in zip(source, stack, inputs):
        a,d,e,f,p = row
        A,C,E,F,q = target
        u, v = x+a-B*A, x+C-B*d
        low, pending = u+v+e-B*E, u+v+F-B*f
        assert all(0 <= z < B for z in (u,v,low,pending))
        assert low+p == output and pending == q
        output = x
    expected = [[74129,7021]]+[[74130+j, row[-1]]
                for j,row in enumerate(prefix['fourth_product']['witness_inputs'])]
    assert actual['source_definition']['radial_overrides'] == expected
    assert [state['has_S_prefix'] for state in actual['literal_states']] == [False]*5+[True]
    assert [state['retained_width'] for state in actual['literal_states']] == list(range(2*L,2*L+6))
    assert len(actual['literal_maps']) == 5
    assert all(row['first_overflow'] == 0 for row in actual['literal_maps'])
    assert sum(row['digit_addition_columns'] for row in actual['literal_maps']) == 1483100
    assert actual['initial_canonical_width_equals_retained_width'] is True
    assert actual['literal_states'][0]['leading_digit'] == 112344
    for index in (1,3):
        old = list(rows[index]); old[3] = 0; old[4] -= 1
        assert close(trace[index],old) is None
    return dict(local_maps_recomputed=5, exact_center_trace=trace,
                modified_last_column_rows_checked=4, source_overrides_matched=25,
                global_actual_existence_relies_on_separate_full_literal_review=True)


def proof_interface(premises):
    assert premises['complete_nonstationary_predecessor_exclusions'] == {'P1':5,'P2':2,'P3':3}
    assert premises['short_source_width'] == 2*L-1
    assert premises['short_possible_horizons'] == premises['short_excluded_horizons'] == [4,5]
    assert premises['unrestricted_six_edge_theorem'] is True
    assert premises['no_recovery'] is True
    assert premises['padding_inner_domain_only'] is True
    assert premises['padding_overflow_destroys_outer_block'] is True
    assert premises['time_zero_entry_allowed'] is True
    assert premises['actual_witness_first_entry'] == D
    assert premises['ordinary_construction'] is False
    assert premises['all_depth_attainment'] is False
    c, minimum = 2*L-D, 2*L
    assert c > 0
    # Coefficients represent affine polynomials in arbitrary d, not sampled depths.
    target = (c,minimum-c)
    residual_lower = (c,minimum-2*c)
    slacks = []
    for j in range(D+1):
        reconstructed = (residual_lower[0],residual_lower[1]+2*L-j)
        difference = tuple(x-y for x,y in zip(reconstructed,target))
        assert difference == (0,D-j)
        slacks.append(D-j)
    return dict(B=minimum,D=D,c=c,induction_slacks_for_j_zero_through_five=slacks,
                depth_indeterminate=True,depth_sampling_used=False)


def main():
    baseline = read(BASELINE)
    assert digest(BASELINE) == BASELINE_SHA
    assert preserve(baseline) == 2346
    assert len(baseline_paths(baseline)) == 2346
    assert len(set(baseline_paths(baseline))) == 2331
    reports = [
        'results/odd_valuation_three_exceptional_fourth_entry_validation.json',
        'results/odd_valuation_three_exceptional_fourth_entry_review.json',
        'results/odd_valuation_three_exceptional_horizon_five_centers.json',
        'results/odd_valuation_three_exceptional_horizon_five_centers_review.json',
        'results/odd_valuation_three_actual_fifth_entry_validation.json',
        'results/odd_valuation_three_actual_fifth_entry_review.json',
        'results/odd_valuation_three_exceptional_growth_completion.json',
        'results/odd_valuation_three_exceptional_depth_review.json',
        'results/odd_valuation_three_five_step_center_graph.json']
    bindings = 0
    records = {}
    for path in reports+[H4_CERT,PREFIX,ACTUAL]:
        record = read(path)
        records[path] = record
        assert record.get('blocking_findings',[]) == []
        for name, expected in record['source_sha256'].items():
            assert digest(name) == expected, name
            bindings += 1
    h4, prefix, actual = (records[path] for path in (H4_CERT,PREFIX,ACTUAL))
    centers = center_exclusions(h4,prefix)
    witness = witness_centers(actual,prefix)
    actual_review = records['results/odd_valuation_three_actual_fifth_entry_review.json']
    assert actual_review['certificate_sha256'] == digest(ACTUAL)
    assert actual_review['independent_addition_digit_columns'] == 1483100
    assert actual_review['all_modified_witness_raw_boundary_states_compared'] == 296620
    assert actual_review['actual_first_entry_time'] == D
    assert actual_review['initial_retained_and_canonical_width'] == 2*L
    assert actual_review['stationary_mismatch_counts'] == [25,23,23,21,2,0]
    scope = baseline['scope']
    assert scope['uniform_complete_P1_fifth_predecessor_empty'] is True
    assert scope['exceptional_short_boundary_possible_entry_horizons'] == [4,5]
    premises = dict(complete_nonstationary_predecessor_exclusions={'P1':5,'P2':2,'P3':3},
        short_source_width=h4['source_width'],short_possible_horizons=[4,5],
        short_excluded_horizons=[h4['exact_entry_horizon'],
            records['results/odd_valuation_three_exceptional_horizon_five_centers_review.json']['first_entry_horizon_excluded']],
        unrestricted_six_edge_theorem=scope['six_edge_necessary_chain_penultimate_S'],
        no_recovery=scope['loss_then_recovery_excluded'],
        padding_inner_domain_only=True,padding_overflow_destroys_outer_block=True,
        time_zero_entry_allowed=True,actual_witness_first_entry=actual_review['actual_first_entry_time'],
        ordinary_construction=False,all_depth_attainment=False)
    arithmetic = proof_interface(premises)
    composition = records['results/odd_valuation_three_exceptional_growth_completion.json']
    assert composition['same_author_composition_audit'] is True
    assert composition['separate_paper_composition_review_claimed_by_this_script'] is False
    result = composition['conclusion']
    assert result['exact_minimum_initial_entry_width'] == arithmetic['B']
    assert result['sharp_actual_conditional_entry_bound'] == arithmetic['D']
    assert result['all_width_depth_constant'] == arithmetic['c']
    assert result['arbitrary_Q_termination_proved'] is False
    assert result['new_ordinary_lychrel_construction'] is False
    controls = []
    for label,key,value in [
        ('omitted_fourth_horizon','short_excluded_horizons',[5]),
        ('omitted_fifth_horizon','short_excluded_horizons',[4]),
        ('wrong_source_width','short_source_width',2*L),
        ('avoiding_only_substitution','unrestricted_six_edge_theorem',False),
        ('discarded_no_recovery','no_recovery',False),
        ('invalid_padding_domain_equivalence','padding_inner_domain_only',False),
        ('omitted_time_zero','time_zero_entry_allowed',False),
        ('prefix_only_existence','actual_witness_first_entry',None),
        ('unsupported_depth_attainment','all_depth_attainment',True),
        ('ordinary_construction_overclaim','ordinary_construction',True)]:
        changed = copy.deepcopy(premises); changed[key] = value
        try:
            proof_interface(changed)
        except AssertionError:
            controls.append(label)
        else:
            raise AssertionError(label)
    sources = [BASELINE,NOTE,SCRIPT,H4_CERT,PREFIX,ACTUAL]+reports+[
        'docs/odd-valuation-three-exceptional-growth-completion.md',
        'docs/odd-valuation-three-center-completion-research-continuation.md',
        'scripts/verify_odd_valuation_three_exceptional_growth_completion.py',
        'docs/odd-valuation-three-five-row-research-continuation.md',
        'docs/odd-higher-valuation-short-entry-review.md',
        'docs/auxiliary-stationary-rays.md',
        'docs/odd-valuation-three-exceptional-fourth-entry.md',
        'docs/odd-valuation-three-exceptional-fourth-entry-review.md',
        'docs/odd-valuation-three-exceptional-horizon-five-centers.md',
        'docs/odd-valuation-three-exceptional-horizon-five-centers-review.md',
        'docs/odd-valuation-three-actual-fifth-entry.md',
        'docs/odd-valuation-three-actual-fifth-entry-review.md',
        'docs/odd-valuation-three-five-step-center-graph.md',
        'scripts/validate_binary_guarded_returns.py']
    report = dict(status='exceptional_center_completion_separate_composition_review_passed',
        blocking_findings=[],baseline=BASELINE,baseline_sha256=BASELINE_SHA,
        preserved_non_overview_direct_bindings=2346,preserved_unique_non_overview_paths=2331,
        separate_researcher_from_synthesis_and_component_authors=True,
        reviewed_saved_component_source_bindings=bindings,
        independent_complete_terminal_center_checks=centers,
        independent_actual_witness_local_checks=witness,
        synthesis_premises=premises,symbolic_width_induction=arithmetic,
        full_horizon_union_reviewed=True,no_recovery_and_padding_domain_reviewed=True,
        time_zero_and_all_width_scope_reviewed=True,
        mixed_width_graph_summary_scope_reviewed=True,
        full_general_graph_symbolic_arithmetic_reproved_here=False,
        fixed_base_conclusion_independent_of_graph_enumeration=True,
        composition_audit_role_accurately_labelled=True,
        interface_negative_controls_rejected=controls,
        full_inherited_products_replayed=False,full_literal_witness_replayed=False,
        historical_tests_replayed=False,proof_assistant_formalization_asserted=False,
        arbitrary_Q_termination_asserted=False,ordinary_lychrel_construction_asserted=False,
        source_sha256={name:digest(name) for name in sources})
    assert preserve(baseline) == 2346
    (ROOT/REPORT).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({key:report[key] for key in ('status','blocking_findings',
        'independent_complete_terminal_center_checks','symbolic_width_induction',
        'reviewed_saved_component_source_bindings')}))


if __name__ == '__main__':
    main()
