"""Independent last-column and carry-constraint review of the fifth-horizon gates."""
from collections import Counter
from functools import lru_cache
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

BASELINE = 'results/valuation_three_five_row_checkpoint_verification.json'
BASELINE_SHA = 'cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439'
AUTHOR_NOTE = 'docs/odd-valuation-three-exceptional-horizon-five-centers.md'
AUTHOR_SCRIPT = 'scripts/certify_odd_valuation_three_exceptional_horizon_five_centers.py'
AUTHOR_REPORT = 'results/odd_valuation_three_exceptional_horizon_five_centers.json'
FROZEN_CERTIFICATE = 'results/odd_valuation_three_exceptional_depth_certificate.json.gz'
FROZEN_VALIDATION = 'results/odd_valuation_three_exceptional_depth_validation.json'
FROZEN_REVIEW = 'results/odd_valuation_three_exceptional_depth_review.json'
NOTE = 'docs/odd-valuation-three-exceptional-horizon-five-centers-review.md'
SCRIPT = 'scripts/review_odd_valuation_three_exceptional_horizon_five_centers.py'
REPORT = 'results/odd_valuation_three_exceptional_horizon_five_centers_review.json'
B, M, L = 224691, 112345, 74154


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def canonical(value):
    return json.loads(json.dumps(value))


def commitment(value):
    return sha256(json.dumps(value,separators=(',',':')).encode()).hexdigest()


def read(name):
    content = (ROOT/name).read_bytes()
    return json.loads(gzip.decompress(content) if name.endswith('.gz') else content)


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    data = read(BASELINE)
    assert preserve(data) == 2346
    assert len(set(data['inherited_non_overview_files_sha256']) | set(data['new_files_sha256'])) == 2331


def bindings(record):
    for name, checksum in record['source_sha256'].items():
        assert digest(name) == checksum, name
    return len(record['source_sha256'])


@lru_cache(None)
def carry_solution(base, digits, low_carry):
    """Solve legal carries as bit constraints; do not use a digit-addition loop."""
    if not digits:
        return (), low_carry
    possibilities = []
    for tail in product((0,1), repeat=len(digits)):
        carries = (low_carry,)+tail
        output = tuple(digits[i]+digits[-1-i]+carries[i]-base*carries[i+1]
                       for i in range(len(digits)))
        if all(0 <= digit < base for digit in output):
            possibilities.append((output,carries[-1]))
    assert len(possibilities) == 1
    return possibilities[0]


def center_trace(base, row, digits):
    a,d,e,f,p = row
    assert all(bit in (0,1) for bit in (a,d,e,f))
    assert all(0 <= value < base for value in (*digits,p))
    first, high1 = carry_solution(base,tuple(digits),a)
    second, high2 = carry_solution(base,first,e)
    return dict(source_digits=list(digits),first_digits=list(first),
                actual_first_high=high1,required_first_high=d,
                second_digits=list(second),actual_second_high=high2,
                required_second_high=f,pending_digit=p,
                accepted=(high1,high2)==(d,f),output_digits=list(second)+( [p] ))


def terminal_trace(stack):
    digits, closures = [], []
    for index, stage in ((2,'empty_center'),(1,'one_digit_center'),(0,'two_digit_center')):
        trace = center_trace(B,stack[index],digits)
        closures.append(dict(row=index+1,stage=stage,**trace))
        if not trace['accepted']:
            return dict(accepted=False,failure_stage=stage,
                        failure_addition='first' if trace['actual_first_high'] != trace['required_first_high'] else 'second',
                        closures=closures)
        digits = trace['output_digits']
    final = []
    for high in (0,1):
        trace = center_trace(B,(0,0,1,high,high),digits)
        if trace['accepted']:
            final.append(dict(final_high=high,residual_digits=trace['output_digits']))
    return dict(accepted=bool(final),failure_stage=None if final else 'three_digit_center',
                closures=closures,final_options=final)


@lru_cache(None)
def raw_columns(source, output):
    a,d,e,f,p = source
    answer = []
    for A,D,E,F in product((0,1),repeat=4):
        twice = output-p-a-D-e+B*(A+d+E)
        if twice % 2:
            continue
        x = twice//2
        u,v = x+a-B*A,x+D-B*d
        low,pending = u+v+e-B*E,u+v+F-B*f
        if 0 <= x <= 2*B-2 and all(0 <= digit < B for digit in (p,u,v,low,pending)):
            answer.append((x,(A,D,E,F,pending)))
    assert len(answer) == len(set(answer))
    return tuple(answer)


def reconstruct(previous, terminals):
    records, terminal_counts, obstruction = [], Counter(), []
    one_digit_first_passes = 0
    for index, stack in enumerate(terminals):
        trace = terminal_trace(stack)
        records.append(dict(index=index,stack=stack,**trace))
        terminal_counts['initial_terminal_stacks'] += 1
        for closure in trace['closures']:
            if closure['accepted']:
                terminal_counts[closure['stage']+'_accepted'] += 1
            if closure['stage'] == 'one_digit_center' and closure['actual_first_high'] == closure['required_first_high']:
                one_digit_first_passes += 1
        assert not trace['accepted']
        if trace['failure_stage'] == 'two_digit_center':
            obstruction.append(index)
            assert stack[0] in ((1,0,1,0,0),(1,0,1,1,1))
            assert stack[1:3] == ((0,0,0,0,168506),(1,1,0,0,56063))
            assert trace['closures'][1]['output_digits'] == [224252,168506]
            assert trace['closures'][2]['first_digits'] == [168068,168068]
            assert trace['closures'][2]['actual_first_high'] == 1
            assert trace['closures'][2]['required_first_high'] == 0
    assert one_digit_first_passes == 32 and len(obstruction) == 16
    assert dict(terminal_counts) == dict(initial_terminal_stacks=448,empty_center_accepted=64,one_digit_center_accepted=16)
    target_index = {stack:i for i,stack in enumerate(terminals)}
    edges, edge_counts, covered = [], Counter(), set()
    for source_index, stack in enumerate(previous):
        partial = [((),(),M)]
        for row in stack:
            partial = [(path+(target,),inputs+(x,),x) for path,inputs,wanted in partial
                       for x,target in raw_columns(row,wanted)]
        for target,inputs,_ in partial:
            index = target_index[target]
            covered.add(index)
            a,d,e,f,_ = stack[3]
            reflected = inputs[3] % 2 == 0 and target[3][:4] == (d,a,f,e)
            edge_counts['raw_final_edges'] += 1
            if reflected:
                edge_counts['outer_reflection_accepted'] += 1
            for closure in records[index]['closures']:
                if closure['accepted']:
                    edge_counts[closure['stage']+'_accepted'] += 1
                    if reflected:
                        edge_counts['reflected_and_'+closure['stage']+'_accepted'] += 1
            edges.append(dict(source_index=source_index,terminal_index=index,inputs=inputs,
                              outer_reflection_accepted=reflected))
    assert covered == set(range(448)) and len(edges) == 1152
    assert dict(edge_counts) == dict(raw_final_edges=1152,outer_reflection_accepted=160,
        empty_center_accepted=128,one_digit_center_accepted=32,
        reflected_and_empty_center_accepted=32,reflected_and_one_digit_center_accepted=8)
    return canonical(records),dict(terminal_counts),canonical(edges),dict(edge_counts),obstruction


def finite_controls():
    result = []
    for base in (3,5,9):
        attempts = accepted = 0
        for width in range(4):
            for digits in product(range(base),repeat=width):
                for bits in product((0,1),repeat=4):
                    for pending in (0,1,base-1):
                        trace = center_trace(base,bits+(pending,),digits)
                        attempts += 1
                        accepted += trace['accepted']
        words = sum(base**width for width in range(4))
        assert attempts == 48*words and accepted == 12*words
        result.append(dict(base=base,widths=[0,1,2,3],comparisons=attempts,accepted=accepted))
    assert sum(row['comparisons'] for row in result) == 48768
    return result


def sorted_edges(edges):
    return sorted(edges,key=lambda row:(row['source_index'],row['terminal_index'],row['inputs'],row['outer_reflection_accepted']))


def verify_payload(saved, records, counts, edges, edge_counts, obstruction):
    assert saved['status'] == 'short_width_horizon_five_excluded_by_exact_terminal_center_gates'
    assert saved['baseline'] == BASELINE and saved['baseline_sha256'] == BASELINE_SHA
    assert (saved['base'],saved['source_width'],saved['map_count']) == (B,148307,5)
    assert saved['terminal_gate_records'] == records
    assert saved['terminal_gate_counts'] == counts
    assert sorted_edges(saved['reconstructed_final_edges']) == sorted_edges(edges)
    assert saved['final_raw_edge_counts'] == edge_counts
    assert saved['two_digit_obstruction_terminal_indices'] == obstruction
    assert saved['width_2L_minus_1_fifth_entry_impossible'] is True
    for key in ('arbitrary_width_fifth_entry_impossible_asserted','horizon_four_emptiness_asserted',
                'all_width_growth_bound_asserted','arbitrary_auxiliary_termination_asserted',
                'ordinary_lychrel_construction_asserted','all_reset_stacks_claimed_root_reachable',
                'prefix_reachability_needed','inherited_complete_product_replayed'):
        assert saved[key] is False


def controls(saved, expected):
    rejected = []
    for label, mutate in (
        ('omitted_terminal_record',lambda d:d['terminal_gate_records'].pop()),
        ('changed_terminal_pending',lambda d:d['terminal_gate_records'][0]['stack'][0].__setitem__(4,2)),
        ('ignored_two_digit_carry_mismatch',lambda d:d['terminal_gate_records'][64].__setitem__('accepted',True)),
        ('omitted_last_edge',lambda d:d['reconstructed_final_edges'].pop()),
        ('wrong_source_width_scope',lambda d:d.__setitem__('source_width',148308)),
    ):
        changed = copy.deepcopy(saved)
        mutate(changed)
        try:
            verify_payload(changed,*expected)
        except AssertionError:
            rejected.append(label)
        else:
            raise AssertionError('accepted mutation '+label)
    assert not center_trace(B,(0,1,0,0,0),[])['accepted']
    assert not center_trace(B,(0,0,0,1,0),[])['accepted']
    rejected += ['ignored_empty_first_carry','ignored_empty_second_carry']
    # A retained two-digit boundary control distinguishes both first-carry branches.
    for base in (3,5,9,B):
        for total in (0,base-2,base-1,base,2*base-2):
            digits = (min(total,base-1),max(0,total-base+1))
            _,out10 = carry_solution(base,digits,1)
            _,out01 = carry_solution(base,digits,0)
            assert (out10 == 0) == (total <= base-2)
            assert (out01 == 1) == (total >= base)
    return rejected


def main():
    preservation()
    author, frozen = read(AUTHOR_REPORT),read(FROZEN_CERTIFICATE)
    checked = sum(bindings(record) for record in (author,frozen,read(FROZEN_VALIDATION),read(FROZEN_REVIEW)))
    previous = [tuple(tuple(row) for row in stack) for stack in frozen['fourth_product']['layers'][-2]]
    terminals = [tuple(tuple(row) for row in stack) for stack in frozen['fourth_product']['layers'][-1]]
    assert len(previous) == 384 and len(terminals) == len(set(terminals)) == 448
    assert author['terminal_layer_sha256'] == commitment(frozen['fourth_product']['layers'][-1])
    assert author['preceding_layer_sha256'] == commitment(frozen['fourth_product']['layers'][-2])
    expected = reconstruct(previous,terminals)
    verify_payload(author,*expected)
    finite = finite_controls()
    assert finite == author['finite_center_equation_controls']
    selected = tuple(tuple(row) for row in frozen['fourth_product']['witness_path'][-1])
    assert terminal_trace(selected) == author['selected_frozen_witness_center_filter']
    rejected = controls(author,expected)
    sources = (BASELINE,AUTHOR_NOTE,AUTHOR_SCRIPT,AUTHOR_REPORT,FROZEN_CERTIFICATE,FROZEN_VALIDATION,
               FROZEN_REVIEW,NOTE,SCRIPT,'scripts/validate_binary_guarded_returns.py',
               'docs/odd-valuation-three-fourth-entry-center-filter.md',
               'docs/odd-valuation-three-fourth-entry-center-filter-review.md',
               'docs/odd-valuation-three-local-windows.md','docs/odd-interval-centers.md',
               'docs/odd-stationary-preimages.md')
    result = dict(status='exceptional_horizon_five_centers_independently_reviewed',
                  baseline=BASELINE,baseline_sha256=BASELINE_SHA,
                  preserved_non_overview_direct_bindings=2346,preserved_unique_non_overview_paths=2331,
                  author_report=AUTHOR_REPORT,author_report_sha256=digest(AUTHOR_REPORT),
                  source_bindings_checked=checked,blocking_findings=[],mathematical_corrections_required=False,
                  base=B,source_width=148307,first_entry_horizon_excluded=5,
                  complete_terminal_stacks_compared=448,complete_preceding_stacks_used=384,
                  complete_last_edges_reconstructed=1152,
                  terminal_gate_counts=expected[1],last_edge_gate_counts=expected[3],
                  one_digit_first_addition_survivors=32,two_digit_obstruction_stacks=16,
                  forced_centers=[[],[56063],[224252,168506]],forced_pair_sum=392758,
                  required_first_high_carry=0,actual_first_high_carry=1,
                  independent_bit_carry_constraint_solver=True,independent_direct_input_inverse_solver=True,
                  author_numerical_helpers_imported=False,inherited_full_product_replayed=False,
                  finite_control_comparisons=48768,finite_controls=finite,
                  mutation_controls_rejected=rejected,
                  author_commitment_controls_distinguished_from_gate_checks=True,
                  reviewer_authored_inherited_prefix_product_and_horizon_four_package=True,
                  reviewer_authored_this_horizon_five_package=False,
                  actual_width_2L_fifth_entry_witness_reviewed_here=False,
                  minimum_entry_width_asserted_by_this_review_alone=False,
                  arbitrary_width_fifth_entry_excluded=False,ordinary_lychrel_construction_asserted=False,
                  historical_producers_or_test_suites_rerun=False,
                  source_sha256={name:digest(name) for name in sources})
    preservation()
    (ROOT/REPORT).write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status=result['status'],terminal_stacks=448,last_edges=1152,
                         center_controls=48768,mutation_controls=len(rejected),report_sha256=digest(REPORT))))


if __name__ == '__main__':
    main()
