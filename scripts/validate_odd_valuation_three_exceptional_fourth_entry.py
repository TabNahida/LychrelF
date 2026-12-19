"""Independently rebuild the exceptional Pre3 tail and literal center gates."""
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
NOTE = 'docs/odd-valuation-three-exceptional-fourth-entry.md'
SCRIPT = 'scripts/validate_odd_valuation_three_exceptional_fourth_entry.py'
CERTIFICATE = 'results/odd_valuation_three_exceptional_fourth_entry_certificate.json.gz'
REPORT = 'results/odd_valuation_three_exceptional_fourth_entry_validation.json'
M, BASE, MODULUS = 112345, 224691, 449389
COUNTS = [16,64,144,40,72,48,48,48,96,192,48,48,96,192,48,48,96,192,48,96,144,144,160,240,320]


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    data = json.loads((ROOT/BASELINE).read_text())
    assert preserve(data) == 2346
    assert len(set(data['inherited_non_overview_files_sha256']) | set(data['new_files_sha256'])) == 2331


def canonical(value):
    return json.loads(json.dumps(value))


def forward(source, target, symbol, output):
    a, d, e, f, pending = source
    A, D, E, F, next_pending = target
    u, v = symbol+a-BASE*A, symbol+D-BASE*d
    low = u+v+e-BASE*E
    return (0 <= symbol <= 2*BASE-2 and all(0 <= digit < BASE for digit in
            (pending, u, v, low, next_pending)) and low+pending == output
            and next_pending == u+v+F-BASE*f)


def reference_window():
    states = [(0, 0, 14042)]
    stationary, coordinates = [], []
    for _ in range(24):
        a, d, pending = states[-1]
        possibilities = []
        for D in (0, 1):
            nxt = BASE*(1+d)-2*pending-1+a-2*D
            lo, hi = (0, M) if D == 0 else (M, 2*M)
            if not lo <= nxt <= hi:
                continue
            x = BASE*(1+d)-pending-1-D
            if forward((a,d,1-a,1-d,pending), (d,D,1-d,1-D,nxt), x, x):
                possibilities.append(((d,D,nxt), x))
        assert len(possibilities) == 1
        nxt, x = possibilities[0]
        states.append(nxt)
        stationary.append(x)
    for a, d, pending in states:
        coordinates.append((pending+(BASE+3)*a+d-(1-d)-BASE-1) % MODULUS)
    assert all(right == -2*left % MODULUS for left, right in zip(coordinates, coordinates[1:]))
    assert states[3] == (0,0,M) and states[-1] == (0,0,1)
    assert (0,0,1) not in states[:-1]
    assert (1,1,2*M-1) not in states
    outputs = [x-M*int(index in (2,3)) for index, x in enumerate(stationary)]
    return states, coordinates, outputs


def digit_add_reverse(digits, initial_carry):
    carry, result = initial_carry, []
    for left, right in zip(digits, reversed(digits)):
        carry, digit = divmod(left+right+carry, BASE)
        result.append(digit)
    return result, carry


def literal_gates(source, target, inputs):
    a, d, e, f, pending = source[2]
    final = target[2]
    outer = False
    if inputs[2] % 2 == 0:
        middle = inputs[2]//2
        carry1, first = divmod(2*middle+a, BASE)
        carry2, second = divmod(2*first+e, BASE)
        outer = (carry1 == d and carry2 == f and final == (d,a,f,e,second))
    g, G, h, H, center = target[1]
    empty_middle = g == G and h == H
    a, d, e, f, pending = target[0]
    first, carry1 = digit_add_reverse([center], a)
    second, carry2 = digit_add_reverse(first, e)
    inner = (a+d == 1 and pending+e-f == 1 and carry1 == d and carry2 == f)
    if inner:
        pair = second+[pending]
        last_first, last_carry1 = digit_add_reverse(pair, 0)
        _, last_carry2 = digit_add_reverse(last_first, 1)
        inner = last_carry1 == 0 and last_carry2 in (0,1)
    return outer, empty_middle, inner


def reconstruct():
    refs, coordinates, outputs = reference_window()
    states = set()
    for e in (0, 1):
        for high_bits in product((0, 1), repeat=3):
            states.add(tuple((0,0,1 if row < 2 else e,high_bits[row],
                              14042-(1 if row < 2 else e)+high_bits[row]) for row in range(3)))
    layers, last = [states], set()
    for index, output in enumerate(outputs):
        following = set()
        for source in states:
            partial = [((), (), output)]
            for row in source:
                partial = [(path+(target,), symbols+(x,), x)
                           for path, symbols, wanted in partial
                           for x, target in integer_columns(BASE, row, wanted)]
            for target, inputs, _ in partial:
                following.add(target)
                if index == len(outputs)-1:
                    last.add((source, target, inputs, literal_gates(source, target, inputs)))
        states = following
        layers.append(states)
    assert [len(layer) for layer in layers] == COUNTS
    assert sum(COUNTS) == 2688 and len(last) == 928
    joint = {}
    for _, _, _, gates in last:
        key = ''.join(str(int(bit)) for bit in gates)
        joint[key] = joint.get(key, 0)+1
    assert joint == {'000':468,'100':60,'001':112,'010':260,'110':28}
    closed = {stack for stack in states if stack[1][0] == stack[1][1] and stack[1][2] == stack[1][3]}
    expected_pairs = {((1,0,1,f,f),(0,0,h,h,168506)) for f,h in product((0,1), repeat=2)}
    assert {stack[:2] for stack in closed} == expected_pairs and len(closed) == 96
    assert 2*168506+1-(BASE-1) == M-22 == 112323
    return dict(references=refs, coordinates=coordinates, outputs=outputs,
                layers=[sorted(layer) for layer in layers], state_counts=COUNTS,
                last_edges=[dict(source=s,target=t,inputs=x,gates=g) for s,t,x,g in sorted(last)],
                joint_gate_edge_counts=joint,
                gate_order=['outer_reflection_and_even_input','middle_empty_center','inner_exact_two_map_center_filter'],
                middle_closed_terminal_stacks=96, middle_closed_inner_first_carries=[1,0],
                middle_closed_center_digit=168506, required_first_center_digit=337013,
                largest_legal_digit=224690, strict_digit_excess=112323)


def sorted_edges(data):
    result = copy.deepcopy(data)
    result['last_edges'] = sorted(result['last_edges'], key=lambda edge:
                                  (edge['source'],edge['target'],edge['inputs'],edge['gates']))
    return result


def shape(saved):
    assert saved['schema'] == 'odd-valuation-three-exceptional-fourth-entry-v1'
    assert saved['status'] == 'complete_reset_superset_horizon_four_center_gate_empty'
    assert saved['baseline'] == BASELINE and saved['baseline_sha256'] == BASELINE_SHA
    assert saved['preserved_non_overview_direct_bindings'] == 2346
    assert saved['preserved_unique_non_overview_paths'] == 2331
    assert (saved['base'],saved['m'],saved['modulus']) == (BASE,M,MODULUS)
    assert (saved['pair_count'],saved['critical_index'],saved['reset_index']) == (74154,74133,74130)
    assert (saved['source_width'],saved['exact_entry_horizon']) == (148307,4)
    assert (saved['complete_last_edges'],saved['accepted_last_edges']) == (928,0)
    for key in ('reset_superset_root_reachability_needed','global_D4_prefix_exclusion_assumed',
                'short_boundary_all_entry_horizons_decided','actual_finite_witness_constructed',
                'ordinary_lychrel_construction_asserted'):
        assert saved[key] is False
    assert saved['one_actual_pullback'] == dict(source_width=148306,exact_entry_horizon=5,
        empty_by_preimage_of_empty_horizon_four_language=True,new_preimage_search_required=False)


def mutations(saved, expected):
    rejected = []
    for name, edit in (
        ('assumed_false_global_D4_theorem', lambda d: d.__setitem__('global_D4_prefix_exclusion_assumed',True)),
        ('unsupported_all_horizon_claim', lambda d: d.__setitem__('short_boundary_all_entry_horizons_decided',True)),
    ):
        changed = copy.deepcopy(saved)
        edit(changed)
        try:
            shape(changed)
        except AssertionError:
            rejected.append(name)
        else:
            raise AssertionError('accepted mutation '+name)
    for name, edit in (
        ('missing_reset_stack', lambda d: d['layers'][0].pop()),
        ('missing_last_edge', lambda d: d['last_edges'].pop()),
        ('changed_last_input', lambda d: d['last_edges'][0]['inputs'].__setitem__(2,0)),
        ('changed_middle_center', lambda d: d.__setitem__('middle_closed_center_digit',112344)),
        ('ignored_first_addition_overflow', lambda d: d.__setitem__('largest_legal_digit',337013)),
    ):
        changed = copy.deepcopy(saved['product'])
        edit(changed)
        try:
            assert sorted_edges(changed) == expected
        except AssertionError:
            rejected.append(name)
        else:
            raise AssertionError('accepted mutation '+name)
    return rejected


def main():
    preservation()
    saved = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    shape(saved)
    for name, expected_hash in saved['source_sha256'].items():
        assert digest(name) == expected_hash, name
    expected = canonical(reconstruct())
    assert sorted_edges(saved['product']) == expected
    rejected = mutations(saved, expected)
    sources = (BASELINE,NOTE,SCRIPT,CERTIFICATE,
               'scripts/certify_odd_valuation_three_exceptional_fourth_entry.py',
               'scripts/validate_odd_single_critical_depth.py','scripts/validate_binary_guarded_returns.py',
               'docs/odd-valuation-three-fourth-entry-center-filter-review.md',
               'docs/odd-valuation-three-local-windows.md','docs/odd-valuation-three-exceptional-depth.md',
               'docs/odd-higher-valuation-short-entry-review.md')
    result = dict(status='exceptional_horizon_four_center_obstruction_independently_reconstructed',
                  baseline=BASELINE, baseline_sha256=BASELINE_SHA,
                  preserved_non_overview_direct_bindings=2346,preserved_unique_non_overview_paths=2331,
                  certificate=CERTIFICATE,certificate_sha256=digest(CERTIFICATE),
                  base=BASE,source_width=148307,first_entry_horizon_excluded=4,
                  compared_complete_layers=25,compared_complete_raw_stacks=2688,
                  compared_complete_last_edges=928,terminal_raw_stacks=320,
                  joint_gate_edge_counts=expected['joint_gate_edge_counts'],accepted_last_edges=0,
                  middle_closed_terminal_stacks=96,forced_center_digit=168506,
                  forced_inner_first_carries=[1,0],required_first_center_digit=337013,
                  largest_legal_digit=224690,strict_digit_excess=112323,
                  independent_pending_recurrence_reference=True,
                  independent_sum_difference_raw_products=True,
                  literal_digit_center_gates_checked=True,new_producer_imported=False,
                  global_D4_prefix_exclusion_assumed=False,
                  all_short_boundary_entry_horizons_decided=False,
                  one_actual_pullback_exclusion=dict(source_width=148306,first_entry_horizon=5),
                  historical_producers_or_test_suites_rerun=False,
                  blocking_findings=[],mutation_controls_rejected=rejected,
                  source_sha256={name:digest(name) for name in sources})
    preservation()
    (ROOT/REPORT).write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status=result['status'],complete_layers=25,last_edges=928,
                         strict_digit_excess=112323,mutation_controls=len(rejected),report_sha256=digest(REPORT))))


if __name__ == '__main__':
    main()
