"""Reconstruct both exceptional products and check every full-root witness column.

This checker never imports the new producer. Local products use the frozen
sum-and-difference column solver; witness edges use direct forward addition.
"""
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

BASELINE = 'results/valuation_three_uniform_checkpoint_verification.json'
BASELINE_SHA = '29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee'
NOTE = 'docs/odd-valuation-three-exceptional-depth.md'
SCRIPT = 'scripts/validate_odd_valuation_three_exceptional_depth.py'
CERTIFICATE = 'results/odd_valuation_three_exceptional_depth_certificate.json.gz'
REPORT = 'results/odd_valuation_three_exceptional_depth_validation.json'
M, BASE, MODULUS = 112345, 224691, 449389
RESET, CRITICAL, LENGTH = 74130, 74133, 74154
COUNTS = {
    4: [32,256,800,192,448,288,288,512,928,1568,352,224,
        288,320,64,64,128,256,64,128,64,128,192,384,448],
    5: [64,960,3904,1120,3840,2624,1920,2560,2176,1664,0],
}


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    data = json.loads((ROOT/BASELINE).read_text())
    assert preserve(data) == 2300
    assert len(set(data['inherited_non_overview_files_sha256']) | set(data['new_files_sha256'])) == 2292


def canonical(value):
    return json.loads(json.dumps(value))


def forward(source, target, symbol, wanted):
    a, d, e, f, pending = source
    A, D, E, F, next_pending = target
    assert all(bit in (0, 1) for bit in (a, d, e, f, A, D, E, F))
    assert 0 <= symbol <= 2*BASE-2
    low_first = symbol+a-BASE*A
    high_first = symbol+D-BASE*d
    low_second = low_first+high_first+e-BASE*E
    assert next_pending == low_first+high_first+F-BASE*f
    assert low_second+pending == wanted
    assert all(0 <= digit < BASE for digit in
               (pending, next_pending, low_first, high_first, low_second))


def reconstruct_root():
    """Use the stationary pending recurrence, not coordinate decoding."""
    current, seen, states, symbols, orbit = (0, 0, 1), set(), [], [], []
    while current not in seen:
        seen.add(current)
        c, d, pending = current
        states.append((c, d, 1-c, 1-d, pending))
        coordinate = (pending+(BASE+3)*c+d-(1-d)-BASE-1) % MODULUS
        orbit.append(coordinate)
        choices = []
        for D in (0, 1):
            next_pending = BASE*(1+d)-2*pending-1+c-2*D
            lower, upper = ((0, M) if D == 0 else (M, 2*M))
            if not lower <= next_pending <= upper:
                continue
            source, target = states[-1], (d, D, 1-d, 1-D, next_pending)
            symbol = BASE*(1+d)-pending-1-D
            try:
                forward(source, target, symbol, symbol)
            except AssertionError:
                continue
            choices.append((D, next_pending, symbol))
        assert len(choices) == 1
        D, next_pending, symbol = choices[0]
        symbols.append(symbol)
        current = (d, D, next_pending)
    assert current == (0, 0, 1) and len(states) == LENGTH
    assert len(set(orbit)) == LENGTH
    assert orbit[0] == 2*M+7
    assert all(right == -2*left % MODULUS for left, right in zip(orbit, orbit[1:]+orbit[:1]))
    assert not set(orbit) & {M+2, 3*M+7}
    assert [i for i, row in enumerate(states) if row[0] == row[1] and row[4] == M] == [CRITICAL]
    assert states[CRITICAL][:2] == (0, 0)
    return states+[states[0]], symbols, orbit


def rebuild(depth, states, stationary):
    current = set()
    for flags in product((0, 1), repeat=depth+1):
        rows = []
        for row in range(depth):
            e, f = (flags[-1] if row == depth-1 else 1), flags[row]
            rows.append((0, 0, e, f, (M-9)//8-e+f))
        current.add(tuple(rows))
    layers, outputs = [current], []
    for index in range(RESET, LENGTH):
        output = stationary[index]-M*int(index in (CRITICAL-1, CRITICAL))
        outputs.append(output)
        following = set()
        for stack in current:
            partial = [((), output)]
            for source in stack:
                partial = [(path+(target,), symbol) for path, wanted in partial
                           for symbol, target in integer_columns(BASE, source, wanted)]
            following.update(path for path, _ in partial)
        current = following
        layers.append(current)
        if not current:
            break
    result = dict(depth=depth, outputs=outputs,
                  references=states[RESET:RESET+len(layers)],
                  state_counts=[len(layer) for layer in layers],
                  layers=[sorted(layer) for layer in layers],
                  terminal_relative_boundary=-3+len(outputs))
    assert result['state_counts'] == COUNTS[depth]
    integer_columns.cache_clear()
    return canonical(result)


def check_scope(saved):
    assert saved['schema'] == 'odd-valuation-three-exceptional-depth-v1'
    assert saved['status'] == 'complete_fourth_predecessor_witness_and_empty_fifth_predecessor'
    assert (saved['m'], saved['base'], saved['modulus']) == (M, BASE, MODULUS)
    assert (saved['pair_count'], saved['critical_index'], saved['reset_index']) == (LENGTH, CRITICAL, RESET)
    assert saved['critical_class'] == 'A'
    assert saved['complete_P1_fourth_predecessor_nonempty'] is True
    assert saved['complete_P1_fifth_predecessor_empty'] is True
    for key in ('actual_finite_Q_chain_asserted', 'finite_center_closure_asserted',
                'ordinary_lychrel_construction_asserted'):
        assert saved[key] is False
    assert saved['baseline'] == BASELINE and saved['baseline_sha256'] == BASELINE_SHA
    assert saved['preserved_non_overview_direct_bindings'] == 2300
    assert saved['preserved_unique_non_overview_paths'] == 2292


def witness(saved, states, stationary):
    prefix, tail = saved['prefix'], saved['fourth_product']
    assert prefix['length'] == RESET
    assert prefix['first_three_rows'] == prefix['outer_row_default'] == 'stationary_raw_reference_path'
    overrides = {entry['index']: tuple(entry['state']) for entry in prefix['outer_boundary_overrides']}
    inputs = {entry['index']: entry for entry in prefix['outer_input_overrides']}
    assert set(overrides) == {RESET-1, RESET} and set(inputs) == {RESET-1}
    assert prefix['initial_four_rows'] == [list(states[0])]*4
    assert states[0] in ((0,0,1,0,0),(0,0,1,1,1))
    for index in range(RESET):
        for _ in range(3):
            forward(states[index], states[index+1], stationary[index], stationary[index])
        symbol = inputs[index]['input'] if index in inputs else stationary[index]
        if index in inputs:
            assert inputs[index]['output'] == stationary[index]
        forward(overrides.get(index, states[index]), overrides.get(index+1, states[index+1]),
                symbol, stationary[index])
    assert tail['witness_path'][0] == canonical((states[RESET],)*3+(overrides[RESET],))
    assert len(tail['witness_path']) == 25 and len(tail['witness_inputs']) == 24
    for local, (source, target, symbols) in enumerate(zip(tail['witness_path'],
                                                        tail['witness_path'][1:], tail['witness_inputs'])):
        assert len(source) == len(target) == len(symbols) == 4
        index = RESET+local
        wanted = stationary[index]-M*int(index in (CRITICAL-1, CRITICAL))
        for row, following, symbol in zip(source, target, symbols):
            forward(row, following, symbol, wanted)
            wanted = symbol
    return dict(full_root_columns=LENGTH, coupled_inverse_rows=4,
                explicit_raw_row_columns_checked=4*LENGTH,
                stationary_prefix_columns=RESET, tail_columns=24,
                terminal_stack=tail['witness_path'][-1], finite_center_closure_checked=False)


def mutations(saved, states, stationary, fifth_expected):
    rejected = []
    for label, mutate, check in (
        ('claimed_actual_finite_chain', lambda d: d.__setitem__('actual_finite_Q_chain_asserted', True), check_scope),
        ('missing_outer_prefix_override', lambda d: d['prefix']['outer_boundary_overrides'].pop(),
         lambda d: witness(d, states, stationary)),
        ('corrupted_prefix_input', lambda d: d['prefix']['outer_input_overrides'][0].__setitem__('input', 7022),
         lambda d: witness(d, states, stationary)),
        ('corrupted_tail_pending', lambda d: d['fourth_product']['witness_path'][8][2].__setitem__(4, 0),
         lambda d: witness(d, states, stationary)),
    ):
        changed = copy.deepcopy(saved)
        mutate(changed)
        try:
            check(changed)
        except AssertionError:
            rejected.append(label)
        else:
            raise AssertionError('accepted mutation '+label)
    changed = copy.deepcopy(saved['fifth_product'])
    changed['layers'][5].pop()
    try:
        assert changed == fifth_expected
    except AssertionError:
        rejected.append('omitted_fifth_product_state')
    else:
        raise AssertionError('accepted omitted state')
    return rejected


def main():
    preservation()
    saved = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    check_scope(saved)
    for name, expected in saved['source_sha256'].items():
        assert digest(name) == expected, name
    states, stationary, orbit = reconstruct_root()
    assert sha256(json.dumps(orbit, separators=(',', ':')).encode()).hexdigest() == saved['orbit_sha256']
    expected4, expected5 = rebuild(4, states, stationary), rebuild(5, states, stationary)
    assert {key: value for key, value in saved['fourth_product'].items()
            if key not in ('witness_path', 'witness_inputs')} == expected4
    assert saved['fifth_product'] == expected5
    witness_result = witness(saved, states, stationary)
    rejected = mutations(saved, states, stationary, expected5)
    sources = (BASELINE, NOTE, SCRIPT, CERTIFICATE,
               'scripts/certify_odd_valuation_three_exceptional_depth.py',
               'scripts/validate_odd_single_critical_depth.py', 'scripts/validate_binary_guarded_returns.py',
               'docs/odd-valuation-three-local-windows.md', 'docs/auxiliary-stationary-rays.md')
    result = dict(status='exceptional_depth_products_and_complete_root_witness_independently_verified',
                  baseline=BASELINE, baseline_sha256=BASELINE_SHA, certificate=CERTIFICATE,
                  certificate_sha256=digest(CERTIFICATE), preserved_non_overview_direct_bindings=2300,
                  preserved_unique_non_overview_paths=2292, base=BASE, modulus=MODULUS,
                  primitive_root_pairs=LENGTH, unique_critical_index=CRITICAL,
                  complete_P1_fourth_predecessor_nonempty=True, complete_P1_fifth_predecessor_empty=True,
                  root_stopping_relation=(3*2**21-10)//MODULUS,
                  fourth_product_state_counts=COUNTS[4], fifth_product_state_counts=COUNTS[5],
                  compared_complete_layers=len(expected4['layers'])+len(expected5['layers']),
                  compared_complete_stacks=sum(COUNTS[4])+sum(COUNTS[5]),
                  fifth_empty_relative_boundary=7, explicit_witness=witness_result,
                  new_producer_imported=False, direct_forward_witness_equations_checked=True,
                  independent_sum_difference_complete_products=True,
                  actual_finite_Q_chain_asserted=False, finite_center_closure_asserted=False,
                  ordinary_lychrel_construction_asserted=False,
                  separate_end_to_end_mathematical_review_asserted=False,
                  blocking_findings=[], mutation_controls_rejected=rejected,
                  source_sha256={name: digest(name) for name in sources})
    assert 3*2**21-10 == 14*MODULUS
    preservation()
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(status=result['status'], complete_layers=result['compared_complete_layers'],
                         complete_stacks=result['compared_complete_stacks'], full_witness_row_columns=4*LENGTH,
                         mutation_controls=len(rejected), report_sha256=digest(REPORT))))


if __name__ == '__main__':
    main()
