"""Audit the exceptional package and independently check its full witness."""
from hashlib import sha256
from pathlib import Path
import ast
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_single_critical_depth import integer_columns

BASELINE = 'results/valuation_three_uniform_checkpoint_verification.json'
BASELINE_SHA = '29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee'
CERTIFICATE = 'results/odd_valuation_three_exceptional_depth_certificate.json.gz'
VALIDATION = 'results/odd_valuation_three_exceptional_depth_validation.json'
FINITE_VALIDATION = 'results/odd_valuation_three_finite_remainder_validation.json'
CHECKER = 'scripts/validate_odd_valuation_three_exceptional_depth.py'
NOTE = 'docs/odd-valuation-three-exceptional-depth-review.md'
SCRIPT = 'scripts/review_odd_valuation_three_exceptional_depth.py'
REPORT = 'results/odd_valuation_three_exceptional_depth_review.json'
B, M, N, L, I, R = 224691, 112345, 449389, 74154, 74133, 74130


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    saved = json.loads((ROOT/BASELINE).read_text())
    assert preserve(saved) == 2300
    assert len(set(saved['inherited_non_overview_files_sha256']) |
               set(saved['new_files_sha256'])) == 2292


def root():
    states, symbols, orbit, seen = [], [], [], set()
    c, d, k, w = 0, 0, 1, 2*M+7
    sharp_bounds = {(0, 0): (0, M), (0, 1): (M, 2*M-2),
                    (1, 0): (2, M), (1, 1): (M, 2*M)}
    while (c, d, k) not in seen:
        seen.add((c, d, k))
        states.append((c, d, 1-c, 1-d, k))
        assert w == (k+(B+3)*c+2*d-B-2) % N
        orbit.append(w)
        choices = []
        for D in (0, 1):
            next_k = B*(1+d)-2*k-1+c-2*D
            lower, upper = sharp_bounds[d, D]
            if lower <= next_k <= upper:
                choices.append((D, next_k))
        assert len(choices) == 1
        D, next_k = choices[0]
        symbols.append(B*(1+d)-k-1-D)
        c, d, k = d, D, next_k
        w = -2*w % N
    assert (c, d, k, w) == (0, 0, 1, 2*M+7)
    assert len(states) == len(set(orbit)) == L
    assert not set(orbit) & {M+2, 3*M+7}
    assert [j for j, value in enumerate(orbit) if value in {M+3, 3*M+6}] == [I]
    assert states[I] == (0, 0, 1, 1, M)
    assert states[R] == (0, 0, 1, 1, 14042)
    return states+[states[0]], symbols, orbit


def verify_witness(saved, states, symbols):
    prefix = saved['prefix']
    overrides = {item['index']: tuple(item['state']) for item in prefix['outer_boundary_overrides']}
    inputs = {item['index']: item['input'] for item in prefix['outer_input_overrides']}
    assert set(overrides) == {R-1, R} and set(inputs) == {R-1}
    assert prefix['length'] == R and prefix['initial_four_rows'] == [[0, 0, 1, 1, 1]]*4
    count = 0
    for j in range(R):
        stationary = (symbols[j], states[j+1])
        assert stationary in integer_columns(B, states[j], symbols[j])
        count += 3
        target = overrides.get(j+1, states[j+1])
        assert (inputs.get(j, symbols[j]), target) in integer_columns(B, overrides.get(j, states[j]), symbols[j])
        count += 1
    tail = saved['fourth_product']
    path = [tuple(tuple(row) for row in stack) for stack in tail['witness_path']]
    assert path[0] == (states[R],)*3+(overrides[R],)
    assert len(path) == 25 and len(tail['witness_inputs']) == 24
    for j, (source, target, inputs) in enumerate(zip(path, path[1:], tail['witness_inputs']), R):
        wanted = symbols[j]-M*int(j in (I-1, I))
        assert len(source) == len(target) == len(inputs) == 4
        for row, following, symbol in zip(source, target, inputs):
            assert (symbol, following) in integer_columns(B, row, wanted)
            wanted = symbol
            count += 1
    assert count == 4*L
    integer_columns.cache_clear()
    return count


def main():
    preservation()
    certificate = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    validation = json.loads((ROOT/VALIDATION).read_text())
    finite = json.loads((ROOT/FINITE_VALIDATION).read_text())
    assert finite['status'] == 'finite_valuation_three_remainder_independently_reconstructed'
    assert finite['compared_complete_layers'] == 1402
    assert finite['compared_state_domain_records'] == 12723312
    assert finite['qualifying_stopping_root_parameters'] == [M]
    assert not finite['blocking_findings']
    for name, checksum in finite['source_sha256'].items():
        assert digest(name) == checksum, name
    assert digest(CERTIFICATE) == 'bd1c12180d843ac00da65846169d51e8b63a39d25f0c83f7cecbb4079b2ed326'
    for record in (certificate, validation):
        for name, checksum in record['source_sha256'].items():
            assert digest(name) == checksum, name
        assert record['complete_P1_fourth_predecessor_nonempty'] is True
        assert record['complete_P1_fifth_predecessor_empty'] is True
        for field in ('actual_finite_Q_chain_asserted', 'finite_center_closure_asserted',
                      'ordinary_lychrel_construction_asserted'):
            assert record[field] is False
    assert validation['compared_complete_layers'] == 36
    assert validation['compared_complete_stacks'] == 29248
    assert validation['fifth_empty_relative_boundary'] == 7
    assert validation['new_producer_imported'] is False
    assert not validation['blocking_findings']
    tree = ast.parse((ROOT/CHECKER).read_text())
    modules = [node.module for node in ast.walk(tree) if isinstance(node, ast.ImportFrom)]
    assert 'scripts.validate_odd_single_critical_depth' in modules
    assert all('certify_odd_valuation_three' not in module for module in modules if module)
    assert (B+5) % 8 == 0 and (B+5) % 16 == 8
    states, symbols, orbit = root()
    assert sha256(json.dumps(orbit, separators=(',', ':')).encode()).hexdigest() == certificate['orbit_sha256']
    count = verify_witness(certificate, states, symbols)
    source_names = (BASELINE, CERTIFICATE, VALIDATION, FINITE_VALIDATION, CHECKER, NOTE, SCRIPT,
        'docs/odd-valuation-three-exceptional-depth.md',
        'scripts/certify_odd_valuation_three_exceptional_depth.py',
        'scripts/validate_odd_single_critical_depth.py',
        'docs/odd-valuation-three-local-windows.md',
        'docs/odd-valuation-three-four-row-cutoff.md', 'docs/odd-interval-pulses.md')
    result = dict(status='exceptional_depth_mathematical_scope_and_full_witness_reviewed',
        blocking_findings=[], baseline=BASELINE, baseline_sha256=BASELINE_SHA,
        preserved_non_overview_direct_bindings=2300, preserved_unique_non_overview_paths=2292,
        certificate=CERTIFICATE, separate_equation_validation_report=VALIDATION,
        author_checker_code_reviewed=True, author_product_checker_rerun_by_review=False,
        complete_product_reconstruction_attributed_to=VALIDATION,
        independent_sharp_stationary_root_reconstruction=True,
        checked_modular_orbit_coordinates=L, critical_indices=[I], trap_indices=[],
        independently_checked_full_witness_row_columns=count,
        witness_check_method='Membership in frozen sum/difference inverse columns; package checker uses forward equations.',
        unique_exception_to_fourth_predecessor_emptiness=224691,
        uniqueness_depends_on='Independent finite-band reconstruction plus frozen unbounded cutoff.',
        uniform_single_critical_valuation_three_fifth_predecessor_empty=True,
        uniform_six_edge_penultimate_word_is_S=True,
        conditional_entry_bound_from_width_at_least_2L=5,
        loss_and_recovery_in_complete_prefix_regime_impossible=True,
        actual_fifth_entry_realization_asserted=False, finite_center_closure_asserted=False,
        arbitrary_auxiliary_termination_asserted=False, ordinary_lychrel_construction_asserted=False,
        all_width_depth_bound_asserted=False, proof_assistant_formalization_asserted=False,
        historical_products_or_test_suites_rerun=False,
        source_sha256={name: digest(name) for name in source_names})
    preservation()
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(status=result['status'], witness_row_columns=count, report_sha256=digest(REPORT))))


if __name__ == '__main__':
    main()
