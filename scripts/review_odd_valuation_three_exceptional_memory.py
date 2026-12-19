"""Bind the memory review and independently reconstruct its affine prefix."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import ceil, floor
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

PACKAGE_REPORT = 'results/odd_valuation_three_exceptional_memory.json'
REVIEW_NOTE = 'docs/odd-valuation-three-exceptional-memory-review.md'
REVIEW_SCRIPT = 'scripts/review_odd_valuation_three_exceptional_memory.py'
REVIEW_REPORT = 'results/odd_valuation_three_exceptional_memory_review.json'
BASELINE = 'results/higher_valuation_checkpoint_verification.json'
BASELINE_SHA = '75d9c9640863a8f67698bb08850a07855022e2c99a33ef1bc613dc810dc3a6e7'


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def add(*terms):
    return tuple(sum(term[i] for term in terms) for i in (0, 1))


def scale(number, term):
    return tuple(number*value for value in term)


def allowed(inequalities):
    lower, upper = 3, None
    for slope, constant in inequalities:
        if not slope:
            if constant < 0:
                return None
        elif slope > 0:
            lower = max(lower, ceil(F(-constant, slope)))
        else:
            limit = floor(F(-constant, slope))
            upper = limit if upper is None else min(upper, limit)
    return None if upper is not None and upper < lower else (lower, upper)


def direct_edges(source, output):
    a, d, e, f, pending = source
    base, top = (16, 3), (16, 2)
    for A, D, E, Fbit in product((0, 1), repeat=4):
        twice = add(output, scale(-1, pending), (0, -a-D-e),
                    scale(A+d+E, base))
        assert twice[0] % 2 == 0
        if twice[1] % 2:
            continue
        symbol = tuple(value//2 for value in twice)
        u = add(symbol, (0, a), scale(-A, base))
        v = add(symbol, (0, D), scale(-d, base))
        low = add(u, v, (0, e), scale(-E, base))
        following = add(u, v, (0, Fbit), scale(-f, base))
        constraints = [symbol, add(scale(2, top), scale(-1, symbol))]
        for digit in (pending, u, v, low, following):
            constraints.extend((digit, add(top, scale(-1, digit))))
        domain = allowed(constraints)
        if domain is not None:
            assert add(low, pending) == output
            yield symbol, (A, D, E, Fbit, following), domain


def as_json(value):
    return json.loads(json.dumps(value))


def verify_prefix(saved):
    layer = {(0, 0, e, f, (4, -e+f)) for e, f in product((0, 1), repeat=2)}
    edges, counts = [], []
    for phase in range(2, 5):
        records = [{'state': state, 'domains': [(3, None)]} for state in sorted(layer)]
        assert as_json(records) == saved['layers'][phase-2]['raw_rows']
        counts.append(len(layer))
        if phase == 4:
            break
        outputs = (((0, 2), (8, 3)), ((8, -4), (16, -3)))[phase-2]
        following = set()
        for source in sorted(layer):
            for output in outputs:
                for symbol, target, domain in direct_edges(source, output):
                    assert domain == (3, None) and target[2] == source[3]
                    following.add(target)
                    edges.append({'phase': phase, 'source': source, 'output': output,
                                  'input': symbol, 'target': target, 'domain': domain,
                                  'switch': 0})
        layer = following
    canonical = lambda rows: sorted(json.dumps(row, sort_keys=True) for row in as_json(rows))
    assert canonical(edges) == canonical(saved['edges'])
    assert counts == [4, 4, 8] and len(edges) == 24
    return {'raw_rows_by_layer': counts, 'raw_state_domain_records': sum(counts),
            'direct_input_edges': len(edges), 'parameter_domain': [3, None],
            'shared_package_prefix_solver_used': False}


def verify_records(report):
    values = ({('N', 0): 0, ('N', 1): 1, ('P', 1): 2, ('M', 0): -3},
              {('N', 0): 1, ('N', 1): 0, ('P', 1): -3, ('M', 0): 2})
    for row in report['signed_potential_inequalities']:
        parity, switch = row['parity'], row['switch']
        delta = (-1)**(parity+1)*switch
        margin = values[1-parity][tuple(row['target'])]-values[parity][tuple(row['source'])]-(3*delta-1)
        assert delta == row['delta'] and margin == row['inequality_margin'] and margin >= 0
    expected = {'V_coefficients_low_to_high': ['-48', '34', '14'],
                'T_coefficients_low_to_high': ['-48', '44/3', '24', '28/3'],
                'W_times_K_plus_one_coefficients_low_to_high': ['0', '-86/3', '24', '14/3']}
    assert report['gap_polynomial_identities'] == expected
    for row in report['centered_recurrence_identities']:
        c, d, D, beta, z = row['c_d_D_beta_z']
        expected_delta = 1-2*c+13*d-4*D-9*beta if row['parity'] == 0 else 11+2*c-15*d-9*beta
        assert row['delta'] == expected_delta
    assert report['summary'] == {'affine_prefix_layers': 3, 'affine_prefix_raw_rows': 16,
        'affine_prefix_edges': 24, 'potential_inequalities': 16,
        'centered_recurrence_identities': 96, 'unit_congruence_controls': 20,
        'complete_return_negative_controls': 5}


def main():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2269
    report = json.loads((ROOT/PACKAGE_REPORT).read_text())
    sources = report['source_sha256']
    for path, checksum in sources.items():
        assert digest(path) == checksum, path
    prefix = verify_prefix(report['complete_affine_prefix'])
    verify_records(report)
    assert preserve(baseline) == 2269
    result = {'status': 'independent_mathematical_review_passed',
              'unresolved_mathematical_gaps': [],
              'wording_corrections_resolved_before_binding': [
                  'The inherited seed is introduced at the first critical site.',
                  'The gap-two sentence has no stray punctuation character.'],
              'independent_affine_prefix_audit': prefix,
              'mathematical_review': {
                  'changed_seed_and_signed_potential': 'passed',
                  'unit_orbit_from_critical_membership': 'passed',
                  'composite_Jacobi_order_equality': 'passed',
                  'centered_gap_signs_and_constants': 'passed',
                  'nonrepetition_and_complete_return_exclusion': 'passed',
                  'weighted_gap_count_and_uniform_asymptotic': 'passed',
                  'formal_memory_and_extinction_scope': 'passed'},
              'author_saved_control_counts': report['summary'],
              'historical_producer_or_whole_root_replay_performed': False,
              'broad_modulus_scan_performed': False,
              'ordinary_lychrel_existence_asserted': False,
              'universal_P1_extinction_asserted': False,
              'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
              'preserved_non_overview_bindings': 2269,
              'source_sha256': {path: digest(path) for path in sorted(
                  set(sources) | {PACKAGE_REPORT, REVIEW_NOTE, REVIEW_SCRIPT})}}
    (ROOT/REVIEW_REPORT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], **prefix}))


if __name__ == '__main__':
    main()
