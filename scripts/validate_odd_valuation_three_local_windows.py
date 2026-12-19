"""Reconstruct valuation-three local products using independent raw equations."""
from copy import deepcopy
from hashlib import sha256
from itertools import product
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_single_critical_depth import (
    intersect, minus, plus, raw_columns, times, union_intervals,
)

BASELINE = 'results/complete_pulse_checkpoint_verification.json'
BASELINE_SHA = '25aca0abeb31ec09960bd6fbce0030bcc8f7b2dc361d99b606bebe0c3c4adba5'
CERTIFICATE = 'results/odd_valuation_three_local_windows_certificate.json.gz'
REPORT = 'results/odd_valuation_three_local_windows_validation.json'
SOURCE_FILES = (
    BASELINE, CERTIFICATE,
    'docs/odd-valuation-three-local-windows.md',
    'scripts/certify_odd_valuation_three_local_windows.py',
    'scripts/validate_odd_valuation_three_local_windows.py',
    'scripts/validate_odd_single_critical_depth.py',
    'scripts/validate_binary_guarded_returns.py',
    'docs/odd-single-critical-depth.md',
    'docs/odd-higher-valuation-entries.md',
    'docs/odd-interval-pulses.md',
    'docs/odd-pulse-memory.md',
    'docs/odd-noncritical-growth.md',
    'docs/auxiliary-stationary-rays.md',
)
PARAMETER_DOMAIN = (3, None)
M, BASE = (8, 1), (16, 3)


def canonical(value):
    return json.loads(json.dumps(value))


def reference():
    carries = ((0, 0), (0, 1), (1, 0), (0, 0), (0, 0),
               (0, 1), (1, 0), (0, 1), (1, 0))
    pending = (1, -1)
    normalized = [pending]
    states = [(0, 0, pending)]
    ranges = {(0, 0): ((0, 0), M), (0, 1): (M, minus(times(M, 2), (0, 2))),
              (1, 0): ((0, 2), M), (1, 1): (M, times(M, 2))}
    for (c, d), (A, D) in zip(carries, carries[1:]):
        assert A == d
        pending = plus(minus(times(BASE, 1+d), times(pending, 2)), (0, -1+c-2*D))
        lo, hi = ranges[A, D]
        assert intersect(PARAMETER_DOMAIN, [minus(pending, lo), minus(hi, pending)]) == PARAMETER_DOMAIN
        normalized.append(plus(pending, (0, D-A)))
        states.append((A, D, pending))
    # The short postcritical window cannot pass through the returning root.
    for c, d, k in states[4:]:
        assert (c, d) != (0, 0) or k != (0, 1)
        assert (c, d) != (1, 1) or minus(times(M, 2), k) != (0, 1)
    return normalized


def height(length):
    result = [0]*9
    for offset in range(-length+1, 1):
        result[offset+3] = -(-1)**(-offset)
    return result


def required_output(refs, h, j):
    return plus(plus(refs[j], refs[j+1]), times(M, h[j]+h[j+1]))


def rebuild(depth, length, columns, empty):
    refs, h = reference(), height(length)
    current = {}
    for flags in product((0, 1), repeat=depth+1):
        rows = []
        for row in range(depth):
            e = flags[-1] if row+1 == depth else 1
            f = flags[row]
            rows.append((0, 0, e, f, plus(refs[0], (0, f-e))))
        current[tuple(rows)] = [PARAMETER_DOMAIN]
    layers = [current]
    for phase in range(columns):
        next_layer = {}
        y = required_output(refs, h, phase)
        for stack, domains in current.items():
            for domain in domains:
                partial = [((), y, domain)]
                for state in stack:
                    partial = [(prefix+(following,), x, allowed)
                               for prefix, output, interval in partial
                               for x, following, allowed in raw_columns(BASE, state, output, interval)]
                for target, _, allowed in partial:
                    next_layer.setdefault(target, []).append(allowed)
        current = {stack: union_intervals(domains) for stack, domains in next_layer.items()}
        layers.append(current)
    assert bool(current) != empty
    return {
        'inverse_rows': depth, 'interval_length': length,
        'start_phase_relative_to_critical': -3,
        'final_boundary_relative_to_critical': columns-3,
        'final_layer_empty': empty,
        'parameter_domain': PARAMETER_DOMAIN,
        'reference_normalized': refs[:columns+1], 'heights': h[:columns+1],
        'state_domain_counts': [sum(map(len, layer.values())) for layer in layers],
        'layers': [[{'stack': stack, 'domains': domains}
                    for stack, domains in sorted(layer.items())] for layer in layers],
    }, layers


def normalized(row):
    a, d, e, f, p = row
    return a, d, e, plus(p, (0, e-f))


def terminal_audit(depth, layers):
    for stack, domains in layers[-2].items():
        inner, second = map(normalized, stack[:2])
        if depth == 2:
            assert inner == (1, 0, 0, (16, -8))
            assert second[3] == (16, -4)
            y, expected = (16, 14), {(0, 10), (8, 11)}
        else:
            assert inner == (0, 0, 1, (16, 1))
            assert second[3] == (12, 4)
            y, expected = (16, 5), {(0, 2), (8, 3)}
        for domain in domains:
            possible = set()
            for x, _, allowed in raw_columns(BASE, stack[0], y, domain):
                possible.add(x)
                assert x in expected
                # Even the smallest legal second-row pending digit exceeds x.
                gap = minus(minus(second[3], (0, 1)), x)
                assert intersect(allowed, [minus(gap, (0, 1))]) == allowed
            assert possible


def audit_seeds(seed_layers):
    summary = []
    for depth, layers in zip((2, 3), seed_layers):
        graph = layers[-1]
        assert all(domains == [PARAMETER_DOMAIN] for domains in graph.values())
        projected = {tuple(map(normalized, stack)) for stack in graph}
        if depth == 2:
            expected = {((0, 0, 1, (16, 1)), (0, 0, e, (4, 0))) for e in (0, 1)}
        else:
            expected = {((0, 0, 1, (16, 1)), (0, 0, 1, (4, 0)), (a, d, e, (6, 3)))
                        for a, d in ((0, 1), (1, 0), (1, 1)) for e in (0, 1)}
        assert projected == expected
        lifted = set()
        for stack in expected:
            for flags in product((0, 1), repeat=depth):
                lifted.add(tuple((a, d, e, f, plus(rho, (0, f-e)))
                                 for (a, d, e, rho), f in zip(stack, flags)))
        assert set(graph) == lifted
        summary.append({'depth': depth, 'raw_states': len(graph), 'normalized_states': len(projected)})
    return summary


def audit_survivor(record):
    assert record['parameter_domain'] == [3, None]
    assert record['phases'] == list(range(-3, 6))
    assert record['reference_normalized'] == canonical(reference())
    assert record['heights'] == height(3)
    assert record['complete_root_reachability_asserted'] is False
    assert record['indefinite_survival_asserted'] is False
    path = [tuple((a, d, e, f, tuple(p)) for a, d, e, f, p in stack)
            for stack in record['stack_path']]
    assert len(path) == 9 and all(len(stack) == 2 for stack in path)
    assert path[0][0][:3] == (0, 0, 1)
    assert all(row[:2] == (0, 0) and normalized(row)[3] == (1, -1) for row in path[0])
    for j, (source, target) in enumerate(zip(path, path[1:])):
        y = required_output(reference(), height(3), j)
        for row, following in zip(source, target):
            matches = [(x, allowed) for x, candidate, allowed in raw_columns(BASE, row, y, PARAMETER_DOMAIN)
                       if candidate == following]
            assert len(matches) == 1
            y, allowed = matches[0]
            assert allowed == PARAMETER_DOMAIN
    return 16


def check(data, expected):
    assert data['schema'] == 'odd-valuation-three-local-windows-v1'
    assert data['parameter_scope'] == 'm=8*t+1, every integer t>=3; b=2*m+1'
    assert data['base_scope'] == 'Stationary-positive odd b>=51, v2(b+5)=3.'
    assert data['reset_scope'] == 'The first critical site in spatial order, or a boundary satisfying the stated reset superset.'
    assert data['single_critical_conclusion'] == 'Pre^2(P2)=empty and Pre^3(P3)=empty.'
    assert data['two_critical_first_site_conclusion'] == 'Pre^2(P_(2,ell2))=empty and Pre^3(P_(3,ell2))=empty for every ell2 in 0..3.'
    assert data['length_one_inner_row_deletion_exact_on_interior_tail'] is True
    for flag in ('uniform_entry_bound_asserted', 'all_width_growth_bound_asserted',
                 'P1_extinction_asserted', 'ordinary_lychrel_existence_asserted'):
        assert data[flag] is False
    assert data['cases'] == canonical(expected[:2])
    assert data['length_one_seed_cases'] == canonical(expected[2:])
    audit_survivor(data['length_three_double_local_survivor'])


def mutations(data, expected):
    changes = (
        ('missing_case', lambda x: x['cases'].pop()),
        ('missing_state', lambda x: x['cases'][0]['layers'][1].pop()),
        ('finite_parameter_cap', lambda x: x['cases'][0]['parameter_domain'].__setitem__(1, 1000)),
        ('changed_reference', lambda x: x['cases'][1]['reference_normalized'][0].__setitem__(1, 0)),
        ('false_uniform_entry_scope', lambda x: x.__setitem__('uniform_entry_bound_asserted', True)),
        ('corrupted_survivor', lambda x: x['length_three_double_local_survivor']['stack_path'][3][1][4].__setitem__(1, 5)),
        ('omitted_P1_seed', lambda x: x['length_one_seed_cases'].pop()),
    )
    rejected = []
    for name, mutate in changes:
        changed = deepcopy(data)
        mutate(changed)
        try:
            check(changed, expected)
        except (AssertionError, KeyError, ValueError):
            rejected.append(name)
        else:
            raise AssertionError('mutation accepted: '+name)
    return rejected


def main():
    baseline = (ROOT/BASELINE).read_bytes()
    assert sha256(baseline).hexdigest() == BASELINE_SHA
    assert preserve(json.loads(baseline)) == 2242
    certificate = (ROOT/CERTIFICATE).read_bytes()
    data = json.loads(gzip.decompress(certificate))
    assert data['baseline'] == BASELINE and data['baseline_sha256'] == BASELINE_SHA
    assert data['preserved_non_overview_direct_bindings'] == 2242
    for name, digest in data['source_sha256'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    expected, all_layers = [], []
    for args in ((2, 2, 8, True), (3, 3, 6, True), (2, 1, 5, False), (3, 1, 5, False)):
        record, layers = rebuild(*args)
        expected.append(record)
        all_layers.append(layers)
    terminal_audit(2, all_layers[0])
    terminal_audit(3, all_layers[1])
    seeds = audit_seeds(all_layers[2:])
    check(data, expected)
    rejected = mutations(data, expected)
    # All possible short critical separations are excluded by size or residue.
    short_divisors = [abs((-2)**delta+1) for delta in range(1, 8)]
    assert short_divisors == [1, 5, 7, 17, 31, 65, 127]
    assert 127 % 32 != 13
    report = {
        'status': 'valuation_three_local_windows_exact_reconstruction_passed',
        'symbolic_parameter_domain': 'm=8*t+1; every integer t>=3, with no upper bound',
        'complete_product_cases': len(expected),
        'complete_layers': sum(len(x['layers']) for x in expected),
        'state_domain_records': sum(sum(x['state_domain_counts']) for x in expected),
        'state_domain_counts': [x['state_domain_counts'] for x in expected],
        'terminal_digit_gaps_verified': ['m-17>0', '(m-1)/2>0'],
        'length_one_seed_summary': seeds,
        'length_one_inner_row_deletion_exact_on_interior_tail': True,
        'inner_row_deletion_is_written_interior_lifting_proof': True,
        'universal_two_row_P3_survivor_columns': 16,
        'short_separation_divisors': short_divisors,
        'mutation_rejections': rejected,
        'imports_new_producer_arithmetic': False,
        'historical_producers_or_tests_rerun': False,
        'finite_base_sampling_used_as_unbounded_proof': False,
        'uniform_entry_bound_asserted': False,
        'all_width_growth_bound_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'certificate': CERTIFICATE, 'certificate_sha256': sha256(certificate).hexdigest(),
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2242,
        'preserved_unique_non_overview_paths': 2229,
        'author_source_bindings_checked': len(data['source_sha256']),
        'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCE_FILES},
    }
    assert preserve(json.loads(baseline)) == 2242
    (ROOT/REPORT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n')
    print(json.dumps({k: report[k] for k in ('status', 'complete_layers', 'state_domain_records', 'mutation_rejections')}))


if __name__ == '__main__':
    main()
