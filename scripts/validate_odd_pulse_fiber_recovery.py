"""Check raw carry-fiber recovery and a false scalar continuation.

The independent frozen integer-column solver supplies every raw edge.
No uniform reference encounter or seed-reachability conclusion is drawn.
"""
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_odd_single_critical_depth import integer_columns

REPORT = 'results/odd_pulse_fiber_recovery_validation.json'


def targets(base, frontier, output):
    return {row for source in frontier for _, row in integer_columns(base, source, output)}


def check_controls():
    one_column, two_columns, boundary_sources = 0, 0, 0
    for base in range(5, 20, 2):
        m = base//2
        for a, d, e, f in product((0, 1), repeat=4):
            for pending in range(base):
                source = (a, d, e, f, pending)
                rho = pending+e-f
                for value in range(1, 2*m):
                    output = rho+value
                    if not 0 <= output <= 4*m:
                        continue
                    actual = targets(base, {source}, output)
                    pair = d, (value-a) % 2
                    expected = {(pair[0], pair[1], f, F, value-f+F) for F in (0, 1)}
                    assert expected <= actual
                    assert all(row[4]+row[2]-row[3] == value for row in actual)
                    one_column += 1
                    boundary_sources += rho in (-1, 0, 2*m, base)
                    # Exhaust all second targets in the smaller bases; the
                    # larger ones retain the one-column exhaustive control.
                    if base <= 11:
                        for following in range(1, 2*m):
                            final = targets(base, actual, value+following)
                            last_pair = pair[1], (following-pair[0]) % 2
                            full = {(last_pair[0], last_pair[1], E, F, following-E+F)
                                    for E, F in product((0, 1), repeat=2)}
                            assert full <= final
                            two_columns += 1
        integer_columns.cache_clear()
    false_positives = []
    for base in (5, 7, 11, 55, 887):
        for a, d in product((0, 1), repeat=2):
            frontier = {(a, d, e, f, 1-e+f) for e, f in product((0, 1), repeat=2)}
            layers = [sorted(frontier)]
            for output in (base+1, 0, base+1):
                frontier = targets(base, frontier, output)
                layers.append(sorted(frontier))
            values = [sorted({row[4]+row[2]-row[3] for row in layer}) for layer in layers]
            assert values == [[1], [-1], [1], []]
            assert {row[2] for row in layers[2]} == {1}
            false_positives.append({'base': base, 'initial_first_pair': [a, d],
                                    'outputs': [base+1, 0, base+1],
                                    'formal_scalar_values': [1, -1, 1, -1],
                                    'raw_normalized_layers': values,
                                    'complete_raw_layers': layers})
        integer_columns.cache_clear()
    return {'status': 'raw_interior_fiber_recovery_verified',
            'summary': {'exhaustive_one_column_controls': one_column,
                        'one_column_controls_with_boundary_source': boundary_sources,
                        'exhaustive_two_column_controls': two_columns,
                        'false_scalar_continuations': len(false_positives)},
            'false_scalar_continuation_controls': false_positives,
            'arbitrary_post_boundary_scalar_equivalence_asserted': False,
            'false_positive_reference_word_realization_asserted': False,
            'false_positive_critical_seed_reachability_asserted': False,
            'qualifying_boundary_spacing_proved': False,
            'uniform_extinction_asserted': False,
            'ordinary_lychrel_existence_asserted': False}


def main():
    result = check_controls()
    names = ('scripts/validate_odd_pulse_fiber_recovery.py',
             'scripts/validate_odd_single_critical_depth.py',
             'docs/odd-pulse-fiber-recovery.md', 'docs/odd-pulse-scalar-projection.md')
    result['source_sha256'] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in names}
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], **result['summary']}))


if __name__ == '__main__':
    main()
