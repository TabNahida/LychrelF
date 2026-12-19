"""Certify the all-index 3-adic resolution of the base-27026 self-loop."""

from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
T = [[0, 1, 0], [0, 0, 1], [64, 12, -3]]
V = [-1, -39593, 81327]


def multiply(left, right):
    return [[sum(a*b for a, b in zip(row, column)) for column in zip(*right)] for row in left]


def valuation(value, prime):
    if value == 0:
        return None
    exponent = 0
    while value % prime == 0:
        exponent += 1
        value //= prime
    return exponent


def main():
    if __import__('sys').argv[1:]:
        raise SystemExit('this certificate writer takes no arguments')
    pumping_path = 'results/width15_carry_pumping.json'
    classification_path = 'results/parametric_core_layers_width15.json'
    pumping = json.loads((ROOT/pumping_path).read_text())
    classification = json.loads((ROOT/classification_path).read_text())
    reduction = pumping['new_base_recurrences']['27026']
    assert reduction['all_index_necessary_center_numerators'] == [-1, -2305]
    assert [pair[0] for pair in reduction['initial_pairs']] == V
    cube = multiply(multiply(T, T), T)
    lift = [[(cube[i][j]-(i == j))//3 for j in range(3)] for i in range(3)]
    assert all(cube[i][j] == (i == j)+3*lift[i][j] for i in range(3) for j in range(3))
    derivative = sum(a*b for a, b in zip(lift[0], V))
    assert derivative == -239720 and derivative % 3 == 1
    orbit, current = [], tuple(x % 19 for x in V)
    initial = current
    while current not in orbit:
        orbit.append(current)
        current = tuple(sum(a*b for a, b in zip(row, current)) % 19 for row in T)
    assert current == initial and len(orbit) == 9
    assert all(row[0] != -2305 % 19 for row in orbit)
    values = V[:]
    for _ in range(1000):
        values.append(-3*values[-1]+12*values[-2]+64*values[-3])
    assert all(valuation(value+1, 3) == valuation(n, 3) for n, value in enumerate(values) if n)
    assert values[8]+1 == -747767168
    controls = [{'n': n, 'v3_C_plus_one': valuation(values[n]+1, 3), 'v3_n': valuation(n, 3)}
                for n in range(1, len(values))]
    templates = [r for r in pumping['unresolved_templates'] if r['original_base'] == 27026]
    assert [(r['source_row'], r['insertion_depth']) for r in templates] == [(131, 1), (142, 2)]
    states = [classification['accepting_paths'][r['source_row']]['symbolic_state_path'][r['insertion_depth']]
              for r in templates]
    assert states[0] == states[1]
    assert templates[0]['suffix'] == templates[1]['suffix']
    sources = [pumping_path, classification_path, 'docs/width15-carry-pumping.md',
               'docs/base27026-self-loop.md', 'scripts/probe_base27026_self_loop.py']
    report = {'status': 'all_positive_repetitions_excluded_by_exact_target_resolution',
        'recurrence_coefficients_newest_first': [-3, 12, 64], 'initial_C': V,
        'necessary_targets_from_frozen_reduction': [-1, -2305],
        'transfer_matrix': T, 'matrix_cube': cube, 'lift_prime': 3, 'lift_exponent': 3,
        'lift_matrix': lift, 'projection_row': [1, 0, 0], 'projected_lift': derivative,
        'mod3_initial_state': [x % 3 for x in V],
        'mod19_state_orbit': [list(row) for row in orbit], 'mod19_second_target': -2305 % 19,
        'all_index_result': {'C_equals_minus_one_indices': [0], 'C_equals_minus_2305_indices': [],
                            'positive_n_valuation_identity': 'v_3(C_n+1)=v_3(n)',
                            'positive_insertion_integer_center_exists': False},
        'resolved_templates': templates, 'shared_initial_state': states[0],
        'finite_controls': {'maximum_n': 1002, 'valuation_checks': controls,
            'discarded_2adic_guess': {'claim': 'v_2(C_n+1)=v_2(n)+3', 'first_counterexample_n': 8,
                                     'C_plus_one': values[8]+1, 'actual_valuation': 7, 'guessed_valuation': 6}},
        'discovery_limits': {'odd_prime_bound_exclusive': 1000, 'per_prime_transition_cap': 1000000,
                             'broad_scan_used_in_proof': False},
        'source_and_artifact_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
        'scope': 'Two fixed self-loop templates only; arbitrary carry excursions remain outside this result.'}
    (ROOT/'results/base27026_self_loop.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], 'resolved_templates': len(templates),
                      'all_index_result': report['all_index_result'], 'finite_valuation_checks': len(controls)}))


if __name__ == '__main__':
    main()
