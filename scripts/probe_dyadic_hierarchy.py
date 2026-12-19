"""Save a bounded certificate for an all-index carry-prefix survival hierarchy."""

from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.dyadic_hierarchy import profiles


def main():
    if sys.argv[1:]:
        raise SystemExit('this certificate writer takes no arguments')
    rows = profiles(64)
    sources = ['lychrelf/dyadic_hierarchy.py', 'scripts/probe_dyadic_hierarchy.py',
               'docs/dyadic-hierarchy.md', 'docs/dyadic-core-base-sieve.md',
               'results/dyadic_core_sieve.json', 'results/dyadic_core_sieve_exploration.json',
               'docs/base27026-self-loop.md',
               'scripts/parametric_core_bases.py', 'scripts/parametric_core_recurrence.py']
    result = {'status': 'exact_prefix_hierarchy_and_obstruction_to_finite_literal_graph_closure',
        'carry_loop': '00001100', 'initial_state': {'p': [1, -2, 16], 't': [5, -2, 8]},
        'initial_domain': {'residue': 2, 'modulus': 16, 'minimum_base': 2, 'maximum_base': None},
        'polynomial_coefficients_b2_b_one': [8, 29, 38],
        'domain_modulus_at_n': '2**(2*n+4)',
        'bounded_controls': {'maximum_repetitions': 64, 'profiles': rows,
                             'numerical_base_limit': 4096, 'numerical_repetition_cap': 64},
        'coefficient_operator': [[-3, -4, 2], [1, -4, 2], [0, 0, 4]],
        'lucas_square_operator': [[0, 0, 1], [0, -4, 1], [16, -8, 1]],
        'common_characteristic_polynomial': [1, 3, -12, -64],
        'lucas_initial_values': [1, -3], 'lucas_recurrence': [1, -4],
        'real_slope_bounds': {'p': ['0 (strict)', '4/15'], 't': ['2/5', '2/3'],
                              'p_plus_next_p': ['1/5', '1/3']},
        'all_index_conclusions': {'each_finite_prefix_has_arbitrarily_large_legal_bases': True,
            'positive_integer_base_supporting_infinite_loop': False,
            'literal_affine_domain_graph_finite_on_root_cylinders': False,
            'new_global_rejecting_base_progression_proved': False,
            'improved_core_base_density_bound_claimed': False},
        'sources_and_artifacts_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
        'scope': 'One fixed carry prefix, with all finite base exceptions retained by exact lower bounds. Other carry paths and center acceptances remain outside this hierarchy.'}
    (ROOT/'results/dyadic_hierarchy.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'profiles': len(rows),
                      'first_residues': [r['domain']['residue'] for r in rows[:9]],
                      'all_index_conclusions': result['all_index_conclusions']}))


if __name__ == '__main__':
    main()
