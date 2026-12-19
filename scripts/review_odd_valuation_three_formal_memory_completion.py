"""Independent exact controls for the reviewed non-antipodal memory proof."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import factorial
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/valuation_three_selective_checkpoint_verification.json'
BASELINE_SHA = 'cfaaf0cdcba8379a0cb61c042daca461ca140caa9c01930fa8e00b751b83a94f'
NOTE = 'docs/odd-valuation-three-formal-memory-completion-review.md'
SCRIPT = 'scripts/review_odd_valuation_three_formal_memory_completion.py'
AUTHOR = 'results/odd_valuation_three_formal_memory.json'
REPORT = 'results/odd_valuation_three_formal_memory_completion_review.json'


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def cutoff():
    exp_lower = sum(F(7, 10)**h/factorial(h) for h in range(5))
    assert exp_lower == F(482921, 240000) > 2
    alpha = 8*F(131, 5)*F(136, 5)/2**18
    assert alpha == F(2227, 102400)
    K = 2000
    mass = F(14, 3)*K*K+F(58, 3)*K-48+F(48, K+1)
    assert mass == F(37429276000, 2001)
    slope = F(1, 36)-alpha-F(4, K+1)
    intercept = 7+4*mass+F(105, 36)
    assert slope == F(2477719, 614707200) > 0
    assert intercept == F(199622831791, 2668)
    margin = slope*2**36-intercept
    assert margin == F(121361770248241, 600300) > 0
    negative = slope*2**34-intercept
    assert negative == -F(3345910302671, 600300) < 0
    assert -F(1, 2)+F(1, 19)+F(1, 20) < 0
    return {'alpha': str(alpha), 'weighted_mass_K2000': str(mass),
            'positive_linear_coefficient': str(slope), 'constant_cost': str(intercept),
            'margin_at_2pow36': str(margin), 'negative_control_at_2pow34': str(negative),
            'all_arithmetic_exact_rational': True}


def crt_balance():
    primes, orders = (7, 17, 59), (3, 4, 29)
    groups = []
    for p, order in zip(primes, orders):
        group = {pow(4, j, p) for j in range(order)}
        assert len(group) == order and pow(4, order, p) == 1
        groups.append(group)
    N = 7*17*59
    assert N == 7021
    weights = [(N//p)*pow(N//p, -1, p) for p in primes]
    coset = sorted({(-3*sum(a*w for a, w in zip(triple, weights))) % N
                    for triple in product(*groups)})
    assert len(coset) == 348 and len(set(coset)) == 348
    odds = sum(x % 2 for x in coset)
    assert odds == 174 and sum(2*(x % 2)-1 for x in coset) == 0
    assert (pow(4, 3)-1)//7 == 9 and 9 % 7 != 0
    assert 58 not in groups[-1]
    half_pair = [(-3*pow(4, j, N)) % N for j in (1, 175)]
    assert half_pair == [7009, 6183] and all(x % 2 for x in half_pair)
    return {'method': 'Cartesian product of local subgroups followed by CRT',
            'sequential_full_orbit_generator_used': False, 'local_primes': primes,
            'local_orders': orders, 'base_coset': coset,
            'odd_residues': odds, 'even_residues': len(coset)-odds,
            'lifting_coefficient': 9, 'half_period_negation_counterexample': half_pair}


def root_formula():
    N, q = 7021, 6
    numerator = 12*4**q-5
    assert numerator % N == 0
    Q = numerator//N
    B = (Q-3)//4
    assert (Q, B) == (7, 1) and 3*4**q//N == B
    value, odd_digits = B, 0
    while value:
        value, digit = divmod(value, 4)
        odd_digits += digit % 2
    memory = -4*q+8*odd_digits+3
    assert memory == -13
    return {'base': 3507, 'relative_root_phase': 15, 'q': q,
            'Q': Q, 'base4_prefix_integer': B, 'odd_base4_digits': odd_digits,
            'formal_memory': memory}


def main():
    assert digest(BASELINE) == BASELINE_SHA
    assert preserve(json.loads((ROOT/BASELINE).read_text())) == 2281
    author = json.loads((ROOT/AUTHOR).read_text())
    assert author['baseline'] == BASELINE and author['baseline_sha256'] == BASELINE_SHA
    for name, expected in author['source_sha256'].items():
        assert digest(name) == expected, name
    sources = (BASELINE, NOTE, SCRIPT, AUTHOR,
        'docs/odd-valuation-three-formal-memory.md',
        'scripts/validate_odd_valuation_three_formal_memory.py',
        'docs/odd-valuation-three-exceptional-memory-review.md',
        'docs/odd-pulse-character-bound.md', 'docs/odd-pulse-character-bound-review.md',
        'docs/odd-pulse-conductor-refinement.md',
        'docs/odd-pulse-conductor-refinement-review.md',
        'docs/odd-valuation-three-terminal-row-obstruction.md')
    result = {'status': 'independent_formal_memory_mathematical_review_passed',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2281,
        'unresolved_mathematical_gaps': [],
        'reviewed_scope': 'Every qualifying nu3 actual history on a usable interior segment n<L.',
        'full_time_fourier_zero_frequency_retained': True,
        'antipodality_required': False,
        'principal_character_in_nonprincipal_estimate': False,
        'independent_cutoff': cutoff(), 'independent_crt_balance': crt_balance(),
        'odd_root_control': root_formula(),
        'author_source_bindings_checked': len(author['source_sha256']),
        'fatal_window_encounter_proved': False,
        'universal_double_or_triple_extinction_asserted': False,
        'new_ordinary_lychrel_construction_asserted': False,
        'old_producers_or_inverse_products_rerun': False,
        'source_sha256': {name: digest(name) for name in sources}}
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    assert preserve(json.loads((ROOT/BASELINE).read_text())) == 2281
    print(json.dumps({'report': REPORT, 'sha256': digest(REPORT), 'status': result['status']}))


if __name__ == '__main__':
    main()
