"""Check exact constants and finite base lemmas for the new memory scope."""
from fractions import Fraction as F
from hashlib import sha256
from math import factorial, gcd
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/valuation_three_selective_checkpoint_verification.json'
BASELINE_SHA = 'cfaaf0cdcba8379a0cb61c042daca461ca140caa9c01930fa8e00b751b83a94f'
NOTE = 'docs/odd-valuation-three-formal-memory.md'
REPORT = 'results/odd_valuation_three_formal_memory.json'
WITNESS = 'results/odd_higher_valuation_entries_certificate.json.gz'
TERMINAL = 'results/odd_valuation_three_terminal_row_obstruction.json'
SOURCES = (
    BASELINE, NOTE, 'scripts/validate_odd_valuation_three_formal_memory.py',
    'scripts/validate_binary_guarded_returns.py',
    'docs/odd-valuation-three-local-windows.md',
    'docs/odd-valuation-three-memory-window.md',
    'docs/odd-valuation-three-exceptional-memory.md',
    'docs/odd-valuation-three-exceptional-memory-review.md',
    'results/odd_valuation_three_exceptional_memory.json',
    'results/odd_valuation_three_exceptional_memory_review.json',
    'docs/odd-pulse-root-arithmetic-cocycle.md',
    'docs/odd-pulse-critical-root-cocycle.md',
    'docs/odd-pulse-character-bound.md',
    'docs/odd-pulse-character-bound-review.md',
    'docs/odd-pulse-conductor-refinement.md',
    'docs/odd-higher-valuation-arithmetic-pulse-obstructions.md',
    'docs/odd-higher-valuation-arithmetic-pulse-obstructions-review.md',
    'docs/odd-valuation-three-terminal-row-obstruction.md',
    WITNESS, TERMINAL,
)


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def quarter_margins():
    rows = [('C', 0, 0, (0, 3), (1, 1)),
            ('D', 1, 1, (1, 3), (2, 3)),
            ('A', 0, 2, (2, 6), (3, 6)),
            ('B', 1, 3, (3, 8), (4, 6))]
    result = []
    for name, high_carry, digit, lower, upper in rows:
        low_margin = (4*lower[0]-4*digit, 4*lower[1]-9*digit)
        high_margin = (4*(digit+1)-4*upper[0], 9*(digit+1)-4*upper[1])
        assert digit % 2 == high_carry
        assert low_margin[0] == high_margin[0] == 0
        assert min(low_margin[1], high_margin[1]) > 0
        result.append({'class': name, 'high_carry': high_carry, 'base_four_digit': digit,
                       'coordinate_lower_m_constant': lower,
                       'coordinate_upper_m_constant': upper,
                       'lower_margin': low_margin, 'strict_upper_margin': high_margin})
    assert [r['strict_upper_margin'][1] for r in result] == [5, 6, 3, 12]
    return result


def cutoff():
    threshold, K = 2**36, 2000
    exponential_lower = sum(F(7, 10)**j/factorial(j) for j in range(5))
    assert exponential_lower > 2
    derivative_upper = -F(1, 2)+F(1, 19)+F(1, 20)
    assert derivative_upper < 0
    alpha = 8*F(131, 5)*F(136, 5)/2**18
    assert alpha == F(2227, 102400)
    weighted_sum = sum((1-F(k, K+1))*(28*k+20) for k in range(2, K+1))
    closed = F(14, 3)*K*K+F(58, 3)*K-48+F(48, K+1)
    assert weighted_sum == closed == F(37429276000, 2001)
    coefficient = F(1, 36)-alpha-F(4, K+1)
    constant = 7+4*closed+F(105, 36)
    margin = coefficient*threshold-constant
    assert coefficient == F(2477719, 614707200) > 0
    assert constant == F(199622831791, 2668)
    assert margin == F(121361770248241, 600300) > 0
    assert F(threshold-105, 36) > 1
    return {'threshold': threshold, 'K': K,
            **{name: str(value) for name, value in
               [('exponential_lower_at_7_over_10', exponential_lower),
                ('logarithmic_derivative_upper', derivative_upper),
                ('formal_coefficient_upper', alpha), ('weighted_gap_mass', closed),
                ('budget_difference_N_coefficient', coefficient),
                ('budget_difference_subtracted_constant', constant),
                ('strict_margin_at_threshold', margin)]}}


def balance_base():
    modulus, length = 7021, 348
    assert modulus == 7*17*59
    local_orders = [(7, 3), (17, 4), (59, 29)]
    for prime, period in local_orders:
        assert pow(4, period, prime) == 1
        assert all(pow(4, d, prime) != 1 for d in range(1, period) if period % d == 0)
    assert (4**3-1)//7 % 7 == 2
    assert all(gcd(a, b) == 1 for a, b in ((3, 4), (3, 29), (4, 29)))
    assert pow(4, length, modulus) == 1
    assert all(pow(4, length//prime, modulus) != 1 for prime in (2, 3, 29))
    orbit, current = [], (-3) % modulus
    for _ in range(length):
        orbit.append(current)
        current = 4*current % modulus
    assert len(set(orbit)) == length and current == orbit[0]
    assert sum(x % 2 for x in orbit) == length//2
    assert all(gcd(x, modulus) == 1 for x in orbit)
    assert orbit[1] == 7009 and orbit[175] == 6183
    assert orbit[1] % 2 == orbit[175] % 2 == 1
    assert pow(4, 174, modulus) == 1240 != modulus-1
    # These are local order controls, not enumeration of the lifted orbit.
    lifts = []
    for exponent in (1, 2, 5, 9):
        power = 7**exponent
        order = 3*7**(exponent-1)
        assert pow(4, order, power) == 1
        assert pow(4, order//3, power) != 1
        assert exponent == 1 or pow(4, order//7, power) != 1
        lifts.append({'modulus': power, 'order': order})
    return {'N': modulus, 'coset': '-3<4>', 'period': length,
            'canonical_orbit': orbit, 'odd_count': 174, 'even_count': 174,
            'local_orders': local_orders, 'seven_lifting_coefficient': 2,
            'selected_prime_power_order_controls': lifts,
            'half_period_negation_failure': {'indices': [1, 175],
                                             'coordinates': [7009, 6183]},
            'lifted_full_orbits_enumerated': False}


def odd_base_four_digits(value):
    count = 0
    while value:
        value, digit = divmod(value, 4)
        count += digit % 2
    return count


def saved_terminal_cocycle():
    data = json.loads(gzip.decompress((ROOT/WITNESS).read_bytes()))
    terminal = json.loads((ROOT/TERMINAL).read_text())['root_survivor']
    assert data['base'] == 3507 and data['critical_phase'] == 681
    assert data['pair_count'] == 696
    assert terminal['double_tail_exceptional_switches'] == [0]*13
    assert [r['relative_phase'] for r in terminal['double_tail_memory_timeline']] == list(range(2, 16))
    references = data['stationary_states']
    N, m, memory, records = 7021, 1753, 1, []
    for phase, archived in zip(range(2, 16), terminal['double_tail_memory_timeline']):
        state = references[(681+phase) % 696]
        c, d, e, f, pending = state
        r = pending+e-f
        w = r+2*m*(1-c)+6-4*c+d
        assert w == (-3*pow(-2, phase-2, N)) % N
        assert r == archived['reference_r'] and memory == archived['memory']
        q = (phase-2)//2
        quotient = (3*4**q)//N
        odd_count = odd_base_four_digits(quotient)
        if phase % 2 == 0:
            exact = -1+4*q-8*odd_count+2*d
            assert exact == memory
        else:
            previous_d = references[(680+phase) % 696][1]
            exact = 3-4*q+8*odd_count-6*previous_d
            assert exact == memory
        records.append({'relative_phase': phase, 'reference_first_carries': [c, d],
                        'reference_r': r, 'coordinate': w, 'formal_memory': memory,
                        'base_four_steps': q, 'digit_quotient': quotient,
                        'odd_digit_count': odd_count})
        if phase < 15:
            next_d = references[(682+phase) % 696][1]
            epsilon = 1-2*d if phase % 2 == 0 else c+next_d-1
            memory = -memory+2*epsilon
    assert records[-1]['reference_r'] == 1 and records[-1]['formal_memory'] == -13
    Q, remainder = divmod(12*4**6-5, N)
    assert remainder == 0 and Q == 7 and Q % 4 == 3
    assert -4*6+8*odd_base_four_digits((Q-3)//4)+3 == -13
    return {'boundaries': records, 'positive_odd_root_quotient_Q': Q,
            'historical_root_or_product_regenerated': False}


def main():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2281
    margins, rational = quarter_margins(), cutoff()
    balance, cocycle = balance_base(), saved_terminal_cocycle()
    assert preserve(baseline) == 2281
    report = {
        'status': 'valuation_three_formal_memory_exact_controls_verified',
        'separate_mathematical_review_recorded_at_creation': False,
        'scope': 'Actual valuation-three critical seed tail on an interior segment n=j-2<L.',
        'formal_bound': '8*sqrt(N)*(1+ln(N))*(2+ln(N))+3',
        'total_memory_budget': '|s_j|<(N-105)/36 for N>=2^36',
        'antipodality_required': False,
        'general_coset_zero_mean_assumed': False,
        'global_P1_extinction_asserted': False,
        'ordinary_lychrel_construction_asserted': False,
        'finite_controls_used_as_analytic_proof': False,
        'coordinate_quarter_margins': margins,
        'exact_rational_cutoff': rational,
        'non_antipodal_base_balance': balance,
        'saved_terminal_cocycle_control': cocycle,
        'summary': {'quarter_classes': len(margins),
                    'exact_base_coset_residues': len(balance['canonical_orbit']),
                    'selected_prime_power_order_controls': 4,
                    'saved_terminal_boundaries': len(cocycle['boundaries'])},
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_bindings': 2281,
        'source_sha256': {name: digest(name) for name in SOURCES},
    }
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], **report['summary']}))


if __name__ == '__main__':
    main()
