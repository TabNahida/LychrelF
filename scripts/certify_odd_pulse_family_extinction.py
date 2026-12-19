"""Bind the infinite-family proof and check its exact arithmetic ingredients.

The all-exponent argument is in the accompanying proof, not an inference
from sampled powers. This checker does not enumerate large root words.
"""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
REPORT = 'results/odd_pulse_family_extinction.json'
ARITHMETIC_CONTROLS = 'results/odd_pulse_critical_root_cocycle.json'


def memory_bound(phase):
    assert type(phase) is int and phase >= 2
    return 2*phase-3+4*((phase-2)//3)


def check_arithmetic():
    # These finite identities are the premises of the imported lifting proof.
    assert 1781 == 13*137
    local = []
    for prime, order, logarithm, coefficient, factors in (
        (13, 12, 1, 3, (2, 3)), (137, 68, 13, 95, (2, 17))
    ):
        assert all(prime % d for d in range(2, int(prime**0.5)+1))
        assert pow(-2, order, prime) == 1
        assert all(pow(-2, order//q, prime) != 1 for q in factors)
        assert pow(-2, order, prime*prime) == 1+coefficient*prime
        assert pow(-2, logarithm, prime) == 3*pow(5, -1, prime) % prime
        assert logarithm % 4 == 1
        local.append({'prime': prime, 'order': order, 'logarithm': logarithm,
                      'lift_coefficient': coefficient, 'order_prime_factors': list(factors)})
    assert pow(2, 68, 137) == 1 and pow(5, 68, 137) == 136
    assert [pow(1781, k, 16) for k in range(4)] == [1, 5, 9, 13]

    # Coefficients are (coefficient of u, constant); u is any real >=1
    # for this inequality, so it certainly covers every allowed integer u.
    lower = (Fraction(1781, 4), Fraction(-33, 4))  # m-6
    upper = (Fraction(340), Fraction(-19))        # F(102u-4)
    difference = tuple(a-b for a, b in zip(lower, upper))
    assert difference == (Fraction(421, 4), Fraction(43, 4))
    assert difference[0] > 0 and sum(difference) == 116
    # P=102u makes (P-6)/3=34u-2 exactly for every integer u.
    assert 102 % 3 == 0 and 6 % 3 == 0
    assert (2*102+4*34, -2*4-3-4*2) == (340, -19)
    assert 102-4 >= 7 and (102-4)+1 == (102-2)-1

    controls = json.loads((ROOT/ARITHMETIC_CONTROLS).read_text())
    assert controls['status'] == 'bounded_critical_root_cocycle_controls_passed'
    rows = []
    for item in controls['controls']:
        base = item['base']
        half = (base-1)//2
        period = item['critical_half_period']
        phase = item['signed_root_visit']['phase']
        assert 7 <= phase <= period-4
        even = phase % 2 == 0
        whole_arc = even and memory_bound(period-4) < half-6
        actual_visit = even and memory_bound(phase) < half-6
        assert not whole_arc or actual_visit
        rows.append({'base': base, 'half_period': period, 'signed_root_phase': phase,
                     'even_visit': even, 'root_memory_upper_bound': memory_bound(phase),
                     'root_memory_required_lower_bound': half-6,
                     'whole_half_arc_criterion': whole_arc,
                     'visit_specific_criterion': actual_visit})
    first = next(row for row in rows if row['base'] == 887)
    assert first['whole_half_arc_criterion'] and first['signed_root_phase'] == 90
    assert first['root_memory_upper_bound'] == 293
    assert first['root_memory_required_lower_bound'] == 437
    return {
        'status': 'infinite_family_extinction_arithmetic_certified',
        'family': {'modulus': '1781^k', 'base': '(1781^k-7)/2',
                   'exponent_condition': 'integer k>=1 and k=1 modulo 4',
                   'composite_seed_factors': [13, 137],
                   'half_period': '102*1781^(k-1)', 'signed_root_parity': 'even'},
        'local_arithmetic': local,
        'unbounded_inequality': {
            'parameter': 'u=1781^(k-1)>=1', 'latest_visit': 'P-4',
            'all_history_memory_upper_bound': '340u-19',
            'required_root_memory_lower_bound': '(1781u-33)/4',
            'lower_minus_upper': '(421u+43)/4', 'minimum_margin': 116,
            'extinction_boundary_at_most': 'P-3=J-1'},
        'archived_arithmetic_controls': rows,
        'summary': {'archived_controls_checked': len(rows),
                    'whole_half_arc_criterion_passes': sum(r['whole_half_arc_criterion'] for r in rows),
                    'visit_specific_criterion_passes': sum(r['visit_specific_criterion'] for r in rows)},
        'family_uniform_tail_extinction_proved': True,
        'family_third_normalized_reset_proved': True,
        'family_fourth_avoiding_prefix_chain_excluded': True,
        'prior_exceptional_histories_allowed': True,
        'all_exponent_statement_is_finite_extrapolation': False,
        'new_raw_tail_replay_performed': False,
        'large_root_words_enumerated': False,
        'actual_root_to_seed_equality_required': False,
        'all_qualifying_odd_bases_extinction_proved': False,
        'unrestricted_all_width_entry_bound_proved': False,
        'arbitrary_auxiliary_termination_proved': False,
        'ordinary_lychrel_existence_proved': False,
        'proof_assistant_formalization': False,
    }


def main():
    result = check_arithmetic()
    sources = ('scripts/certify_odd_pulse_family_extinction.py',
               'docs/odd-pulse-family-extinction.md',
               'docs/odd-prime-power-families.md',
               'docs/odd-pulse-critical-root-cocycle.md',
               'docs/odd-pulse-root-window.md',
               'docs/odd-pulse-lifted-memory.md',
               'docs/odd-pulse-memory.md',
               'docs/odd-two-critical-reset.md', ARITHMETIC_CONTROLS)
    result['source_sha256'] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources}
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'family_uniform_extinction': True,
                      'minimum_margin': 116, **result['summary']}))


if __name__ == '__main__':
    main()
