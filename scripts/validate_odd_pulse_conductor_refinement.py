"""Exact controls for conductor absorption and valuation-filtered gap bounds.

The written analytic proof establishes the unbounded theorem. These integer
and rational controls verify its constants and selected arithmetic identities.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import factorial, gcd, lcm
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
REPORT = 'results/odd_pulse_conductor_refinement.json'
FACTORIZATIONS = (
    ((13, 1), (29, 1)),
    ((13, 2), (29, 1), (137, 1)),
    ((6661, 5),),
    ((12037, 3),),
    ((13, 4), (29, 2), (137, 2)),
)
LOCAL_ORDERS = {13: 12, 29: 28, 137: 68, 6661: 2220, 12037: 708}


def value_of(factors):
    value = 1
    for prime, exponent in factors:
        value *= prime**exponent
    return value


def conductor_controls():
    rows = []
    for factors in FACTORIZATIONS:
        modulus = value_of(factors)
        for exponents in product(*(range(a+1) for _, a in factors)):
            conductor = value_of(tuple((p, e) for (p, _), e in zip(factors, exponents)))
            if conductor == 1:
                continue
            missing = [p for (p, _), e in zip(factors, exponents) if not e]
            missing_product = value_of(tuple((p, 1) for p in missing))
            assert modulus % (conductor*missing_product) == 0
            assert 4**len(missing)*conductor <= conductor*missing_product <= modulus
            rows.append({'modulus': modulus, 'candidate_conductor': conductor,
                         'missing_primes': missing,
                         'squared_absorption_left': 4**len(missing)*conductor})
    return rows


def odd_part(value):
    while value % 2 == 0:
        value //= 2
    return value


def gap_bound(k):
    if k % 4:
        return 1
    numerator = 2**(2*odd_part(k))+1
    assert numerator % 5 == 0
    return numerator//5


def gap_controls():
    rows = []
    for factors in FACTORIZATIONS:
        modulus = value_of(factors)
        annihilator = lcm(*(LOCAL_ORDERS[p]*p**(a-1) for p, a in factors))
        assert annihilator % 8 == 4 and gcd(modulus, 15) == 1
        assert pow(2, annihilator//2, modulus) == modulus-1
        assert pow(2, annihilator, modulus) == 1
        # The order-two identity certifies local two-adic order valuation two.
        for k in range(1, 129):
            direct = gcd(pow(2, k, modulus)-1, modulus)
            expected = (1 if k % 4 else gcd(pow(2, 2*odd_part(k), modulus)+1, modulus))
            assert direct == expected <= gap_bound(k)
        rows.append({'modulus': modulus, 'order_valuation_certificate': annihilator,
                     'gap_lengths_checked': 128})
    assert gcd(2**8-1, 17) != gcd(2**2+1, 17)
    assert gcd(2**4-1, 5) > gap_bound(4)
    return rows


def gap_sums():
    terms = [{'k': k, 'odd_part': odd_part(k), 'gcd_upper_bound': gap_bound(k),
              'weighted_upper_bound': (28*k+21)*gap_bound(k)} for k in range(2, 44)]
    sums = {str(cutoff): sum(row['weighted_upper_bound'] for row in terms if row['k'] <= cutoff)
            for cutoff in (23, 43)}
    assert sums == {'23': 130970, '43': 56976822}
    return {'terms': terms, 'sums': sums}


def exact_constants(sums):
    exponential_lower = sum(Fraction(7, 10)**j/factorial(j) for j in range(5))
    assert exponential_lower > 2
    assert Fraction(1, 9)+Fraction(1, 10) < Fraction(1, 2)
    even_cutoff = 2**28
    even_formal = Fraction(8, 2**14)*Fraction(103, 5)*Fraction(108, 5)
    assert even_formal == Fraction(2781, 12800)
    even_margin = Fraction(1, 4)-even_formal-Fraction(1, 36)
    even_constant = 7+4*sums['23']+Fraction(25, 4)
    assert even_margin == Fraction(571, 115200) > Fraction(1, 256)
    assert even_constant == Fraction(2095573, 4) < 2**20
    assert even_margin*even_cutoff > even_constant

    long_cutoff = 2**52
    long_formal = Fraction(8*40*41, 2**26)
    assert long_formal < Fraction(1, 4096)
    memory_margin = Fraction(1, 64)-Fraction(1, 4096)-Fraction(1, 66)
    memory_constant = 7+4*sums['43']+Fraction(9, 64)
    assert memory_margin == Fraction(31, 135168)
    assert memory_constant == Fraction(14586066889, 64)
    assert memory_margin*long_cutoff > memory_constant
    density = Fraction(1, 256)-Fraction(265, 256*long_cutoff)-Fraction(1, 2**26)
    assert density > Fraction(1, 257)
    counting_margin = Fraction(1, 64*257)-Fraction(2*40*41, 2**26)
    assert counting_margin == Fraction(12851, 1077936128)
    assert counting_margin*long_cutoff > Fraction(3, 257)
    assert 4*257*2 == 2056
    return {
        'exp_7_over_10_five_term_lower': str(exponential_lower),
        'even_cutoff_power_of_two': 28, 'even_formal_coefficient': str(even_formal),
        'even_gap_cutoff': 23, 'even_survival_margin_coefficient': str(even_margin),
        'even_survival_margin_constant': str(even_constant),
        'long_cutoff_power_of_two': 52, 'long_formal_coefficient': str(long_formal),
        'long_memory_comparison_coefficient': str(memory_margin),
        'long_memory_comparison_constant': str(memory_constant),
        'long_gap_cutoff': 43, 'unit_density_lower_at_cutoff': str(density),
        'long_counting_margin_coefficient': str(counting_margin),
        'general_length_coefficient': 2056,
    }


def main():
    conductors = conductor_controls()
    gaps = gap_controls()
    masses = gap_sums()
    constants = exact_constants(masses['sums'])
    sources = (
        'scripts/validate_odd_pulse_conductor_refinement.py',
        'docs/odd-pulse-conductor-refinement.md',
        'docs/odd-pulse-character-bound.md', 'docs/odd-pulse-character-bound-review.md',
        'docs/odd-pulse-boundary-contact-constraints.md', 'docs/odd-pulse-boundary-contact-review.md',
        'docs/odd-pulse-long-orbit-extinction.md', 'docs/odd-pulse-long-orbit-review.md',
        'docs/odd-pulse-centered-root-criterion.md', 'docs/odd-pulse-lifted-memory.md',
        'docs/odd-pulse-memory.md', 'docs/odd-two-critical-reset.md',
    )
    report = {
        'status': 'conductor_absorption_and_lower_cutoffs_exact_controls_passed',
        'theorems': {
            'formal_memory': '8*sqrt(N)*(1+ln N)*(2+ln N)+3',
            'even_root_cutoff': 'N>=2^28',
            'either_root_cutoff_and_length': 'N>=2^52 and L>=N/16',
            'general_either_root_length': 'L>2056*sqrt(N)*(1+ln N)*(2+ln N)+12 at N>=2^52',
            'extinction_by': 'J-1',
        },
        'conductor_controls': conductors, 'local_order_gap_controls': gaps,
        'gap_mass_upper_bounds': masses, 'exact_constants': constants,
        'summary': {'conductor_absorption_cases': len(conductors),
                    'local_order_moduli': len(gaps),
                    'gcd_identity_controls': sum(row['gap_lengths_checked'] for row in gaps),
                    'negative_hypothesis_controls': 2, 'gap_mass_terms': len(masses['terms'])},
        'mathematical_proof_written': True,
        'all_previous_boundary_histories_allowed': True,
        'third_reset_and_fourth_avoiding_exclusion_under_hypotheses': True,
        'finite_controls_used_as_unbounded_proof': False,
        'floating_point_arithmetic_used': False,
        'all_smaller_even_root_moduli_checked': False,
        'all_short_odd_root_orbits_settled': False,
        'earlier_local_window_unreachability_asserted': False,
        'new_raw_scan_or_tail_replay_performed': False,
        'ordinary_lychrel_existence_asserted': False,
        'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
    }
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], **report['summary']}))


if __name__ == '__main__':
    main()
