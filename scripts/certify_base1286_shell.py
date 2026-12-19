"""Certify the full base-1286 shell from a seven-digit returning core.

The specific word proof covers every k>=1. Exact coefficients provide an
independent certificate with its own sufficient domain. All large integers
are generated locally from the stated digits, not parsed from user input.
"""

from fractions import Fraction
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)

from certify_extended_base_shells import digits, evaluate, numeric_reverse, reverse_width, value
from probe_outer_bases import arithmetic_criterion, scalar_criterion, verify_original_equations
from lychrelf.core import reverse_add
from lychrelf.polynomial_orbits import explore_polynomial_orbit


def portable_integers(data):
    """Keep the JSON readable under Python's default decimal conversion cap."""
    if isinstance(data, int) and abs(data) >= 10**4000:
        return str(data)
    if isinstance(data, dict):
        return {key: portable_integers(item) for key, item in data.items()}
    if isinstance(data, (list, tuple)):
        return [portable_integers(item) for item in data]
    return data


def main():
    base = 1286
    W = [322, 722, 20, 528, 20, 722, 322]
    ell, w = len(W), value(W, base)
    arithmetic = arithmetic_criterion(base)
    outer = scalar_criterion(base, retain_path=True)
    assert arithmetic['outer_shell_exists'] and outer['outer_shell_exists']
    a = outer['minimum_prefix_width']
    assert a == arithmetic['minimum_prefix_width'] == 1204
    u, v, p, t = verify_original_equations(base, outer['shortest_U_digits'])
    U, V, P, Q = (digits(n, base, width) for n, width in
                  ((u, a), (v, a-1), (p, a), (t, a)))

    z = w+base*reverse_width(w, base, ell)+base-1-base**ell
    assert 0 <= z < base**(ell+1)
    f = z+1+reverse_width(z, base, ell+1)
    assert 0 <= f < base**(ell+1)
    y = f+base*reverse_width(f, base, ell+1)+base-1-base**(ell+1)
    assert 0 <= y < base**(ell+2)
    g = y+1+reverse_width(y, base, ell+2)
    assert 0 <= g < base**(ell+2)
    assert g == (base-1)*base**(ell+1)+base*w
    Z, F, Y, G = (digits(n, base, width) for n, width in
                  ((z, ell+1), (f, ell+1), (y, ell+2), (g, ell+2)))
    assert G == [base-1]+W+[0]

    def phases(k):
        return [U+[base-1]*k+W+[0]*k+V,
                P+[0]*(k-1)+Z+[base-1]*(k-1)+Q,
                U+[base-1]*k+F+[0]*k+V,
                P+[0]*(k-1)+Y+[base-1]*(k-1)+Q,
                U+[base-1]*(k+1)+W+[0]*(k+1)+V]

    endpoints = [(U[0], V[-1]), (P[0], Q[-1])]
    assert endpoints == [(1, base-3), (base-1, base-2)]
    checks = 0
    for k in (1, 2, 3, 7, 25):
        words = phases(k)
        for before, after in zip(words, words[1:]):
            number = value(before, base)
            reversal = numeric_reverse(number, base)
            assert number != reversal and number+reversal == value(after, base)
            checks += 1

    c, large = base**(a-1), base**a
    coefficients = [((u+1)*base**ell*c, (w-base**ell)*c, v),
                    (p*base**ell*c, (z+1)*c, t-large),
                    ((u+1)*base**(ell+1)*c, (f-base**(ell+1))*c, v),
                    (p*base**(ell+1)*c, (y+1)*c, t-large)]
    certificate = explore_polynomial_orbit(base, coefficients[0], max_steps=4, min_k=1)
    assert certificate['status'] == 'verified_polynomial_family'
    assert certificate['cycle'] == {'start_step': 0, 'return_step': 4,
                                    'period': 4, 'parameter_growth': 1}
    assert certificate['parameter_origin_shift'] == 0
    assert [tuple(map(Fraction, phase['coefficients'])) for phase in certificate['phases']] == coefficients
    polynomial_checks = 0
    for offset in (0, 1):
        k = certificate['minimum_original_parameter']+offset
        words = phases(k)
        for i, phase in enumerate(certificate['phases']):
            number, reversal = value(words[i], base), numeric_reverse(value(words[i], base), base)
            assert number == evaluate(phase['coefficients'], base**k)
            assert reversal == evaluate(phase['reverse_coefficients'], base**k)
            assert number != reversal
            assert number+reversal == evaluate(phase['successor_coefficients'], base**k)
            assert number+reversal == value(words[i+1], base)
            polynomial_checks += 1

    seed = phases(1)[0]
    for before, after in zip(phases(1), phases(1)[1:]):
        assert list(reverse_add(before[::-1], base).result) == after[::-1]
    report = {
        'status': 'base1286_four_phase_family_certified', 'base': base,
        'proof_document': 'docs/base1286-shell-family.md', 'novelty_claimed': False,
        'large_integer_encoding': 'Integers with more than 4000 decimal digits are stored as decimal strings.',
        'core_source': 'Symbolic carry elimination at bounded core width with no base cutoff.',
        'outer_arithmetic_certificate': arithmetic, 'outer_scalar_certificate': outer,
        'outer_prefix_width': a, 'core_width': ell,
        'outer_digits_most_first': dict(zip(('U', 'V', 'P', 'Q'), (U, V, P, Q))),
        'outer_values': dict(zip(('u', 'v', 'p', 't'), map(str, (u, v, p, t)))),
        'outer_original_equations_verified': True,
        'central_digits_most_first': dict(zip(('W', 'Z', 'F_W', 'Y', 'final_core'), (W, Z, F, Y, G))),
        'core_equations_and_all_width_constraints_verified': True,
        'nonpalindrome_endpoint_pairs': {'even_phases': list(endpoints[0]), 'odd_phases': list(endpoints[1])},
        'minimum_shell_parameter_from_word_proof': 1,
        'phase_words_at_k_1': phases(1),
        'seed_k_1': {'digits_most_first': seed, 'digit_count': len(seed), 'decimal_value': str(value(seed, base))},
        'exact_phase_coefficients': [[str(n) for n in phase] for phase in coefficients],
        'polynomial_certificate': certificate,
        'ordinary_digit_transitions_checked': checks,
        'direct_scalar_checked_parameters': [1, 2, 3, 7, 25],
        'additional_polynomial_phase_checks': polynomial_checks,
        'independent_digit_array_transitions_checked': 4,
        'scope': 'Every integer k>=1 in the specified base1286 shell family; no decimal-base or minimal-seed claim.',
    }
    output = ROOT/'results/base1286_shell_family.json'
    output.write_text(json.dumps(portable_integers(report), indent=2)+'\n', encoding='utf-8')
    print(json.dumps({'base': base, 'outer_width': a, 'core_width': ell,
                      'seed_digits': len(seed), 'polynomial_minimum_k': certificate['minimum_original_parameter'],
                      'ordinary_digit_transitions_checked': checks,
                      'additional_polynomial_phase_checks': polynomial_checks,
                      'central_digits': report['central_digits_most_first']}))


if __name__ == '__main__':
    main()
