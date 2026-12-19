"""Small modular certificates for an infinite two-critical base family.

No stationary word is materialized. The unbounded argument is in
docs/odd-prime-power-families.md; these finite records check its arithmetic.
"""
from math import gcd


K_CONTROLS = tuple(range(1, 17)) + (25, 32, 64)
VALUATION_CONTROLS = tuple(range(1, 65)) + (128, 256)
LOCAL_DATA = ((13, 12, 1), (137, 68, 13))


def positive_integer(value):
    if type(value) is not int or value < 1:
        raise ValueError('a positive integer is required')


def lift_log(prime, initial_order, initial_exponent, k):
    """Lift (-2)^e=3/5 by solving one linear equation at each prime power."""
    positive_integer(k)
    if (prime, initial_order, initial_exponent) not in LOCAL_DATA:
        raise ValueError('one of the two proved local initial conditions is required')
    e, q, order = initial_exponent, prime, initial_order
    steps = []
    for level in range(1, k):
        modulus = q * prime
        coefficient = (pow(-2, order, modulus) - 1) // q
        ratio = 3 * pow(5, -1, modulus) * pow(pow(-2, e, modulus), -1, modulus) % modulus
        assert ratio % q == 1
        digit = ((ratio - 1) // q) * pow(coefficient, -1, prime) % prime
        steps.append({'level': level, 'coefficient': coefficient, 'digit': digit})
        e += digit * order
        q, order = modulus, order * prime
    return {'prime': prime, 'power': k, 'order': order, 'exponent': e, 'steps': steps}


def valuation_two(value):
    positive_integer(value)
    return (value & -value).bit_length() - 1


def family_member(k):
    positive_integer(k)
    local = [lift_log(p, order, e, k) for p, order, e in LOCAL_DATA]
    left, right = local
    common = gcd(left['order'], right['order'])
    assert common == 4
    correction = ((right['exponent']-left['exponent']) // common
                  * pow(left['order']//common, -1, right['order']//common)) % (right['order']//common)
    length = left['order'] * right['order'] // common
    exponent = (left['exponent'] + left['order'] * correction) % length
    modulus = 1781**k
    base = (modulus-7)//2
    a_phase = (exponent-1) % length
    nu = valuation_two(base+5)
    even_lengths = nu//2 + 1
    odd_lengths = (nu+1)//2
    minimum_even = (nu+1)**2 if nu == 1 else even_lengths**2 + odd_lengths**2
    return {'k': k, 'modulus': modulus, 'base': base, 'root_length': length,
            'local_logs': local, 'ratio_log': exponent,
            'critical_A_phase': a_phase, 'critical_D_phase': (a_phase+length//2) % length,
            'valuation': nu, 'intermediate_count': (nu+1)**2,
            'minimum_width_2L_count': minimum_even,
            'minimum_width_2L_plus_1_count': (nu+1)**2-minimum_even}


def valuation_class(nu):
    """Specify k modulo 2**nu without constructing 1781**k."""
    positive_integer(nu)
    exponent = 0
    # At entry exponent is the unique logarithm of -3 modulo 4.
    for power in range(3, nu+2):
        modulus = 1 << power
        if pow(1781, exponent, modulus) != (-3) % modulus:
            exponent += 1 << (power-3)
        assert pow(1781, exponent, modulus) == (-3) % modulus
    step = 1 << (nu-1)
    modulus = 1 << (nu+2)
    candidates = (exponent, exponent+step)
    residues = [pow(1781, k, modulus) for k in candidates]
    rejected = [k for k, residue in zip(candidates, residues) if residue != (-3) % modulus]
    assert len(rejected) == 1
    a = rejected[0]
    assert (pow(1781, a, modulus)+3) % modulus == 1 << (nu+1)
    return {'valuation': nu, 'exponent_residue': a, 'exponent_modulus': 1 << nu,
            'power_residue_mod_2_to_nu_plus_2': pow(1781, a, modulus),
            'positive_exponents_only': True}


def build():
    return {'schema': 'odd-prime-power-families-v1',
            'family': 'N=1781^k, b=(N-7)/2, integer k>=1',
            'root_length_formula': '204*1781^(k-1)',
            'exactly_two_critical_sites': True,
            'every_positive_valuation_has_infinitely_many_bases': True,
            'actual_two_map_realization_imported': True,
            'uniform_third_row_reset_asserted': False,
            'uniform_first_entry_upper_bound_asserted': False,
            'infinite_finite_center_orbit_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'large_root_words_materialized': False,
            'prime_data': [{'prime': p, 'order_mod_prime': order,
                            'order_power_mod_prime_square': pow(-2, order, p*p),
                            'ratio_log_mod_prime': e}
                           for p, order, e in LOCAL_DATA],
            'positivity_mod_137': {'two_power_68': pow(2, 68, 137),
                                 'minus_one_power_68': pow(-1, 68, 137),
                                 'five_power_68': pow(5, 68, 137)},
            'members': [family_member(k) for k in K_CONTROLS],
            'valuation_classes': [valuation_class(nu) for nu in VALUATION_CONTROLS]}
