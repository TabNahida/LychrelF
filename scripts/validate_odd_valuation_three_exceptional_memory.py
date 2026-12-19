"""Check the changed prefix and exact exceptional-history identities."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import comb, gcd
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_single_critical_depth import (
    plus, times, minus, intersect, union_intervals, raw_columns,
)

BASELINE = 'results/higher_valuation_checkpoint_verification.json'
BASELINE_SHA = '75d9c9640863a8f67698bb08850a07855022e2c99a33ef1bc613dc810dc3a6e7'
NOTE = 'docs/odd-valuation-three-exceptional-memory.md'
REPORT = 'results/odd_valuation_three_exceptional_memory.json'
WITNESS = 'results/odd_higher_valuation_entries_certificate.json.gz'
WITNESS_SHA = '795496f50b071761395c47a1781b02f4f6e9b248f8e88df31a951e97d12dbb7b'
WITNESS_VALIDATION = 'results/odd_higher_valuation_entries_validation.json'
SOURCES = (
    BASELINE, NOTE, 'scripts/validate_odd_valuation_three_exceptional_memory.py',
    'scripts/validate_odd_single_critical_depth.py',
    'scripts/validate_binary_guarded_returns.py',
    'docs/odd-valuation-three-local-windows.md',
    'docs/odd-valuation-three-memory-window.md',
    'results/odd_valuation_three_local_windows_validation.json',
    'docs/odd-pulse-lifted-memory.md',
    'docs/odd-pulse-critical-root-cocycle.md',
    'docs/odd-pulse-boundary-contact-constraints.md',
    'docs/odd-pulse-adaptive-memory-bound.md',
    'docs/odd-pulse-adaptive-memory-half-character.md',
    WITNESS, WITNESS_VALIDATION,
)


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def normalize(state):
    a, d, e, f, pending = state
    return (a, d, e, plus(pending, (0, e-f)))


def prefix():
    """Use independent digit sum/difference inversion on t>=3."""
    base, m, domain = (16, 3), (8, 1), (3, None)
    layer = {(0, 0, e, f, (4, -e+f)): [domain]
             for e, f in product((0, 1), repeat=2)}
    expected = [
        {(0, 0, e, (4, 0)) for e in (0, 1)},
        {(0, 1, e, (4, 3)) for e in (0, 1)},
        {(1, d, e, ((12, -6) if d == 0 else (4, -7)))
         for d, e in product((0, 1), repeat=2)},
    ]
    alphabets = [((0, 2), (8, 3)), ((8, -4), (16, -3))]
    layers, edges = [], []
    for phase in range(2, 5):
        assert set(map(normalize, layer)) == expected[phase-2]
        assert len(layer) == (4, 4, 8)[phase-2]
        for state, domains in layer.items():
            assert domains == [domain]
            rho = normalize(state)[-1]
            assert intersect(domain, [minus(rho, (0, 1)),
                                     minus(plus(times(m, 2), (0, -1)), rho)]) == domain
        layers.append({'phase': phase,
                       'raw_rows': [{'state': state, 'domains': domains}
                                    for state, domains in sorted(layer.items())],
                       'normalized_rows': sorted(set(map(normalize, layer)))})
        if phase == 4:
            break
        following = {}
        for source, domains in sorted(layer.items()):
            for interval in domains:
                for y in alphabets[phase-2]:
                    for x, target, allowed in raw_columns(base, source, y, interval):
                        switch = target[2]-source[3]
                        assert switch == 0 and allowed == domain
                        edges.append({'phase': phase, 'source': source, 'output': y,
                                      'input': x, 'target': target, 'domain': allowed,
                                      'switch': switch})
                        following.setdefault(target, []).append(allowed)
        layer = {state: union_intervals(domains) for state, domains in following.items()}
    assert len(edges) == 24
    return {'parameter': 'm=8*t+1, integer t>=3', 'layers': layers, 'edges': edges}


def potential():
    values = ({('N', 0): 0, ('N', 1): 1, ('P', 1): 2, ('M', 0): -3},
              {('N', 0): 1, ('N', 1): 0, ('P', 1): -3, ('M', 0): 2})
    transitions = [(('N', e), ('N', E), 0) for e, E in product((0, 1), repeat=2)]
    transitions += [(('N', 1), ('P', 1), 1), (('N', 0), ('M', 0), -1),
                    (('P', 1), ('N', 0), 0), (('M', 0), ('N', 1), 0)]
    records = []
    for parity, (source, target, switch) in product((0, 1), transitions):
        delta = (-1)**(parity+1)*switch
        margin = values[1-parity][target]-values[parity][source]-(3*delta-1)
        assert margin >= 0
        records.append({'parity': parity, 'source': source, 'target': target,
                        'switch': switch, 'delta': delta, 'inequality_margin': margin})
    complement = lambda state: ({'N': 'N', 'P': 'M', 'M': 'P'}[state[0]], 1-state[1])
    assert all((complement(a), complement(b), -z) in transitions for a, b, z in transitions)
    return records


def recurrence():
    """Compare affine polynomials in m, retaining all Boolean choices."""
    records = []
    for parity, c, d, D, beta, z in product((0, 1), (0, 1), (0, 1),
                                         (0, 1), (0, 1), (-1, 0, 1)):
        # The r terms cancel between C and w. The source rho also cancels.
        coordinate_offset = (2*(1-c), 6-4*c+d)
        if parity == 0:
            output_without_r = (3-d+beta, 1-c-D)
            delta = 1-2*c+13*d-4*D-9*beta
            multiple = 5-2*c-d+beta+2*z
            assert abs(delta) <= 14
        else:
            output_without_r = (1+3*d+beta, -1+2*d)
            delta = 11+2*c-15*d-9*beta
            multiple = 3-2*c+3*d+beta+2*z
            assert abs(delta) <= 13
        difference = plus(times(plus(output_without_r, coordinate_offset), 4),
                          (8*z, 18-delta+18*z))
        assert difference == times((4, 9), multiple)
        records.append({'parity': parity, 'c_d_D_beta_z': [c, d, D, beta, z],
                        'delta': delta, 'difference_N_multiple': multiple})
    # With u=2^k and sigma=(-1)^k, the geometric coefficient is
    # 4*sigma*(u-1). Its recurrence and next closed form agree identically.
    coefficient = (4, -4)  # u coefficient, constant, after dividing by sigma.
    recurrence_next = plus(times(coefficient, -1), (-4, 0))
    asserted_next = (-8, 4)
    assert recurrence_next == asserted_next
    return records


def poly_add(a, b):
    return tuple((a[i] if i < len(a) else F(0))+(b[i] if i < len(b) else F(0))
                 for i in range(max(len(a), len(b))))


def poly_scale(a, scalar):
    return tuple(scalar*x for x in a)


def poly_mul(a, b):
    result = [F(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    return tuple(result)


def shift_minus_one(a):
    return tuple(sum(a[j]*comb(j, i)*(-1)**(j-i) for j in range(i, len(a)))
                 for i in range(len(a)))


def gap_polynomials():
    V, T = tuple(map(F, (-48, 34, 14))), (F(-48), F(44, 3), F(24), F(28, 3))
    W_polynomial = (F(-48), F(58, 3), F(14, 3))
    assert sum(V) == sum(T) == 0
    assert poly_add(V, poly_scale(shift_minus_one(V), -1)) == (F(20), F(28), F(0))
    assert poly_add(T, poly_scale(shift_minus_one(T), -1)) == (F(0), F(20), F(28), F(0))
    W_numerator = poly_add(poly_mul((F(1), F(1)), V), poly_scale(T, -1))
    assert W_numerator == poly_add(poly_mul((F(1), F(1)), W_polynomial), (F(48),))
    return {name: list(map(str, polynomial)) for name, polynomial in
            [('V_coefficients_low_to_high', V), ('T_coefficients_low_to_high', T),
             ('W_times_K_plus_one_coefficients_low_to_high', W_numerator)]}


def jacobi(a, modulus):
    assert modulus > 0 and modulus % 2
    a, answer = a % modulus, 1
    while a:
        while a % 2 == 0:
            a //= 2
            if modulus % 8 in (3, 5):
                answer = -answer
        a, modulus = modulus, a
        if a % 4 == modulus % 4 == 3:
            answer = -answer
        a %= modulus
    return answer if modulus == 1 else 0


def order(a, modulus):
    assert gcd(a, modulus) == 1
    value = a % modulus
    for k in range(1, modulus+1):
        if value == 1:
            return k
        value = value*a % modulus
    raise AssertionError('Unit order exceeds the modulus.')


def congruence_controls():
    records, complete_return = [], []
    for modulus in (109, 205, 301, 397, 7021):
        assert modulus % 32 == 13
        L = order(-2, modulus)
        assert order(2, modulus) == L and L % 2 == 0
        assert jacobi(2, modulus) == jacobi(-2, modulus) == -1
        units = [w for w in range(1, modulus) if gcd(w, modulus) == 1]
        for k in sorted({2, 3, 5, min(12, L-1)}):
            assert k < L
            coefficient = 4*(pow(2, k, modulus)-1) % modulus
            divisor = gcd(coefficient, modulus)
            bound = 14*k+10
            admissible = {a % modulus for a in range(-bound, bound+1) if a != 0}
            count = sum(coefficient*w % modulus in admissible for w in units)
            capacity = 2*divisor*(bound//divisor)
            assert divisor < modulus and count <= capacity <= 28*k+20
            assert all(coefficient*w % modulus != 0 for w in units)
            records.append({'N': modulus, 'L': L, 'k': k, 'gcd': divisor,
                            'unit_start_count': count, 'divisibility_capacity': capacity,
                            'uniform_capacity': 28*k+20})
        assert pow(2, L, modulus) == 1
        assert all(4*(pow(2, L, modulus)-1)*w % modulus == 0 for w in units)
        complete_return.append({'N': modulus, 'k': L,
                                'A_zero_is_legal_for_all_units': True,
                                'unit_count': len(units)})
    return records, complete_return


def frozen_witness():
    assert digest(WITNESS) == WITNESS_SHA
    certificate = json.loads(gzip.decompress((ROOT/WITNESS).read_bytes()))
    validation = json.loads((ROOT/WITNESS_VALIDATION).read_text())
    assert validation['certificate'] == WITNESS
    assert validation['certificate_sha256'] == WITNESS_SHA
    fields = ('base', 'pair_count', 'critical_count', 'valuation_b_plus_5',
              'critical_phase', 'witness_initial_width', 'witness_first_entry_time')
    expected = (3507, 696, 1, 3, 681, 1393, 4)
    for key, value in zip(fields, expected):
        assert certificate[key] == validation[key] == value
    assert certificate['fourth_avoiding_prefix_language_nonempty'] is True
    assert certificate['literal_witness']['prefix_flags'] == [False]*4+[True]
    prefixes = certificate['literal_witness']['source_to_target_prefixes']
    stationary = certificate['stationary_word']
    assert len(prefixes) == 5 and all(len(p) == 696 for p in prefixes)
    assert prefixes[-1] == stationary
    differences = [(i, a-b) for i, (a, b) in enumerate(zip(prefixes[-2], stationary)) if a != b]
    assert differences == [(680, -1753), (681, -1753)]
    assert certificate['stationary_states'][681][:2] == [0, 0]
    return {**dict(zip(fields, expected)),
            'prefix_flags': certificate['literal_witness']['prefix_flags'],
            'penultimate_P1_differences_from_stationary': differences,
            'historical_whole_root_replay_performed': False,
            'complete_triple_predecessor_of_P1_exists': True}


def main():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2269
    initial = prefix()
    potentials, recurrences, polynomials = potential(), recurrence(), gap_polynomials()
    controls, negative_controls = congruence_controls()
    witness = frozen_witness()
    assert preserve(baseline) == 2269
    report = {
        'status': 'valuation_three_exceptional_memory_exact_identities_verified',
        'separate_mathematical_review_recorded_at_creation': False,
        'scope': 'Actual exact one-row tail from phase two through an interior reference segment.',
        'arithmetic_scope': 'Stationary critical unit orbit, N=13 mod 32, n=j-2<L=ord_N(-2).',
        'signed_correction_bound': '|Z_j|<=floor((j-2)/3)',
        'all_history_memory_bound': '|s_j|<=2j-3+4*floor((j-2)/3)',
        'weighted_gap_bound': 'E<=1+W_K+n/(K+1), W_K=14*K^2/3+58*K/3-48+48/(K+1)',
        'uniform_correction_order': 'O(n^(2/3))',
        'universal_P1_double_or_triple_extinction_asserted': False,
        'formal_memory_sublinear_bound_asserted': False,
        'ordinary_lychrel_construction_asserted': False,
        'finite_controls_used_as_unbounded_proof': False,
        'complete_affine_prefix': initial,
        'signed_potential_inequalities': potentials,
        'centered_recurrence_identities': recurrences,
        'gap_polynomial_identities': polynomials,
        'selected_unit_congruence_controls': controls,
        'complete_return_negative_controls': negative_controls,
        'frozen_obstruction': witness,
        'summary': {'affine_prefix_layers': 3, 'affine_prefix_raw_rows': 16,
                    'affine_prefix_edges': len(initial['edges']),
                    'potential_inequalities': len(potentials),
                    'centered_recurrence_identities': len(recurrences),
                    'unit_congruence_controls': len(controls),
                    'complete_return_negative_controls': len(negative_controls)},
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_bindings': 2269,
        'source_sha256': {name: digest(name) for name in SOURCES},
    }
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], **report['summary']}))


if __name__ == '__main__':
    main()
