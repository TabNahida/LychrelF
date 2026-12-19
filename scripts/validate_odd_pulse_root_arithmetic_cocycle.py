"""Independent finite controls for the written root-arithmetic cocycle.

Raw tails are necessary-lift controls, not an extension of the exact scalar
existence quotient past an ordinary boundary. No uniform endpoint or
extinction conclusion is inferred from these controls.
"""
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import odd_states
from scripts.validate_odd_single_critical_depth import integer_columns

REPORT = 'results/odd_pulse_root_arithmetic_cocycle.json'


def decode(base, w):
    m = base//2
    if 1 <= w <= m+1:
        return 1, 0, w-2
    if m+3 <= w <= 2*m+3:
        return 1, 1, w-3
    if 2*m+6 <= w <= 3*m+6:
        return 0, 0, w-2*m-6
    if 3*m+8 <= w <= 4*m+8:
        return 0, 1, w-2*m-7
    raise AssertionError('reference left the four ordinary classes')


def ordinary_digit_controls():
    count = 0
    for base in range(3, 102, 2):
        modulus = 2*base+7
        for coordinate, (kind, row) in odd_states(base).items():
            if kind not in ('A', 'B', 'C', 'D'):
                continue
            assert row[1] == (4*coordinate//modulus) % 2
            assert decode(base, coordinate) == (row[0], row[1], row[4]+row[2]-row[3])
            count += 1
    return {'base_interval': [3, 101], 'odd_bases': 50, 'ordinary_states': count}


def multiplicative_orbit(multiplier, modulus, start=1):
    result, current = [], start
    while not result or current != start:
        result.append(current)
        current = multiplier*current % modulus
        assert len(result) <= modulus
    return result


def antipodal_controls():
    records = []
    for modulus in range(21, 1030, 16):
        if gcd(modulus, 3) != 1:
            continue
        K = multiplicative_orbit(4, modulus)
        if modulus-1 not in K:
            continue
        period = len(K)
        assert period % 4 == 2 and K[period//2] == modulus-1
        orbit = multiplicative_orbit(4, modulus, 3)
        digits = [4*w//modulus for w in orbit]
        assert all(digits[(j+period//2) % period] == 3-value for j, value in enumerate(digits))
        signed = [2*(value % 2)-1 for value in digits]
        assert sum(signed) == 0 and sum(signed[:period//2]) % 2 == 1
        record = {'modulus': modulus, 'period': period,
                  'half_signed_digit_sum': sum(signed[:period//2])}
        if gcd(modulus, 5) == 1:
            H = set(multiplicative_orbit(-2, modulus))
            small_numerators = [value for value in (5, 10) if value % modulus in orbit]
            membership = 3*pow(5, -1, modulus) % modulus in H
            assert membership == bool(small_numerators) and len(small_numerators) <= 1
            record.update({'critical_root_ratio_in_H': membership,
                           'small_numerator_in_K_orbit_of_three': small_numerators})
        records.append(record)
    return records


def raw_lift_control(base, expected_stop, expected_exception, expected_ordinary):
    m, modulus = base//2, 2*base+7
    w, s, phase = modulus-3, 1, 2
    frontier = {(1, 0, e, f, (m-1)//2-e+f) for e, f in product((0, 1), repeat=2)}
    layers, ordinary, exceptional, landmark_edges = [], [], [], 0
    even_memory = None
    while True:
        c, d, r = decode(base, w)
        values = {row[4]+row[2]-row[3] for row in frontier}
        sigmas = {(2*rho-2*r-s)//m for rho in values}
        assert all((2*rho-2*r-s) % m == 0 and ((2*rho-2*r-s)//m) % 2 == 1 for rho in values)
        assert abs(s) <= 2*phase-3
        if phase % 2 == 0:
            u = s-2*d
            if even_memory is not None:
                old_u, old_d = even_memory
                assert u-old_u == 4*(2*old_d-1)
            even_memory = u, d
        if values & {0, 2*m}:
            ordinary.append(phase)
        layers.append({'phase': phase, 'reference_coordinate': w,
                       'reference': [c, d, r], 'memory': s,
                       'normalized_values': sorted(values), 'odd_coefficients': sorted(sigmas),
                       'raw_rows': len(frontier),
                       'raw_sha256': sha256(json.dumps(sorted(frontier), separators=(',', ':')).encode()).hexdigest()})
        if not frontier:
            break
        next_w = -2*w % modulus
        Cref, Dref, next_r = decode(base, next_w)
        assert Cref == d and 1 <= r < 2*m and 1 <= next_r < 2*m
        inner_a, inner_d = (c, 1-d) if phase % 2 == 0 else (1-c, d)
        inner_D = (next_r-inner_a) % 2
        C = (next_r-inner_a-inner_D)//2+base*inner_d
        epsilon = 1-2*d if phase % 2 == 0 else c+Dref-1
        s_zero = -s+2*epsilon
        candidates = set()
        switched = set()
        for source in frontier:
            for output in (C, C+m):
                for _, target in integer_columns(base, source, output):
                    rho = target[4]+target[2]-target[3]
                    z = target[2]-source[3]
                    alpha = rho-(base+1)*z
                    numerator = 2*alpha-2*next_r-s_zero
                    assert numerator % m == 0 and (numerator//m) % 2 == 1
                    sigma = numerator//m
                    landmark = 8*alpha-4*s_zero+9*sigma+4*Cref+8*Dref+12
                    assert (8*next_w-landmark) % modulus == 0
                    if z:
                        assert (z, rho, alpha) in ((1, base, -1), (-1, -1, base))
                        switched.add(rho)
                        landmark_edges += 1
                    else:
                        assert 0 <= rho <= 2*m
                    candidates.add(target)
        if switched:
            exceptional.append({'phase': phase+1, 'target_values': sorted(switched),
                                'switch_free_memory': s_zero})
            phase += 1
            break
        frontier, s, w, phase = candidates, s_zero, next_w, phase+1
        integer_columns.cache_clear()
        assert phase <= expected_stop
    integer_columns.cache_clear()
    assert phase == expected_stop and bool(exceptional) == expected_exception
    assert ordinary == expected_ordinary
    return {'base': base, 'stop_phase': phase, 'ordinary_boundary_phases': ordinary,
            'exceptional_contacts': exceptional, 'first_exception_landmark_raw_edges': landmark_edges,
            'layers': layers, 'raw_lift_is_an_existence_equivalence_asserted': False}


def main():
    digit_controls = ordinary_digit_controls()
    antipodal = antipodal_controls()
    tails = [raw_lift_control(6340991, 31, False, [28]),
             raw_lift_control(55, 6, True, [])]
    files = ('scripts/validate_odd_pulse_root_arithmetic_cocycle.py',
             'docs/odd-pulse-root-arithmetic-cocycle.md',
             'docs/odd-pulse-root-orbit-obstruction.md',
             'lychrelf/auxiliary_stationary_rays.py',
             'scripts/validate_odd_single_critical_depth.py',
             'docs/odd-pulse-memory.md')
    result = {'status': 'bounded_raw_and_arithmetic_cocycle_controls_passed',
              'ordinary_digit_controls': digit_controls, 'antipodal_controls': antipodal,
              'raw_tail_controls': tails,
              'necessary_lift_continues_through_ordinary_boundaries': True,
              'exact_scalar_existence_after_boundary_asserted': False,
              'uniform_endpoint_exclusion_asserted': False,
              'uniform_extinction_asserted': False,
              'ordinary_lychrel_existence_asserted': False,
              'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in files}}
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'ordinary_state_checks': digit_controls['ordinary_states'],
                      'antipodal_cycles': len(antipodal), 'raw_tails': len(tails),
                      'ordinary_boundary_crossed': tails[0]['ordinary_boundary_phases']}))


if __name__ == '__main__':
    main()
