"""Check signed-root quotient identities and an independently raw relaxation.

These bounded controls do not prove universal extinction. The raw experiment
starts at a signed-root visit with a substituted memory, not at a critical
pulse seed, and is not a root-reachable counterexample.
"""
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_odd_single_critical_depth import integer_columns

BASES = (887, 1455, 1983, 2295, 2447, 2703, 2823, 3327,
         3495, 4191, 4247, 4727, 4911, 5463, 5847, 5927,
         6015, 7743, 10047)
REPORT = 'results/odd_pulse_critical_root_cocycle.json'


def decode(base, coordinate):
    """Independent coordinate intervals, returning c,d,normalized reference."""
    m = base//2
    if 1 <= coordinate <= m+1:
        return 1, 0, coordinate-2
    if m+3 <= coordinate <= 2*m+3:
        return 1, 1, coordinate-3
    if 2*m+6 <= coordinate <= 3*m+6:
        return 0, 0, coordinate-2*m-6
    if 3*m+8 <= coordinate <= 4*m+8:
        return 0, 1, coordinate-2*m-7
    raise AssertionError('reference coordinate is not in an ordinary class')


def orbit(multiplier, modulus):
    values, current = [], 1
    while not values or current != 1:
        values.append(current)
        current = current*multiplier % modulus
        assert len(values) < modulus
    return values


def odd_digit_count(value):
    count = 0
    while value:
        value, digit = divmod(value, 4)
        count += digit % 2
    return count


def root_quotient(modulus, phase, sign):
    assert sign in (-1, 1)
    if phase % 2 == 0:
        n = (phase-2)//2
        numerator = 6*4**n+5*sign
        assert numerator % modulus == 0
        quotient = numerator//modulus
        assert quotient % 2 == 1
        digits = (quotient-1)//2
        predicted = 4*n-8*odd_digit_count(digits)-sign
    else:
        n = (phase-3)//2
        numerator = 12*4**n-5*sign
        assert numerator % modulus == 0
        quotient = numerator//modulus
        assert quotient % 4 == 2+sign
        digits = (quotient-2-sign)//4
        predicted = -4*n+8*odd_digit_count(digits)+3*sign
    assert digits == 3*4**n//modulus
    return {'n': n, 'quotient_decimal': str(quotient),
            'quotient_digits_decimal': str(digits),
            'odd_base_four_digits': odd_digit_count(digits),
            'predicted_memory': predicted}


def arithmetic_control(base):
    m, modulus = base//2, 2*base+7
    assert m % 4 == 3 and gcd(modulus, 15) == 1
    H = orbit(-2, modulus)
    K = orbit(4, modulus)
    length, half = len(H), len(H)//2
    assert length % 8 == 4 and len(K) == half
    assert H[half] == modulus-1 and K[half//2] == modulus-1
    assert 5 not in H and 3*pow(5, -1, modulus) % modulus in H
    w, memory = modulus-3, 1
    records = {}
    for phase in range(2, length+3):
        c, d, r = decode(base, w)
        records[phase] = {'coordinate': w, 'c': c, 'd': d,
                          'r': r, 'memory': memory}
        following = -2*w % modulus
        C, D, R = decode(base, following)
        assert C == d
        epsilon = 1-2*d if phase % 2 == 0 else c+D-1
        memory, w = -memory+2*epsilon, following
    assert records[length+2] == records[2]
    digits = [4*records[2+2*i]['coordinate']//modulus for i in range(half)]
    h = half//2
    assert all(digits[(i+h) % half] == 3-digits[i] for i in range(half))
    signed_sum = sum(2*(digit % 2)-1 for digit in digits[:h])
    assert signed_sum % 2 == 1
    for phase in range(2, half+2):
        assert (records[phase]['memory']+records[phase+half]['memory']
                == (-1)**phase*4*signed_sum)
    visits = []
    for phase in range(2, half-1):
        record = records[phase]
        sign = next((sign for sign in (-1, 1)
                     if record['coordinate'] == (modulus+5*sign)//2), None)
        if sign is None:
            continue
        assert 7 <= phase <= half-4
        formula = root_quotient(modulus, phase, sign)
        assert formula['predicted_memory'] == record['memory']
        expected_class = (4*formula['n']-sign if phase % 2 == 0
                          else -4*formula['n']+3*sign) % 8
        assert record['memory'] % 8 == expected_class
        small = [value for value in (5, 10)
                 if any(3*power % modulus == value for power in K)]
        assert small == ([10] if phase % 2 == 0 else [5])
        visits.append({'phase': phase, 'sign': sign, **record, **formula,
                       'small_numerator_in_three_K': small[0]})
    assert len(visits) == 1
    return {'base': base, 'modulus': modulus, 'period': length,
            'critical_half_period': half, 'half_signed_digit_sum': signed_sum,
            'formal_reference_phases_checked': length+1,
            'signed_root_visit': visits[0],
            'formal_reference_sha256': sha256(json.dumps(records, sort_keys=True,
                                                        separators=(',', ':')).encode()).hexdigest()}


def normalized(row):
    return row[4]+row[2]-row[3]


def exceptional_spacing_controls():
    columns, edges, repeat_edges = 0, 0, 0
    for base in range(3, 32, 2):
        for a, d, sign in product((0, 1), (0, 1), (-1, 1)):
            source = ((a, d, 1, 0, base-1) if sign == 1
                      else (a, d, 0, 1, 0))
            for output in range(2*base-1):
                choices = integer_columns(base, source, output)
                if output == base-1:
                    repeated = [target for _, target in choices
                                if normalized(target) == normalized(source)]
                    assert repeated
                    repeat_edges += len(repeated)
                    continue
                columns += 1
                for _, target in choices:
                    edges += 1
                    assert target[2]-source[3] == 0
                    assert 0 <= normalized(target) <= base-1
        integer_columns.cache_clear()
    return {'odd_base_interval': [3, 31], 'exceptional_source_columns': columns,
            'legal_edges_with_omitted_midpoint_output': edges,
            'same_endpoint_edges_at_forbidden_midpoint_output': repeat_edges}


def correction_potential_certificate():
    values = {(0, 0, 'N'): 0, (0, 1, 'N'): 1,
              (0, 1, 'P'): 2, (0, 0, 'M'): -3,
              (1, 0, 'N'): 1, (1, 1, 'N'): 0,
              (1, 1, 'P'): -3, (1, 0, 'M'): 2}
    records, edge_set = [], set()
    for source, potential in sorted(values.items()):
        parity, e, kind = source
        if kind == 'P':
            choices = [(0, 'N', 0)]
        elif kind == 'M':
            choices = [(1, 'N', 0)]
        else:
            choices = [(E, 'N', 0) for E in (0, 1)]
            choices.append((e, 'P' if e else 'M', 2*e-1))
        for E, target_kind, z in choices:
            target = (1-parity, E, target_kind)
            signed_increment = (-1)**(parity+1)*z
            cost = 3*signed_increment-1
            difference = values[target]-potential
            assert cost <= difference
            edge_set.add((source, target, z))
            records.append({'source': source, 'target': target, 'switch': z,
                            'three_delta_minus_one': cost,
                            'potential_difference': difference})
    assert len(records) == 16 and max(values.values()) == 2
    assert values[0, 0, 'N'] >= 0 and values[0, 1, 'N'] >= 0
    opposite = {'N': 'N', 'P': 'M', 'M': 'P'}
    def complement(state):
        p, e, kind = state
        return p, 1-e, opposite[kind]
    assert {(complement(source), complement(target), -z)
            for source, target, z in edge_set} == edge_set
    return {'vertices': [{'state': state, 'potential': potential}
                         for state, potential in sorted(values.items())],
            'edge_inequalities': records,
            'complement_reverses_every_switch': True,
            'initial_potential_nonnegative': True,
            'maximum_potential': 2,
            'correction_bound': 'abs(Z_t)<=floor((t-2)/3), t>=2',
            'finite_path_enumeration_used_as_unbounded_proof': False}


def raw_root_relaxation(memory):
    """All raw source carries at the two scalar values, followed to J."""
    base, m, modulus = 887, 443, 1781
    phase, stop, w = 90, 100, 888
    c, d, r = decode(base, w)
    values = {r+(memory+h*m)//2 for h in range(-9, 10, 2)
              if -1 <= r+(memory+h*m)//2 <= base}
    assert memory % 8 == 1 and abs(memory) <= 2*phase-3
    frontier = {(a, d, e, f, rho-e+f)
                for a, d, e, f in product((0, 1), repeat=4)
                for rho in values if 0 <= rho-e+f < base}
    layers, parents = [], []
    while True:
        scalar = sorted({normalized(row) for row in frontier})
        layers.append({'phase': phase, 'reference_coordinate': w,
                       'reference': decode(base, w), 'scalar_values': scalar,
                       'raw_rows': len(frontier),
                       'raw_rows_sha256': sha256(json.dumps(sorted(frontier),
                                                          separators=(',', ':')).encode()).hexdigest()})
        if phase == stop:
            break
        c, d, r = decode(base, w)
        target_w = -2*w % modulus
        C, D, target_r = decode(base, target_w)
        assert C == d and 1 <= r < 2*m and 1 <= target_r < 2*m
        inner_a, inner_d = (c, 1-d) if phase % 2 == 0 else (1-c, d)
        inner_D = (target_r-inner_a) % 2
        low = (target_r-inner_a-inner_D)//2+base*inner_d
        next_parents = {}
        for source in sorted(frontier):
            for output in (low, low+m):
                for symbol, target in integer_columns(base, source, output):
                    next_parents.setdefault(target, (source, output, symbol))
        parents.append(next_parents)
        frontier, w, phase = set(next_parents), target_w, phase+1
    witness = []
    if frontier:
        target = min(frontier)
        for index in reversed(range(len(parents))):
            source, output, symbol = parents[index][target]
            witness.append({'phase': 90+index, 'source': source,
                            'output': output, 'input': symbol, 'target': target})
            target = source
        witness.reverse()
        for edge in witness:
            assert (edge['input'], edge['target']) in integer_columns(
                base, edge['source'], edge['output'])
    integer_columns.cache_clear()
    expected = ([185, 628], [259], [180, 623], [272], [152, 595],
                [330], [34, 477], [125, 568], [442, 887],
                [194, 637, 639], [303])
    if memory == -71:
        assert [record['scalar_values'] for record in layers] == list(expected)
        assert frontier and normalized(min(frontier)) != layers[-1]['reference'][2]
    else:
        assert memory == 9 and not frontier
    return {'base': base, 'relative_start_phase': 90, 'stop_phase': 100,
            'formal_memory_at_signed_root': 9, 'substituted_memory': memory,
            'initial_scalar_values': sorted(values), 'layers': layers,
            'survives_to_J': bool(frontier), 'raw_witness': witness,
            'critical_seed_reachability_asserted': False,
            'counterexample_to_third_reset_asserted': False}


def main():
    controls = [arithmetic_control(base) for base in BASES]
    relaxed = [raw_root_relaxation(-71), raw_root_relaxation(9)]
    spacing = exceptional_spacing_controls()
    potential = correction_potential_certificate()
    files = ('scripts/validate_odd_pulse_critical_root_cocycle.py',
             'docs/odd-pulse-critical-root-cocycle.md',
             'scripts/validate_odd_single_critical_depth.py',
             'docs/odd-pulse-root-arithmetic-cocycle.md',
             'docs/odd-pulse-lifted-memory.md',
             'docs/odd-pulse-memory.md',
             'docs/odd-pulse-logarithmic-transient.md')
    result = {'status': 'bounded_critical_root_cocycle_controls_passed',
              'controls': controls, 'raw_relaxed_root_controls': relaxed,
              'exceptional_spacing_controls': spacing,
              'signed_exception_potential': potential,
              'formal_root_quotient_identities_proved': True,
              'unique_signed_root_before_J_proved': True,
              'formal_antipodal_memory_reflection_proved': True,
              'consecutive_exceptional_switches_excluded': True,
              'signed_exception_correction_bound': 'floor((t-2)/3)',
              'normalized_frontier_bound': '24*(2*floor((t-2)/3)+1)',
              'bound_and_congruence_relaxation_can_survive_J': True,
              'uniform_tail_extinction_asserted': False,
              'third_normalized_reset_asserted': False,
              'ordinary_lychrel_existence_asserted': False,
              'source_sha256': {path: sha256((ROOT/path).read_bytes()).hexdigest()
                                for path in files}}
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'arithmetic_controls': len(controls),
                      'formal_phases_checked': sum(row['formal_reference_phases_checked'] for row in controls),
                      'raw_relaxed_controls': len(relaxed),
                      'exceptional_source_columns': spacing['exceptional_source_columns'],
                      'potential_inequalities': len(potential['edge_inequalities']),
                      'surviving_relaxed_memory': -71,
                      'exact_formal_memory': 9}))


if __name__ == '__main__':
    main()
