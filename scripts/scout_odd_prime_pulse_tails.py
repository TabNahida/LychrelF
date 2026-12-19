"""Producer-only large-family tail controls, without enumerating root words.

The exact pulse-tail model is imported from the certified pulse-memory
package. This script is an exploratory producer, not an independent checker
and not a uniform extinction proof.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_pulse_memory import normalized_inverse

EXPONENTS = tuple(range(1, 102, 4))
COLUMN_CAP = 10000
DEFAULT_OUTPUT = ROOT/'results/odd_prime_pulse_tail_scout.json'
DEPENDENCIES = (
    'scripts/scout_odd_prime_pulse_tails.py',
    'docs/odd-prime-pulse-tail-observations.md',
    'lychrelf/odd_pulse_memory.py',
    'scripts/validate_odd_pulse_memory.py',
    'docs/odd-pulse-memory.md',
    'results/odd_pulse_memory_certificate.json.gz',
    'results/odd_pulse_memory_validation.json',
    'lychrelf/odd_prime_power_families.py',
    'scripts/validate_odd_prime_power_families.py',
    'docs/odd-prime-power-families.md',
    'results/odd_prime_power_families_certificate.json',
    'results/odd_prime_power_families_validation.json',
    'lychrelf/odd_single_critical_depth.py',
    'lychrelf/auxiliary_stationary_rays.py',
)


def next_reference(base, first_low, first_high, pending):
    """Continue the stationary reference by its two possible next high bits."""
    m = base//2
    ranges = {(0, 0): (0, m), (0, 1): (m, 2*m-2),
              (1, 0): (2, m), (1, 1): (m, 2*m)}
    candidates = []
    for D in (0, 1):
        following = base*(1+first_high)-2*pending-1+first_low-2*D
        low, high = ranges[first_high, D]
        if low <= following <= high:
            candidates.append((first_high, D, following))
    if len(candidates) != 1:
        raise ArithmeticError('the local reference does not have a unique legal successor')
    return candidates[0]


def scout(exponent):
    modulus = 1781**exponent
    base, m = (modulus-7)//2, (modulus-7)//4
    assert base == 2*m+1 and m % 4 == 3
    half_period = 102*1781**(exponent-1)
    reference, inner = (0, 1, 2*m-2), (0, 0)
    states = {(1, 0, e, (m-1)//2) for e in (0, 1)}
    counts, endpoints = [len(states)], []
    status, extinction, stopped_phase = 'column_cap_reached', None, None
    for step in range(COLUMN_CAP):
        phase = 2+step
        following_reference = next_reference(base, *reference)
        rho_next = following_reference[2]+following_reference[1]-following_reference[0]
        if not 0 < rho_next < 2*m:
            status, stopped_phase = 'new_endpoint_before_extinction', phase+1
            break
        a, d = inner
        A, D = d, (rho_next-a) % 2
        C = (rho_next-a-D)//2+base*d
        states = {target for row in states for y in (C, C+m)
                  for _, target in normalized_inverse(base, row, y)}
        counts.append(len(states))
        if any(row[3] in (-1, base) for row in states):
            endpoints.append(phase+1)
        if not states:
            status, extinction = 'empty', phase+1
            break
        reference, inner = following_reference, (A, D)
    normalized_inverse.cache_clear()
    return {'exponent': exponent, 'modulus_decimal': str(modulus),
            'base_decimal': str(base), 'base_bits': base.bit_length(),
            'half_period_from_proved_family_decimal': str(half_period),
            'initial_relative_phase': 2, 'column_cap': COLUMN_CAP,
            'processed_columns': len(counts)-1, 'status': status,
            'relative_extinction_phase': extinction,
            'stopped_at_reference_phase': stopped_phase,
            'observed_extinction_before_second_boundary':
                extinction is not None and extinction < half_period-2,
            'layer_counts': counts, 'maximum_projected_rows': max(counts),
            'exceptional_normalized_endpoint_phases': endpoints,
            'independently_replayed': False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=DEFAULT_OUTPUT)
    arguments = parser.parse_args()
    records = [scout(k) for k in EXPONENTS]
    result = {'schema': 'odd-prime-pulse-tail-scout-v1',
              'status': 'exploratory_producer_only_scout',
              'parameter_selection': 'k=1,5,9,...,101; b=(1781**k-7)//2',
              'exponents': list(EXPONENTS), 'column_cap': COLUMN_CAP,
              'complete_root_word_enumerated': False,
              'uniform_extinction_asserted': False,
              'uniform_three_row_reset_asserted': False,
              'ordinary_lychrel_existence_asserted': False,
              'independent_replay_asserted': False,
              'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest()
                                for name in DEPENDENCIES},
              'records': records,
              'summary': {'controls': len(records),
                          'empty_controls': sum(row['status'] == 'empty' for row in records),
                          'maximum_base_bits': max(row['base_bits'] for row in records),
                          'maximum_projected_rows': max(row['maximum_projected_rows'] for row in records),
                          'total_processed_columns': sum(row['processed_columns'] for row in records),
                          'exceptional_endpoint_events': sum(len(row['exceptional_normalized_endpoint_phases'])
                                                             for row in records)}}
    arguments.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'output': str(arguments.output), **result['summary']}, sort_keys=True))


if __name__ == '__main__':
    main()
