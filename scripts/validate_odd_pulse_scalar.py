"""Independently replay frozen large-family tails with two literal raw rows.

The old scout remains producer-only as originally recorded. This report is
new evidence: no full root word is enumerated and no uniform extinction is
inferred. The reference is decoded from signed modular coordinates; columns
use the frozen independent sum/difference arithmetic.
"""
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_pulse_scalar import boundary_values, scalar_targets, residue_occupancy
from scripts.validate_odd_single_critical_depth import integer_columns

SCOUT = 'results/odd_prime_pulse_tail_scout.json'
SCOUT_SHA = '469868e190bb26fcfc7ea6aef095bb52eb7910dd3bfd1eb37623f9735f59d7e4'
REPORT = 'results/odd_pulse_scalar_validation.json'
SOURCES = (
    'scripts/validate_odd_pulse_scalar.py', 'lychrelf/odd_pulse_scalar.py',
    'tests/test_odd_pulse_scalar.py', 'docs/odd-pulse-scalar-projection.md',
    'scripts/validate_odd_single_critical_depth.py', SCOUT,
)


def decode(base, coordinate):
    """Decode one of the four ordinary states without enumerating a root."""
    m, modulus = base//2, 2*base+7
    bounds = {(0, 0): (0, m), (0, 1): (m, 2*m-2),
              (1, 0): (2, m), (1, 1): (m, 2*m)}
    found = []
    for (c, d), (low, high) in bounds.items():
        pending = (coordinate-(base+3)*c-2*d+base+2) % modulus
        if low <= pending <= high:
            found.append((c, d, pending))
    assert len(found) == 1
    return found[0]


def replay(record):
    base, m = int(record['base_decimal']), int(record['base_decimal'])//2
    modulus, coordinate = 2*base+7, 2*base+4
    states = {((0, 0, 1, f, 2*m-2+f),
               (1, 0, e, F, (m-1)//2-e+F))
              for f, e, F in product((0, 1), repeat=3)}
    scalar, trace = {(m-1)//2}, []
    assert decode(base, coordinate) == (0, 1, 2*m-2)
    for index, expected_count in enumerate(record['layer_counts']):
        phase = index+2
        projected = {row[1][:3]+(row[1][4]+row[1][2]-row[1][3],) for row in states}
        normalized_stacks = {tuple(row[:3]+(row[4]+row[2]-row[3],) for row in stack)
                             for stack in states}
        fibers = set()
        for stack in normalized_stacks:
            raw_choices = [[(a, d, e, f, rho-e+f) for f in (0, 1)
                            if 0 <= rho-e+f < base] for a, d, e, rho in stack]
            fibers.update(product(*raw_choices))
        assert states == fibers
        actual_values = {row[3] for row in projected}
        assert actual_values == scalar
        assert len(projected) == expected_count <= 16
        assert not actual_values & boundary_values(base)
        if actual_values:
            residue, levels = residue_occupancy(base, actual_values)
        else:
            residue, levels = None, set()
        trace.append({'phase': phase, 'scalar_values': [str(x) for x in sorted(scalar)],
                      'residue': None if residue is None else str(residue),
                      'levels': sorted(levels), 'projected_rows': len(projected),
                      'raw_stacks': len(states),
                      'raw_stacks_sha256': sha256(json.dumps(sorted(states), separators=(',', ':')).encode()).hexdigest()})
        if not states:
            assert index == len(record['layer_counts'])-1
            break
        c, d, k = decode(base, coordinate)
        target_coordinate = -2*coordinate % modulus
        Cref, Dref, Kref = decode(base, target_coordinate)
        r_next = Kref+Dref-Cref
        assert 1 <= r_next < 2*m
        stationary_output = base*(1+d)-k-1-Dref
        next_states, emitted = set(), set()
        for inner, outer in states:
            for symbol, target_inner in integer_columns(base, inner, stationary_output):
                emitted.add(symbol)
                for _, target_outer in integer_columns(base, outer, symbol):
                    next_states.add((target_inner, target_outer))
        assert len(emitted) == 2
        low, high = sorted(emitted)
        assert high-low == m
        scalar = scalar_targets(base, scalar, (low, high))
        states, coordinate = next_states, target_coordinate
        integer_columns.cache_clear()
    assert trace[-1]['projected_rows'] == 0
    assert trace[-1]['phase'] == record['relative_extinction_phase']
    assert trace[-1]['phase'] < int(record['half_period_from_proved_family_decimal'])-2
    return {'exponent': record['exponent'], 'base_bits': base.bit_length(),
            'extinction_phase': trace[-1]['phase'], 'trace': trace,
            'root_to_seed_reachability_replayed': False,
            'raw_two_row_tail_replayed': True,
            'observed_extinction_before_J': True}


def main():
    data = (ROOT/SCOUT).read_bytes()
    assert sha256(data).hexdigest() == SCOUT_SHA
    old = json.loads(data)
    records = [replay(record) for record in old['records']]
    result = {'status': 'odd_pulse_scalar_large_family_independently_replayed',
              'scout': SCOUT, 'scout_sha256': SCOUT_SHA,
              'uniform_scalar_first_hit_theorem': True,
              'uniform_extinction_asserted': False,
              'uniform_three_row_reset_asserted': False,
              'ordinary_lychrel_existence_asserted': False,
              'complete_root_words_replayed': False,
              'imports_scout_or_normalized_inverse_arithmetic': False,
              'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES},
              'summary': {'controls': len(records), 'raw_columns': sum(len(r['trace'])-1 for r in records),
                          'maximum_base_bits': max(r['base_bits'] for r in records),
                          'maximum_projected_rows': max(t['projected_rows'] for r in records for t in r['trace']),
                          'boundary_hits': 0},
              'records': records}
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], **result['summary']}))


if __name__ == '__main__':
    main()
