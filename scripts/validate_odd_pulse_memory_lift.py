"""Replay complete raw two-row tails with path-specific lifted memory.

This checker imports no lifted-memory producer arithmetic. It retains every
raw edge and every memory tag reaching a raw stack, including exceptional
second-carry switches. Old terminal metadata is checked, not regenerated
root membership or an unbounded extinction claim.
"""
from collections import defaultdict
from hashlib import sha256
from itertools import product
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_odd_pulse_scalar import decode
from scripts.validate_odd_single_critical_depth import integer_columns

REPORT = 'results/odd_pulse_memory_lift_validation.json'
RANGE = 'results/odd_pulse_tail_range_controls_validation.json'
FAMILY = 'results/odd_prime_pulse_tail_scout.json'
SMALL = 'results/odd_pulse_memory_certificate.json.gz'
SOURCES = (
    'scripts/validate_odd_pulse_memory_lift.py',
    'scripts/validate_odd_single_critical_depth.py',
    'scripts/validate_odd_pulse_scalar.py',
    'docs/odd-pulse-lifted-memory.md',
    'lychrelf/odd_pulse_lifted_memory.py',
    'tests/test_odd_pulse_lifted_memory.py', RANGE, FAMILY, SMALL,
)


def replay(base, expected_status, expected_phase):
    m, modulus, coordinate = base//2, 2*base+7, 2*base+4
    states = {((0, 0, 1, f, 2*m-2+f),
               (1, 0, e, F, (m-1)//2-e+F)): {1}
              for f, e, F in product((0, 1), repeat=3)}
    layers, switch_edges, maximum_tags, raw_total, tagged_total = [], 0, 0, 0, 0
    frontier_digest = sha256()
    cap = 10000
    for phase in range(2, cap+2):
        c, d, k = decode(base, coordinate)
        reference = k+d-c
        residue = (2*d-1 if phase % 2 == 0 else 3-2*c) % 4
        for (inner, outer), memories in states.items():
            a, high, e, f, pending = outer
            rho = pending+e-f
            for memory in memories:
                assert abs(memory) <= 6*phase-11
                assert memory % 4 == residue
                assert (2*(rho-reference)-memory) % m == 0
                assert ((2*(rho-reference)-memory)//m) % 2 == 1
        maximum_tags = max(maximum_tags, max(map(len, states.values()), default=0))
        projected = {q[:3]+(q[4]+q[2]-q[3],) for _, q in states}
        assert len(projected) <= min(8*(base+2), 24*(3*phase-5))
        memory_values = {s for values in states.values() for s in values}
        assert len(memory_values) <= 3*phase-5
        raw_total += len(states)
        tagged = sum(map(len, states.values()))
        tagged_total += tagged
        canonical = [(stack, sorted(values)) for stack, values in sorted(states.items())]
        frontier_digest.update(json.dumps([phase, canonical], separators=(',', ':')).encode())
        frontier_digest.update(b'\n')
        layers.append({'phase': phase, 'raw_stacks': len(states), 'tagged_stacks': tagged,
                       'memory_values': sorted(memory_values), 'normalized_rows': len(projected)})
        if not states:
            status, terminal_phase = 'empty', phase
            break
        target_coordinate = -2*coordinate % modulus
        try:
            cc, D, kk = decode(base, target_coordinate)
        except AssertionError:
            status, terminal_phase = 'reference_gap', phase+1
            break
        target_reference = kk+D-cc
        if not 1 <= target_reference < 2*m:
            status, terminal_phase = 'reference_endpoint', phase+1
            break
        stationary_output = base*(1+d)-k-1-D
        assert stationary_output == reference+target_reference
        K, epsilon = ((1-3*d, 1-2*d) if phase % 2 == 0 else (d-1, c+D-1))
        following = defaultdict(set)
        for (inner, outer), memories in states.items():
            for symbol, target_inner in integer_columns(base, inner, stationary_output):
                C = stationary_output+m*K+epsilon
                assert symbol-C in (0, m)
                output_bit = (symbol-C)//m
                for _, target_outer in integer_columns(base, outer, symbol):
                    switch = target_outer[2]-outer[3]
                    switch_edges += bool(switch)
                    for memory in memories:
                        target_memory = -memory+2*epsilon+4*switch
                        height = (2*(outer[4]+outer[2]-outer[3]-reference)-memory)//m
                        target_height = 2*K+2*output_bit-height+4*switch
                        assert 2*(target_outer[4]+target_outer[2]-target_outer[3]-target_reference) == target_memory+target_height*m
                        following[target_inner, target_outer].add(target_memory)
        states, coordinate = following, target_coordinate
        integer_columns.cache_clear()
    else:
        raise AssertionError('a replay exceeded its declared column cap')
    assert (status, terminal_phase) == (expected_status, expected_phase)
    integer_columns.cache_clear()
    return {'base_decimal': str(base), 'base_bits': base.bit_length(), 'status': status,
            'terminal_phase': terminal_phase, 'processed_columns': len(layers)-1,
            'raw_stack_occurrences': raw_total, 'tagged_stack_occurrences': tagged_total,
            'exceptional_raw_edges': switch_edges,
            'maximum_memory_tags_per_raw_stack': maximum_tags,
            'maximum_distinct_memories': max(len(row['memory_values']) for row in layers),
            'maximum_absolute_memory': max(abs(value) for row in layers for value in row['memory_values']),
            'maximum_normalized_rows': max(row['normalized_rows'] for row in layers),
            'complete_tagged_trace_sha256': frontier_digest.hexdigest(),
            'layers': layers}


def controls():
    selected = {}
    def add(base, status, phase, source):
        if base in selected:
            assert (selected[base]['status'], selected[base]['phase']) == (status, phase)
            selected[base]['sources'].append(source)
        else:
            selected[base] = {'status': status, 'phase': phase, 'sources': [source]}
    for record in json.loads((ROOT/RANGE).read_text())['records']:
        old = record['tail_record']
        add(record['base'], old['status'], old['phase'], 'selected_range_control')
    for record in json.loads((ROOT/FAMILY).read_text())['records']:
        add(int(record['base_decimal']), 'empty', record['relative_extinction_phase'], 'large_prime_family')
    for record in json.loads(gzip.decompress((ROOT/SMALL).read_bytes()))['controls']:
        add(record['base'], 'empty', record['extinction_phase']-record['critical_phases'][0], 'certified_small_q2')
    return selected


def main():
    records = []
    for base, expected in sorted(controls().items()):
        record = replay(base, expected['status'], expected['phase'])
        record['control_sources'] = expected['sources']
        records.append(record)
    result = {'status': 'complete_raw_paths_with_lifted_memory_replayed',
              'schema': 'odd-pulse-memory-lift-validation-v1',
              'imports_new_producer_arithmetic': False,
              'root_to_seed_reachability_replayed': False,
              'full_range_independently_replayed': False,
              'uniform_extinction_asserted': False,
              'uniform_third_reset_asserted': False,
              'ordinary_lychrel_existence_asserted': False,
              'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES},
              'summary': {'distinct_controls': len(records),
                          'processed_columns': sum(r['processed_columns'] for r in records),
                          'raw_stack_occurrences': sum(r['raw_stack_occurrences'] for r in records),
                          'tagged_stack_occurrences': sum(r['tagged_stack_occurrences'] for r in records),
                          'exceptional_raw_edges': sum(r['exceptional_raw_edges'] for r in records),
                          'maximum_base_bits': max(r['base_bits'] for r in records),
                          'maximum_memory_tags_per_raw_stack': max(r['maximum_memory_tags_per_raw_stack'] for r in records),
                          'maximum_distinct_memories': max(r['maximum_distinct_memories'] for r in records),
                          'maximum_normalized_rows': max(r['maximum_normalized_rows'] for r in records)},
              'records': records}
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], **result['summary']}))


if __name__ == '__main__':
    main()
