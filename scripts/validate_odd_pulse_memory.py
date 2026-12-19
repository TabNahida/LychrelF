"""Verify the pulse seed and tail using independent raw sum/difference columns."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import ceil
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_single_critical_depth import (
    independent_root, integer_columns, minus, plus, raw_columns, times, union_intervals,
)

CHECKPOINT = 'results/spatial_reset_checkpoint_verification.json'
CHECKPOINT_SHA = 'eab7582a57cd3d67a8d9478443d307d19bf8fb244c279df3481cc3f0eaa849ac'
CERTIFICATE = 'results/odd_pulse_memory_certificate.json.gz'
REPORT = 'results/odd_pulse_memory_validation.json'
CONTROL_BASES = [887, 1455, 1983, 2295, 2447, 2703, 2823, 3327,
                 3495, 4191, 4247, 4727, 4911, 5463, 5847, 5927,
                 6015, 7743, 10047]
BOUND_FILES = {CHECKPOINT,
    'lychrelf/odd_pulse_memory.py', 'scripts/certify_odd_pulse_memory.py',
    'scripts/validate_odd_pulse_memory.py', 'tests/test_odd_pulse_memory.py',
    'docs/odd-pulse-memory.md', 'lychrelf/odd_single_critical_depth.py',
    'lychrelf/auxiliary_stationary_rays.py', 'scripts/validate_odd_single_critical_depth.py',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py',
    'docs/odd-two-critical-reset.md', 'docs/odd-single-critical-depth.md',
    'docs/odd-interval-pulses.md', 'docs/odd-live-preimage-strips.md',
    'docs/odd-depth-transfer-invariants.md',
    'results/odd_two_critical_reset_certificate.json.gz',
    'results/odd_single_critical_depth_certificate.json.gz',
    'results/odd_interval_pulses_certificate.json.gz'}


def projected(row):
    a, d, e, f, pending = row
    return a, d, e, pending+e-f


def fingerprint(states):
    return {'count': len(states),
            'sha256': sha256(json.dumps(sorted(states), separators=(',', ':')).encode()).hexdigest()}


def advance(base, states, output):
    following = set()
    for stack in states:
        paths = [((), output)]
        for row in stack:
            paths = [(prefix+(target,), symbol) for prefix, y in paths
                     for symbol, target in integer_columns(base, row, y)]
        following.update(target for target, _ in paths)
    return following


def independent_seed(residue):
    m, base = (64, residue), (128, 2*residue+1)
    domain = (ceil(Fraction(25-residue, 64)), None)
    first = [(1, 1), (1, 0), (0, 0), (0, 0), (0, 1)]
    pending = (112, (7*residue+3)//4)
    refs = [pending]
    for (c, d), (_, D) in zip(first, first[1:]):
        pending = plus(minus(times(base, 1+d), times(pending, 2)), (0, -1+c-2*D))
        refs.append(plus(pending, (0, D-d)))
    heights = [0, 0, -1, 0, 0]
    graph = {((1, 1, 0, f, plus(refs[0], (0, f))),
              (1, 1, e, F, plus(refs[0], (0, F-e)))): [domain]
             for f, e, F in product((0, 1), repeat=3)}
    layers = [graph]
    for j in range(4):
        y = plus(plus(refs[j], refs[j+1]), times(m, heights[j]+heights[j+1]))
        following = {}
        for stack, domains in graph.items():
            for allowed in domains:
                paths = [((), y, allowed)]
                for row in stack:
                    paths = [(prefix+(target,), symbol, interval)
                             for prefix, output, domain_ in paths
                             for symbol, target, interval in raw_columns(base, row, output, domain_)]
                for target, _, interval in paths:
                    following.setdefault(target, []).append(interval)
        graph = {state: union_intervals(domains) for state, domains in following.items()}
        layers.append(graph)
    half = (32, (residue-1)//2)
    expected = {((0, 0, 1, f, plus(times(m, 2), (0, f-2))),
                 (1, 0, e, F, plus(half, (0, F-e)))): [domain]
                for f, e, F in product((0, 1), repeat=3)}
    assert graph == expected
    return {'residue': residue, 'parameter_domain': domain,
            'reference_normalized': refs, 'heights': heights,
            'state_domain_counts': [sum(map(len, g.values())) for g in layers],
            'layers': [[{'stack': stack, 'domains': intervals}
                        for stack, intervals in sorted(g.items())] for g in layers]}


def verify_seed(record, residue):
    expected = independent_seed(residue)
    assert record == json.loads(json.dumps(expected))
    assert record['state_domain_counts'] == [8, 16, 4, 8, 8]
    return sum(record['state_domain_counts'])


def verify_control(record):
    base, m = record['base'], record['base']//2
    refs, symbols = independent_root(base)
    sites = [j for j, (c, d, k) in enumerate(refs) if c == d and k == m]
    assert len(sites) == 2 and (base+5) % 8 == 4
    assert len(refs) % 8 == 4 and sites[1]-sites[0] == len(refs)//2
    start, stop = sites[0]+2, sites[1]-2
    complemented = bool(refs[sites[0]][0])
    assert record['pair_count'] == len(refs) and record['critical_phases'] == sites
    assert record['complement_first_site'] is complemented
    assert record['start_phase'] == start and record['target_phase'] == stop
    assert record['parameter_sample_is_uniform_proof'] is False
    roots = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))
    states = set(product(roots, repeat=2))
    prefix = [fingerprint({tuple(projected(q) for q in stack) for stack in states})]
    raw_occurrences = len(states)
    for j in range(start):
        output = symbols[j]+(m*(1 if complemented else -1) if j in (sites[0]-1, sites[0]) else 0)
        states = advance(base, states, output)
        raw_occurrences += len(states)
        prefix.append(fingerprint({tuple(projected(q) for q in stack) for stack in states}))
    assert record['root_to_seed_layers'] == prefix
    if complemented:
        states = {tuple(tuple(1-x for x in row[:4])+(2*m-row[4],) for row in stack)
                  for stack in states}
    expected_seed = {((0, 0, 1, f, 2*m-2+f),
                      (1, 0, e, F, (m-1)//2-e+F))
                     for f, e, F in product((0, 1), repeat=3)}
    assert states == expected_seed
    local_refs = [(1-c, 1-d, 2*m-(k+d-c)) if complemented else (c, d, k+d-c)
                  for c, d, k in refs]
    layers, columns = [], []
    for phase in range(start, stop+1):
        projected_outer = {projected(stack[1]) for stack in states}
        inner = {stack[0][:2] for stack in states}
        # The carry sequence is checked against the reference-error identity,
        # rather than the producer's recurrence.
        c, d, r = local_refs[phase]
        expected_first = (c, 1-d) if (phase-sites[0]) % 2 == 0 else (1-c, d)
        assert not inner or inner == {expected_first}
        layers.append({'phase': phase, 'inner_first': list(expected_first),
                       'reference': list(local_refs[phase]),
                       'states': json.loads(json.dumps(sorted(projected_outer)))})
        if not states or phase == stop:
            break
        output = symbols[phase] if not complemented else 4*m-symbols[phase]
        actual_inner_inputs = {x for stack in states
                               for x, _ in integer_columns(base, stack[0], output)}
        a, actual_d = expected_first
        target_r = local_refs[phase+1][2]
        D = (target_r-a) % 2
        C = (target_r-a-D)//2+base*actual_d
        assert actual_inner_inputs == {C, C+m}
        columns.append({'phase': phase, 'outputs': [C, C+m]})
        states = advance(base, states, output)
        raw_occurrences += len(states)
    assert record['layers'] == layers and record['columns'] == columns
    assert not states and record['extinction_phase'] == layers[-1]['phase'] < stop
    integer_columns.cache_clear()
    return {'prefix_layers': len(prefix), 'tail_layers': len(layers),
            'raw_state_occurrences': raw_occurrences,
            'maximum_tail_rows': max(len(layer['states']) for layer in layers),
            'delay_from_first_critical': layers[-1]['phase']-sites[0]}


def verify_scope(data):
    assert data['schema'] == 'odd-pulse-memory-v1'
    assert data['base_scope'] == 'stationary-positive odd b>=51, q=2, v2(b+5)=2'
    for name in ('uniform_three_history_reduction', 'uniform_four_column_seed',
                 'exact_tail_from_reset_superset', 'uniform_half_period_congruent_two_mod_four'):
        assert data[name] is True
    for name in ('uniform_tail_extinction_asserted', 'uniform_three_row_normalized_reset_asserted',
                 'ordinary_lychrel_existence_asserted'):
        assert data[name] is False


def verify_failed_equal_reset(record):
    base, phase = 887, 22
    refs, symbols = independent_root(base)
    roots = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))
    states = set(product(roots, repeat=3))
    layers = [fingerprint({tuple(projected(q) for q in stack) for stack in states})]
    for y in symbols[:phase]:
        states = advance(base, states, y)
        layers.append(fingerprint({tuple(projected(q) for q in stack) for stack in states}))
    front = {tuple(projected(q) for q in stack) for stack in states}
    c, d, k = refs[phase]
    assert c == d and k+d-c == 121
    expected = {'base': base, 'phase': phase, 'reference_normalized': 121,
                'prefix_layers': layers, 'frontier': sorted(front),
                'outer_offsets': sorted({stack[-1][3]-121 for stack in front})}
    assert expected['outer_offsets'] == [0, 229]
    assert record == json.loads(json.dumps(expected))
    integer_columns.cache_clear()
    return sum(row['count'] for row in layers)


def verify_data(data):
    verify_scope(data)
    assert [r['residue'] for r in data['symbolic_cases']] == list(range(3, 64, 4))
    domains = sum(verify_seed(case, r) for case, r in zip(data['symbolic_cases'], range(3, 64, 4)))
    assert [r['base'] for r in data['controls']] == CONTROL_BASES
    controls = [verify_control(record) for record in data['controls']]
    failed_states = verify_failed_equal_reset(data['failed_equal_reset'])
    return {'unbounded_seed_cases': 16, 'symbolic_state_domains': domains,
            'parameter_upper_bound': None, 'control_bases': len(controls),
            'root_to_seed_layers': sum(c['prefix_layers'] for c in controls),
            'tail_layers': sum(c['tail_layers'] for c in controls),
            'raw_state_occurrences': sum(c['raw_state_occurrences'] for c in controls),
            'maximum_tail_rows': max(c['maximum_tail_rows'] for c in controls),
            'failed_equal_reset_projected_state_occurrences': failed_states,
            'observed_extinction_delay_range': [min(c['delay_from_first_critical'] for c in controls),
                                                max(c['delay_from_first_critical'] for c in controls)],
            'imports_new_producer_arithmetic': False}


def main():
    raw = (ROOT/CERTIFICATE).read_bytes()
    data = json.loads(gzip.decompress(raw))
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == data['preserved_non_overview_bindings'] == 3650
    assert set(data['source_hashes']) == BOUND_FILES
    for name, digest in data['source_hashes'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    report = {'status': 'odd_pulse_memory_independently_verified',
              'certificate': CERTIFICATE, 'certificate_sha256': sha256(raw).hexdigest(),
              'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
              'preserved_non_overview_bindings': 3650, **verify_data(data)}
    report.update({name: data[name] for name in ('schema', 'base_scope',
                   'uniform_three_history_reduction', 'uniform_four_column_seed',
                   'uniform_half_period_congruent_two_mod_four',
                   'exact_tail_from_reset_superset', 'uniform_tail_extinction_asserted',
                   'uniform_three_row_normalized_reset_asserted', 'ordinary_lychrel_existence_asserted')})
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
