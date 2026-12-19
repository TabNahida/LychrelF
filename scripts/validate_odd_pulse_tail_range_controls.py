"""Independently replay selected broad-scout controls using two raw carry rows.

The complete parameter census is producer-only. This checker independently
replays every saved obstruction control and successive delay record; it does
not certify every omitted base in the broad scan.
"""
from hashlib import sha256
from itertools import product
from pathlib import Path
import argparse
import json
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_odd_single_critical_depth import integer_columns


def projected(row):
    a, d, e, f, p = row
    return a, d, e, p+e-f


def successors(base, state):
    m = base//2
    c, d, p = state
    bounds = {(0, 0): (0, m), (0, 1): (m, 2*m-2),
              (1, 0): (2, m), (1, 1): (m, 2*m)}
    result = []
    for D in (0, 1):
        pending = base*(1+d)-2*p-1+c-2*D
        low, high = bounds[d, D]
        if low <= pending <= high:
            result.append((d, D, pending))
    return result


def classify_root(base):
    """No root word is retained; enumerate the independent stationary recurrence."""
    m, root = base//2, (0, 0, 1)
    current, phase, critical = root, 0, []
    while True:
        c, d, pending = current
        if c == d and pending == m:
            critical.append(phase)
        following = successors(base, current)
        if not following:
            return {'stationary_positive': False, 'terminal_phase': phase,
                    'critical_phases_before_failure': critical}
        assert len(following) == 1
        current, phase = following[0], phase+1
        if current == root:
            return {'stationary_positive': True, 'period': phase,
                    'critical_phases': critical, 'critical_count': len(critical)}
        assert phase <= 2*base+7, 'finite coordinate permutation bound exceeded'


def replay(trace):
    record, layers = trace['record'], trace['layers']
    base = record['base']
    m = base//2
    states = {((0, 0, 1, f, 2*m-2+f),
               (1, 0, e, F, (m-1)//2-e+F))
              for f, e, F in product((0, 1), repeat=3)}
    reference = (0, 1, 2*m-2)
    first_endpoint, first_boundary, boundary_mask, first_j = -1, -1, 0, -1
    maximum_rows, maximum_preboundary_rows, raw_occurrences = 2, 2, len(states)
    for index, layer in enumerate(layers):
        phase = index+2
        outer = {projected(stack[1]) for stack in states}
        assert layer['phase'] == phase
        assert [list(q) for q in sorted(outer)] == layer['states']
        c, d, p = reference
        # Verify the modular coordinate from the raw stationary class.
        second_high = 1-d
        coordinate = (p+(base+3)*c+d-second_high-base-1) % (2*base+7)
        assert coordinate == layer['coordinate']
        expected_inner = (c, 1-d) if phase % 2 == 0 else (1-c, d)
        assert layer['inner_first'] == list(expected_inner)
        assert not states or {stack[0][:2] for stack in states} == {expected_inner}
        maximum_rows = max(maximum_rows, len(outer))
        if first_endpoint < 0 and any(q[3] in (-1, base) for q in outer):
            first_endpoint = phase
        if first_boundary < 0:
            boundary_mask = sum(flag for value, flag in ((-1, 1), (0, 2), (base-1, 4), (base, 8))
                                if any(q[3] == value for q in outer))
            if boundary_mask:
                first_boundary = phase
            else:
                maximum_preboundary_rows = max(maximum_preboundary_rows, len(outer))
        if states and first_j < 0:
            one = successors(base, reference)
            two = successors(base, one[0]) if len(one) == 1 else []
            if len(two) == 1 and two[0][0] == two[0][1] and two[0][2] == m:
                first_j = phase
        if index == len(layers)-1:
            break
        following = successors(base, reference)
        assert len(following) == 1
        target_reference = following[0]
        assert 0 < target_reference[2]+target_reference[1]-target_reference[0] < 2*m
        symbol = base*(1+d)-p-1-target_reference[1]
        targets = set()
        for stack in states:
            for inner_symbol, inner_target in integer_columns(base, stack[0], symbol):
                for _, outer_target in integer_columns(base, stack[1], inner_symbol):
                    targets.add((inner_target, outer_target))
        states, reference = targets, target_reference
        raw_occurrences += len(states)
    assert record['columns'] == len(layers)-1
    assert record['first_outer_endpoint'] == first_endpoint
    assert record['first_boundary_phase'] == first_boundary
    assert record['first_boundary_mask'] == boundary_mask
    assert record['first_target_boundary'] == first_j
    assert record['maximum_rows'] == maximum_rows
    assert record['maximum_rows_before_boundary'] == maximum_preboundary_rows
    if record['status'] == 'empty':
        assert not states and record['phase'] == layers[-1]['phase']
    else:
        assert states and record['phase'] == layers[-1]['phase']+1
        target = successors(base, reference)
        if record['status'] == 'reference_gap':
            assert not target
        elif record['status'] == 'reference_endpoint':
            assert len(target) == 1 and target[0][2]+target[0][1]-target[0][0] in (0, 2*m)
        else:
            raise AssertionError('a capped case needs separate treatment')
    integer_columns.cache_clear()
    return {'base': base, 'tail_record': record, 'replayed_layers': len(layers),
            'raw_stack_occurrences': raw_occurrences,
            'trace_sha256': sha256(json.dumps(trace, sort_keys=True, separators=(',', ':')).encode()).hexdigest(),
            'root_classification': classify_root(base)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, default=ROOT/'results/odd_pulse_tail_range_scout.json')
    parser.add_argument('--output', type=Path, default=ROOT/'results/odd_pulse_tail_range_controls_validation.json')
    args = parser.parse_args()
    census = json.loads(args.input.read_text())
    assert census['schema'] == 'odd-pulse-tail-range-scout-v1'
    selection = {r['base']: r for r in census['special_controls']+census['successive_delay_records']}
    selection.setdefault(887, None)
    records = []
    with tempfile.TemporaryDirectory(prefix='odd-pulse-range-') as temp:
        executable = str(Path(temp)/'scout')
        subprocess.run(['g++', '-O3', '-std=c++17', str(ROOT/'scripts/scout_odd_pulse_tail_range.cpp'), '-o', executable], check=True)
        for base, expected in sorted(selection.items()):
            trace = json.loads(subprocess.check_output([executable, '--trace', str(base)]))
            if expected is not None:
                assert trace['record'] == expected
            records.append(replay(trace))
    special_bases = {r['base'] for r in census['special_controls']}
    qualifying_obstructions = [r['base'] for r in records if r['base'] in special_bases
                              and r['root_classification']['stationary_positive']
                              and r['root_classification']['critical_count'] == 2]
    report = {'schema': 'odd-pulse-tail-range-controls-validation-v1',
              'status': 'passed', 'full_range_independently_replayed': False,
              'uniform_extinction_asserted': False,
              'selection': 'all saved special controls and successive delay records, plus baseline base 887',
              'replayed_controls': len(records),
              'qualifying_two_critical_obstruction_controls': qualifying_obstructions,
              'total_raw_stack_occurrences': sum(r['raw_stack_occurrences'] for r in records),
              'records': records,
              'source_sha256': {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                  for path in (ROOT/'scripts/scout_odd_pulse_tail_range.cpp',
                               Path(__file__).resolve(), args.input,
                               ROOT/'scripts/validate_odd_single_critical_depth.py',
                               ROOT/'docs/odd-pulse-memory.md')}}
    args.output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('records','source_sha256')}, sort_keys=True))


if __name__ == '__main__':
    main()
