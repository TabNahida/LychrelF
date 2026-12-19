#!/usr/bin/env python3
"""Bounded short-kernel prefix jumps; frozen files are read, never regenerated.

Without --review-only, rebuild this package's small selected-base runs.
Both modes independently replay every exceptional trajectory and regenerate
only this package's JSON report. No old graph census is rerun.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import root_cycle
from lychrelf.center_carry_summary import summary_from_digits, exterior_q

CPP = ROOT/'scripts/explore_short_kernel_birth_jumps.cpp'
RECORDS = ROOT/'results/short_kernel_birth_jumps_small_records.txt'
REPORT = ROOT/'results/short_kernel_birth_jumps.json'
FROZEN = [ROOT/'results/valthree_prefix_screen_records.txt',
          ROOT/'results/valthree_prefix_horizon_samples.txt']
CAPS = {5: 64, 19: 24, 51: 144, 147: 336, 515: 480}
RESULT_FIELDS = ['base', 'initial_width', 'parameter', 'time_cap',
                 'first_undefined_map_or_zero', 'last_defined_time',
                 'maximum_exact_prefix', 'maximum_modular_excess',
                 'growth_events', 'multiple_pair_growth_events',
                 'first_full_S_time_or_minus_one', 'last_exact_prefix',
                 'last_word_fnv1a64_le32', 'Q_addition_columns',
                 'repair_gate_checks', 'tail_first_carry_columns']


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def kernel(base, width, parameter):
    delta = int(parameter > base//2)
    return (2*parameter*(base+1)+1 if width == 3 else
            2*parameter*(base+1)**2+(2-delta)*base**2+3+delta)


def reverse(value, width, base):
    out = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        out = out*base+digit
    assert value == 0
    return out


def digits(value, width, base):
    out = []
    for _ in range(width):
        value, digit = divmod(value, base)
        out.append(digit)
    assert value == 0
    return out


def observe(word, S, base):
    radial = [word[j]+word[-j-1] for j in range(len(word)//2)]
    E = next((j for j, x in enumerate(radial) if x != S[j % len(S)]), len(radial))
    M = next((j for j, x in enumerate(radial) if (x-S[j % len(S)]) % (base//2)), len(radial))
    return E, M, radial[E] if E < len(radial) else -1, S[E % len(S)], radial


def digest(word):
    h = 14695981039346656037
    for d in word:
        for x in d.to_bytes(4, 'little'):
            h = ((h ^ x)*1099511628211) % 2**64
    return h


def phi_integer(word, base):
    n = len(word)
    value = sum(x*base**i for i, x in enumerate(word))
    B, rev, out = base**n, reverse(value, n, base), []
    for alpha in (0, 1):
        epsilon, v = divmod(value+rev+alpha, B)
        vrev = reverse(v, n, base)
        out.extend([epsilon, (v+vrev)//B, (v+vrev+1)//B])
    assert tuple(out) == summary_from_digits(word, base)
    return out


def input_text(patterns):
    out = []
    for b, cap in CAPS.items():
        seeds = [(w, t) for w in (3, 4)
                 for t in range(1, b-(1 if w == 3 else 3), 2)]
        out.append(' '.join(map(str, [b, len(patterns[b]), cap, len(seeds)]
                                  + patterns[b] + [x for pair in seeds for x in pair]))+'\n')
    return ''.join(out)


def read_records():
    results, events, hist, grows, jumps, words = {}, defaultdict(list), {}, [], [], {}
    for line in RECORDS.read_text().splitlines():
        kind, *parts = line.split()
        if kind == 'GAPHIST':
            key = tuple(map(int, parts[:3]))
            hist[key] = {int(k): int(v) for k, v in (x.split(':') for x in parts[3:])}
            continue
        row = list(map(int, parts))
        key = tuple(row[:3])
        if kind == 'RESULT':
            assert len(row) == len(RESULT_FIELDS) and key not in results
            results[key] = row
        elif kind == 'EVENT':
            events[key].append(row[3:])
        elif kind == 'GROW':
            grows.append(row)
        elif kind == 'JUMP':
            jumps.append(row)
        elif kind in ('GAPSOURCE', 'JUMPSOURCE', 'JUMPOUTPUT'):
            assert len(row[5:]) == row[4]
            words[(kind, key, row[3])] = row[5:]
        else:
            raise AssertionError(kind)
    expected = {(b, w, t) for b in CAPS for w in (3, 4)
                for t in range(1, b-(1 if w == 3 else 3), 2)}
    assert set(results) == set(events) == set(hist) == expected
    for key, row in results.items():
        assert row[3] == CAPS[key[0]]
        assert sum(hist[key].values()) == row[5]+1
        assert max(hist[key]) == row[7]
        assert max(e[1] for e in events[key]) == row[6]
    assert sum(r[8] for r in results.values()) == len(grows)
    assert sum(r[9] for r in results.values()) == len(jumps)
    return results, events, hist, grows, jumps, words


def frozen_event_inventory():
    rows = []
    for path in FROZEN:
        events = defaultdict(list)
        for line in path.read_text().splitlines():
            z = line.split()
            if z[0] == 'EVENT':
                row = list(map(int, z[1:]))
                events[tuple(row[:3])].append(row[3:])
        growth = Counter()
        for ev in events.values():
            for a, b in zip(ev, ev[1:]):
                if b[1] > a[1]:
                    growth[b[1]-a[1]] += 1
        rows.append({'source': str(path.relative_to(ROOT)),
                     'trajectories': len(events), 'growth_size_histogram': dict(growth)})
    assert [row['growth_size_histogram'] for row in rows] == [{1: 279}, {1: 560}]
    return rows


def episodes_for(key, events, result):
    out = []
    for level in range(1, result[6]+1):
        start = None
        for t, E, *_ in events:
            if E >= level and start is None:
                start = t
            if E < level and start is not None:
                out.append({'vertex': key, 'level': level, 'birth_time': start,
                            'last_matching_time': t-1, 'duration_states': t-start,
                            'right_censored': False})
                start = None
        if start is not None:
            out.append({'vertex': key, 'level': level, 'birth_time': start,
                        'last_matching_time': result[5], 'duration_states': result[5]+1-start,
                        'right_censored': True,
                        'stop_reason': 'undefined_next_map' if result[4] else 'time_cap'})
    return out


def independent_trace(key, reference, expected_events, saved_words, patterns):
    b, w, parameter = key
    S, walk = patterns[b], root_cycle(b)
    value, width, time = kernel(*key), w, 0
    events, captures, columns, gate_births = [], [], 0, []
    saved_times = {t for kind, k, t in saved_words if k == key and kind != 'JUMPOUTPUT'}
    if key == (515, 4, 437):
        saved_times.update((266, 294))
    previous_word = None
    while True:
        word = digits(value, width, b)
        E, M, actual, target, radial = observe(word, S, b)
        if not events or E != events[-1][1]:
            events.append([time, E, M, actual, target])
        if time == CAPS[b]:
            failure = 0
            break
        first = value+reverse(value, width, b)
        columns += width
        if first >= b**width:
            failure = time+1
            break
        next_value = first+reverse(first, width, b)+1
        columns += width
        next_word = digits(next_value, width+1, b)
        next_E, next_M, _, _, next_radial = observe(next_word, S, b)
        if next_E > E and E < width//2:
            row = walk[E % len(walk)]
            d, D = row['state'][1], row['target_state'][1]
            tail = word[E+1:width-E-1]
            phi = phi_integer(tail, b)
            assert actual == row['input_symbol']+(2*d-1)*(b//2)
            assert phi[3*d] == D
            assert E == 0 or walk[(E-1) % len(walk)]['second_sum'] != b-1
            gate_births.append([time, E, next_E, actual, ''.join(map(str, phi))])
        if time in saved_times:
            for kind in ('GAPSOURCE', 'JUMPSOURCE'):
                if (kind, key, time) in saved_words:
                    assert word == saved_words[kind, key, time]
            if ('JUMPOUTPUT', key, time+1) in saved_words:
                assert next_word == saved_words['JUMPOUTPUT', key, time+1]
            tail3 = word[3:width-3] if width >= 6 else []
            capture = {'vertex': key, 'initial_kernel_value': kernel(*key),
                       'source_time': time, 'source_width': width,
                       'source_digits_low_first': word, 'output_digits_low_first': next_word,
                       'source_exact_prefix': E, 'source_modular_prefix': M,
                       'output_exact_prefix': next_E, 'output_modular_prefix': next_M,
                       'source_radial_prefix_8': radial[:8], 'output_radial_prefix_8': next_radial[:8],
                       'tail_after_three_pairs_phi': phi_integer(tail3, b) if width >= 6 else None,
                       'source_fnv1a64_le32': digest(word), 'output_fnv1a64_le32': digest(next_word),
                       'independent_integer_ancestry_replayed_from_kernel': True}
            if previous_word is not None:
                capture['previous_word_fnv1a64_le32'] = digest(previous_word)
            if b in (147, 515) and next_E > E+1:
                assert radial[:3] == [b-3, b+4+b//2, b-11]
                assert capture['tail_after_three_pairs_phi'] == [1, 0, 0, 1, 0, 0]
                assert exterior_q(radial[:3], (1, 0, 0, 1, 0, 0), b).output_pairs == tuple(S[:3])
            captures.append(capture)
        previous_word = word
        value, width, time = next_value, width+1, time+1
    assert events == expected_events, key
    assert [failure, time, E, digest(word), columns] == [reference[i] for i in (4, 5, 11, 12, 13)], key
    return {'vertex': key, 'complete_trace_through_time': time, 'first_undefined_map_or_zero': failure,
            'every_prefix_change_and_final_checksum_matches': True,
            'Q_addition_columns_independently_replayed': columns,
            'growth_events_gate_checked_by_integer_tail_summary': gate_births,
            'captured_states': captures}


def build_report(records, patterns, inputs):
    results, events, hist, grows, jumps, words = records
    all_episodes = [ep for key, ev in events.items() for ep in episodes_for(key, ev, results[key])]
    summaries = []
    for b, cap in CAPS.items():
        walk = root_cycle(b)
        critical = [i for i, r in enumerate(walk) if r['second_sum'] == b-1]
        rows = [r for k, r in results.items() if k[0] == b]
        gap_hist = Counter()
        for k, h in hist.items():
            if k[0] == b:
                gap_hist.update(h)
        duration = []
        for level in range(1, max(r[6] for r in rows)+1):
            eps = [ep for ep in all_episodes if ep['vertex'][0] == b and ep['level'] == level]
            complete = [ep['duration_states'] for ep in eps if not ep['right_censored']]
            duration.append({'level': level, 'episodes': len(eps),
                             'completed_episodes': len(complete),
                             'right_censored_episodes': len(eps)-len(complete),
                             'earliest_birth_time': min(ep['birth_time'] for ep in eps),
                             'completed_duration_min': min(complete) if complete else None,
                             'completed_duration_median': statistics.median(complete) if complete else None,
                             'completed_duration_max': max(complete) if complete else None})
        summaries.append({'base': b, 'root_length': len(walk), 'time_cap': cap,
                          'critical_sites': critical, 'forbidden_repair_cuts': [i+1 for i in critical],
                          'qualifying_single_critical_valuation_three': b in (147, 515),
                          'complete_initial_kernel_count': len(rows),
                          'survivors_at_cap': sum(r[4] == 0 for r in rows),
                          'defined_source_states_observed': sum(gap_hist.values()),
                          'maximum_exact_prefix': max(r[6] for r in rows),
                          'modular_excess_histogram': dict(sorted(gap_hist.items())),
                          'growth_size_histogram': dict(Counter(r[6]-r[4] for r in grows if r[0] == b)),
                          'Q_addition_columns': sum(r[13] for r in rows),
                          'repair_gate_checks': sum(r[14] for r in rows),
                          'tail_first_carry_columns': sum(r[15] for r in rows),
                          'birth_duration_by_level': duration})

    # The full excess histogram has exactly one >1 state in each qualifying
    # base, so these saved witnesses identify every such state in those runs.
    horizon_diagnostics = []
    for b in (147, 515):
        bad = [(key, t) for kind, key, t in words if kind == 'GAPSOURCE' and key[0] == b]
        assert len(bad) == 1
        key, t = bad[0]
        assert sum(v for k, h in hist.items() if k[0] == b for gap, v in h.items() if gap > 1) == 1
        later = 2*len(patterns[b])+4-key[1]
        assert t > later
        horizon_diagnostics.append({'base': b, 'all_initial_kernels_checked': sum(k[0] == b for k in results),
                                    'all_states_through_each_prescribed_later_horizon_have_M_minus_E_at_most_one': True,
                                    'unique_later_counterexample_vertex': key, 'source_time': t,
                                    'this_vertex_graph_horizons': [later-1, later]})

    controls = sorted({key for _, key, _ in words}
                      | {(515, 4, 147), (515, 4, 225), (515, 4, 437)})
    independent = [independent_trace(key, results[key], events[key], words, patterns) for key in controls]
    assert len(controls) == 10
    losses = Counter(a[1]-z[1] for ev in events.values() for a, z in zip(ev, ev[1:]) if z[1] < a[1])
    assert set(losses) == {1}
    assert all(row[10] == -1 for row in results.values())
    assert all(not row['forbidden_repair_cuts'] or
               row['maximum_exact_prefix'] <= min(row['forbidden_repair_cuts'])
               for row in summaries)
    assert all(row[-1] == 1 for row in grows)
    return {'schema': 'short-kernel-birth-jumps-v1',
            'scope': 'bounded complete small-base controls; no prior census or broad larger-base sweep regenerated',
            'exact_prefix_symbol': 'E; compare with the periodic stationary word, up to actual source radius',
            'modular_prefix_symbol': 'M; radial pairs match S modulo m=(b-1)/2',
            'source_prefix_unit_growth_for_short_kernels_disproved': True,
            'short_kernel_M_minus_E_at_most_one_disproved': True,
            'critical_barrier_crossing_found': False,
            'new_full_S_entry_found': False,
            'horizon_qualified_M_minus_E_conjecture_proved': False,
            'uniform_maximum_prefix_bound_asserted': False,
            'ordinary_lychrel_construction_asserted': False,
            'frozen_event_inventory': frozen_event_inventory(),
            'run_summaries': summaries, 'result_fields': RESULT_FIELDS,
            'complete_results': list(results.values()),
            'events': [{'vertex': key, 'events': ev} for key, ev in events.items()],
            'growth_records_fields': ['base', 'initial_width', 'parameter', 'source_time',
                                     'source_E', 'source_M', 'output_E', 'source_defect_sum',
                                     'required_tail_first_carry', 'actual_tail_first_carry',
                                     'genuine_source_defect_exists'],
            'growth_records': grows, 'multiple_pair_jump_records': jumps,
            'prefix_loss_size_histogram': dict(losses),
            'qualifying_horizon_diagnostics': horizon_diagnostics,
            'all_five_pair_episodes': [ep for ep in all_episodes if ep['level'] == 5],
            'independent_integer_controls': independent,
            'independent_integer_complete_trajectory_count': len(independent),
            'input_sha256': hashlib.sha256(inputs.encode()).hexdigest(),
            'sources': {str(p.relative_to(ROOT)): sha(p) for p in
                        (CPP, Path(__file__), RECORDS, *FROZEN,
                         ROOT/'lychrelf/center_carry_summary.py',
                         ROOT/'lychrelf/auxiliary_stationary_rays.py',
                         ROOT/'docs/stationary-defect-repair-gate.md')}}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--review-only', action='store_true')
    args = parser.parse_args()
    patterns = {b: [r['input_symbol'] for r in root_cycle(b)] for b in CAPS}
    inputs = input_text(patterns)
    if not args.review_only:
        with tempfile.TemporaryDirectory(prefix='short-kernel-jumps-') as tmp:
            binary = str(Path(tmp)/'explore')
            subprocess.run(['g++', '-O3', '-std=c++17', str(CPP), '-o', binary], check=True)
            with RECORDS.open('w') as out:
                subprocess.run([binary], input=inputs, text=True, stdout=out, check=True)
    report = build_report(read_records(), patterns, inputs)
    REPORT.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'report': str(REPORT.relative_to(ROOT)),
                      'initial_kernels': sum(x['complete_initial_kernel_count'] for x in report['run_summaries']),
                      'observed_states': sum(x['defined_source_states_observed'] for x in report['run_summaries']),
                      'Q_addition_columns': sum(x['Q_addition_columns'] for x in report['run_summaries']),
                      'repair_gate_checks': sum(x['repair_gate_checks'] for x in report['run_summaries']),
                      'tail_carry_columns': sum(x['tail_first_carry_columns'] for x in report['run_summaries']),
                      'growth_events': len(report['growth_records']),
                      'multiple_pair_jumps': report['multiple_pair_jump_records'],
                      'independent_integer_traces': len(report['independent_integer_controls'])}, indent=2))


if __name__ == '__main__':
    main()
