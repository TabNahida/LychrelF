#!/usr/bin/env python3
"""Finite controls of the all-positive-odd stationary defect repair theorem.

This verifies the local carry algebra exhaustively at selected root cycles,
then independently checks spatial interfaces, literal retained integers, and
two previously frozen short-kernel traces. It is not a new kernel census.
"""
from collections import Counter
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.auxiliary_stationary_rays import root_cycle
from lychrelf.center_carry_summary import (
    digit_summary, empty_summary, exterior_q, summary_from_digits, wrap_summary,
)

BASES = (5, 9, 13, 19, 49, 51, 147, 515)
TRACE = ROOT / 'results/valthree_carry_summary_collisions.json'
INTERVALS = ROOT / 'results/odd_interval_pulses_certificate.json.gz'
OUTPUT = ROOT / 'results/stationary_defect_repair_gate.json'


def code(phi):
    return ''.join(map(str, phi))


def witnesses(base):
    """Complete wrap closure, retaining an actual finite word per summary."""
    found = {empty_summary(): ()}
    for digit in range(base):
        found.setdefault(digit_summary(digit, base), (digit,))
    todo = list(found)
    for phi in todo:
        for pair in range(2*base-1):
            new = wrap_summary(pair, phi, base)
            if new not in found:
                low = min(pair, base-1)
                found[new] = (low,) + found[phi] + (pair-low,)
                todo.append(new)
    assert all(summary_from_digits(word, base) == phi for phi, word in found.items())
    return found


def root_facts(walk, base):
    m = base//2
    critical = []
    for k, row in enumerate(walk):
        a, d, e, f, pending = row['state']
        s, D = row['input_symbol'], row['target_state'][1]
        assert e == 1-a and f == 1-d and row['target_state'][0] == d
        assert not (row['class'] == 'C' and pending == 0)
        assert not (row['class'] == 'B' and pending == base-1)
        assert m <= s <= base-2 if d == 0 else base <= s <= 3*m
        assert base-1 <= row['second_sum'] <= 2*base-3 if d == 0 else 1 <= row['second_sum'] <= base-1
        if (row['class'], pending) in (('A', 0), ('D', base-1)):
            assert D == (1 if row['class'] == 'A' else 0)
            assert walk[k-1]['second_sum'] == base-1
        if row['second_sum'] == base-1:
            critical.append(k)
    return critical


def gate(walk, k, x, phi, base):
    row = walk[k % len(walk)]
    d = row['state'][1]
    previous_critical = k > 0 and walk[(k-1) % len(walk)]['second_sum'] == base-1
    return (not previous_critical
            and x == row['input_symbol'] + (2*d-1)*(base//2)
            and phi[3*d] == row['target_state'][1])


def local(walk, k, x, phi, base):
    """Unreduced carry equations, with retention enforced at the outer cut."""
    row = walk[k % len(walk)]
    a, d, e, f, pending = row['state']
    gamma, low = divmod(x+a, base)
    D = phi[3*gamma]
    actual_d, high = divmod(x+D, base)
    U = low+high
    E, low_out = divmod(U+e, base)
    F = phi[3*gamma+1+E]
    h = (U+F)//base
    retained = (actual_d == d and
                (k == 0 or walk[(k-1) % len(walk)]['second_sum'] != base-1 or h == f))
    actual_pending = pending+h-f
    # Invalid pending values can only appear after the critical phases;
    # in that case the retention condition has already rejected the row.
    if retained:
        assert 0 <= actual_pending < base
    output = low_out+actual_pending
    return {'retained': retained, 'output': output, 'gamma': gamma,
            'D': D, 'U': U, 'E': E, 'F': F, 'h': h,
            'actual_pending': actual_pending,
            'repair': retained and output == row['input_symbol']}


def realize(pairs, inner, base):
    low = [min(s, base-1) for s in pairs]
    high = [s-z for s, z in zip(pairs, low)]
    return low + list(inner) + high[::-1]


def integer_q(word, base):
    """Independent integer Q, with both reversals at the retained width."""
    width = len(word)
    value = sum(x*base**i for i, x in enumerate(word))
    reverse = sum(x*base**(width-1-i) for i, x in enumerate(word))
    v = value+reverse
    if v >= base**width:
        return None
    z, rv = v, 0
    for _ in range(width):
        z, digit = divmod(z, base)
        rv = rv*base+digit
    z = v+rv+1
    out = []
    for _ in range(width+1):
        z, digit = divmod(z, base)
        out.append(digit)
    assert z == 0
    return out


def pairs(word):
    return [word[i]+word[-1-i] for i in range(len(word)//2)]


def matching(word, stationary):
    return next((i for i, s in enumerate(pairs(word))
                 if s != stationary[i % len(stationary)]), len(word)//2)


def exhaustive_base(base):
    walk, ws = root_cycle(base), witnesses(base)
    critical = root_facts(walk, base)
    formal, attained, repairs = 0, 0, []
    formal_repairs, first_neutral, second_neutral = 0, 0, 0
    all_tables = list(itertools.product((0, 1), repeat=6))
    for k, row in enumerate(walk):
        s = row['input_symbol']
        for x in range(2*base-1):
            if x == s:
                continue
            for phi in all_tables:
                r = local(walk, k, x, phi, base)
                expected = gate(walk, k, x, phi, base)
                assert r['repair'] == expected, (base, k, x, phi, r)
                formal += 1
                if r['repair']:
                    formal_repairs += 1
                    assert x != base-1 and r['U'] != base-1
                    assert r['D'] == row['target_state'][1]
                    assert r['E'] == r['h'] == row['state'][1]
                if phi in ws:
                    attained += 1
                    first_neutral += x == base-1
                    second_neutral += r['U'] == base-1
                    if r['repair']:
                        repairs.append([k, x, code(phi)])
    assert formal_repairs == 32*(len(walk)-len(critical))

    # Compare the unreduced local equations against the independent spatial
    # wrapping implementation. All phases, all attainable tables, special
    # values at both carry thresholds and both proposed half-base gates.
    spatial, literal, sample_rows = 0, 0, []
    stationary = [row['input_symbol'] for row in walk]
    special_phases = {0, len(walk)-1}
    special_phases.update((i+j) % len(walk) for i in critical for j in (-1, 0, 1))
    special_phases.update(next(i for i, row in enumerate(walk) if row['class'] == c)
                          for c in {row['class'] for row in walk})
    for k, row in enumerate(walk):
        s, m = row['input_symbol'], base//2
        xs = sorted({0, base-1, 2*base-2, m-1, m, 3*m, 3*m+1,
                     s-1, s+1, s-m, s+m, s-m-1, s+m+1} & set(range(2*base-1)))
        for x in xs:
            if x == s:
                continue
            for phi, inner in sorted(ws.items()):
                prefix = stationary[:k]+[x]
                spatial_result = exterior_q(prefix, phi, base)
                expected = gate(walk, k, x, phi, base)
                actual = (spatial_result.defined
                          and list(spatial_result.output_pairs) == stationary[:k+1])
                assert actual == expected, (base, k, x, code(phi))
                spatial += 1
                if k in special_phases and x in {base-1, s+(2*row['state'][1]-1)*m}:
                    source = realize(prefix, inner, base)
                    output = integer_q(source, base)
                    assert (output is not None) == spatial_result.defined
                    if output is not None:
                        assert pairs(output)[:k+1] == list(spatial_result.output_pairs)
                    assert (output is not None and matching(output, stationary) >= k+1) == expected
                    literal += 1
                    if expected and len(sample_rows) < 5:
                        sample_rows.append({'phase': k, 'stationary_sum': s,
                                            'defect_sum': x, 'tail_phi': code(phi),
                                            'tail_digits': inner,
                                            'retained_source_width': len(source),
                                            'next_matching_pairs': matching(output, stationary)})
    serialized = json.dumps(repairs, separators=(',', ':')).encode()
    # At an exhausted odd-width source, there is no genuine defective pair.
    # The new pair at a forbidden cut has the wrong parity whenever the old
    # prefix is retained. This closes the temporal barrier's endpoint case.
    boundary_controls, retained_boundary_controls = 0, 0
    for site in critical:
        k = site+1
        for digit in range(base):
            source = realize(stationary[:k], [digit], base)
            output = integer_q(source, base)
            assert output is not None
            out_pairs = pairs(output)
            assert len(out_pairs) == k+1
            assert out_pairs != stationary[:k+1]
            if out_pairs[:k] == stationary[:k]:
                assert out_pairs[k] % 2 == 0 and stationary[k] % 2 == 1
                retained_boundary_controls += 1
            boundary_controls += 1
    return {'base': base, 'root_length': len(walk), 'critical_sites_zero_based': critical,
            'forbidden_repair_cuts': [i+1 for i in critical],
            'attainable_summaries': sorted(map(code, ws)),
            'formal_six_bit_cases': formal, 'formal_six_bit_repairs': formal_repairs,
            'attainable_cases': attained, 'attainable_repairs': len(repairs),
            'attainable_first_neutral_cases': first_neutral,
            'attainable_second_neutral_cases': second_neutral,
            'neutral_repairs': 0, 'spatial_cross_checks': spatial,
            'independent_integer_controls': literal,
            'independent_odd_center_barrier_controls': boundary_controls,
            'odd_center_barrier_retained_prefixes': retained_boundary_controls,
            'repair_records': repairs,
            'repair_records_compact_json_sha256': hashlib.sha256(serialized).hexdigest(),
            'literal_repair_examples': sample_rows}


def frozen_traces():
    data = json.loads(TRACE.read_text())
    base, walk = data['base'], root_cycle(data['base'])
    growth, doubling, retained, snapshots = [], 0, 0, []
    for row in data['records']:
        k, x = row['prefix_pairs'], row['first_unmatched_sum']
        phi = tuple(map(int, row['tail_phi']))
        r = local(walk, k, x, phi, base)
        expected = gate(walk, k, x, phi, base)
        assert expected == (row['next_prefix_pairs'] > k)
        assert r['retained'] == (row['next_prefix_pairs'] >= k)
        if r['retained']:
            retained += 1
            assert r['output'] == row['emitted_current_pair']
            a, d, e, f, pending = walk[k]['state']
            assert row['raw_source'] == [a, d, e, r['h'], pending+r['h']-f]
            if x != base-1 and r['U'] != base-1:
                s, D = walk[k]['input_symbol'], walk[k]['target_state'][1]
                assert (r['output']-s-2*(x-s)-(r['D']-D)) % (base-1) == 0
                doubling += 1
        if expected:
            growth.append({'label': row['label'], 'time': row['time'],
                           'prefix_pairs': k, 'next_prefix_pairs': row['next_prefix_pairs'],
                           'stationary_sum': walk[k]['input_symbol'], 'defect_sum': x,
                           'tail_phi': code(phi), 'D': r['D'],
                           'raw_source': row['raw_source']})
        if (row['label'] == 225 and 153 <= row['time'] <= 159
                or row['label'] == 147 and 161 <= row['time'] <= 162):
            snapshots.append({'label': row['label'], 'time': row['time'],
                              'prefix_pairs': k, 'defect_sum': x,
                              'repair_value': walk[k]['input_symbol']+(2*walk[k]['state'][1]-1)*(base//2),
                              'tail_phi': code(phi), 'D': r['D'], 'F': r['F'],
                              'retains_existing_prefix': r['retained'],
                              'emitted_current_pair': row['emitted_current_pair'],
                              'next_prefix_pairs': row['next_prefix_pairs'],
                              'next_first_unmatched_sum': row['next_first_unmatched_sum']})
    return {'source_records_checked': len(data['records']),
            'retaining_steps': retained, 'guarded_defect_doubling_checks': doubling,
            'prefix_growth_events': growth, 'selected_five_pair_transients': snapshots,
            'trajectory_continuation_or_new_kernel_census_performed': False}


def barrier_jump():
    previous = json.loads(gzip.decompress(INTERVALS.read_bytes()))
    control = next(row for row in previous['controls'] if row['base'] == 515)
    pattern = next(row for row in control['patterns'] if row['interval_lengths'] == [1])
    base, stationary = 515, control['patterns'][0]['intermediate_word']
    a, d, e, f, pending = pattern['predecessor_carries'][-1]
    assert (e, f, pending) == (0, 0, 1)
    parity = (base//2*sum(pattern['interval_lengths'])) % 2
    middle = (parity-a+base*d)//2
    source = realize(pattern['predecessor_word'], [middle], base)
    words = [source]
    for _ in range(2):
        words.append(integer_q(words[-1], base))
        assert words[-1] is not None
    prefixes = [matching(word, stationary) for word in words]
    assert prefixes == [0, 12, 120]
    assert pairs(words[1]) == pattern['intermediate_word']+[3]
    # Independently check the local gate at the first defect of the Q image.
    walk, k = root_cycle(base), prefixes[1]
    phi = summary_from_digits(words[1][k+1:len(words[1])-k-1], base)
    assert gate(walk, k, pairs(words[1])[k], phi, base)
    return {'base': base, 'frozen_interval_lengths': [1],
            'critical_site': 13, 'forbidden_repair_cut': 14,
            'source_pairs': pattern['predecessor_word'], 'source_middle': middle,
            'retained_widths': list(map(len, words)), 'matching_prefix_lengths': prefixes,
            'actual_Q_image_jump': 108,
            'radial_prefixes_first_16': [pairs(word)[:16] for word in words],
            'intermediate_defect_sum': pairs(words[1])[k],
            'intermediate_tail_phi': code(phi),
            'short_K3_or_K4_reachability_asserted': False,
            'generic_Q_image_unit_growth_bound_disproved': True}


def main():
    controls = [exhaustive_base(base) for base in BASES]
    report = {'schema': 'stationary-defect-repair-gate-v1',
              'theorem_scope': 'all stationary-positive odd bases; all finite retained tails',
              'gate': 'previous phase noncritical; x=S+(2d-1)*(b-1)/2; epsilon_d(tail)=D_star',
              'first_defect_required': True,
              'second_carry_condition_needed_at_repair': False,
              'source_or_second_neutral_repair_possible': False,
              'finite_checks_used_as_unbounded_proof': False,
              'short_kernel_horizon_nonentry_proved': False,
              'ordinary_lychrel_existence_asserted': False,
              'controls': controls, 'frozen_trace_checks': frozen_traces(),
              'actual_Q_image_barrier_jump': barrier_jump(),
              'sources': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in (Path(__file__), ROOT/'lychrelf/center_carry_summary.py',
                                    ROOT/'lychrelf/auxiliary_stationary_rays.py', TRACE, INTERVALS)}}
    OUTPUT.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'report': str(OUTPUT.relative_to(ROOT)),
                      'formal_cases': sum(c['formal_six_bit_cases'] for c in controls),
                      'attainable_cases': sum(c['attainable_cases'] for c in controls),
                      'spatial_checks': sum(c['spatial_cross_checks'] for c in controls),
                      'literal_controls': sum(c['independent_integer_controls'] for c in controls),
                      'odd_center_barrier_controls': sum(c['independent_odd_center_barrier_controls'] for c in controls),
                      'repairs_by_base': {c['base']: c['attainable_repairs'] for c in controls},
                      'trace_steps': report['frozen_trace_checks']['source_records_checked'],
                      'barrier_jump_prefixes': report['actual_Q_image_barrier_jump']['matching_prefix_lengths']},
                     indent=2))


if __name__ == '__main__':
    main()
