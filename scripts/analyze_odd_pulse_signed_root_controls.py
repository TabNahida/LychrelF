"""Targeted signed-root locations and hypothetical raw-window controls.

Formal memory after an archived extinction is not an actual pulse trajectory.
No large range scan or complete large-family root word is performed.
"""
from hashlib import sha256
from itertools import product
from pathlib import Path
import argparse
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_prime_power_families import family_member
from scripts.validate_odd_single_critical_depth import integer_columns


def successor(base, current):
    c, d, p = current
    m = base//2
    ranges = {(0, 0): (0, m), (0, 1): (m, 2*m-2), (1, 0): (2, m), (1, 1): (m, 2*m)}
    targets = []
    for D in (0, 1):
        pp = base*(1+d)-2*p-1+c-2*D
        lo, hi = ranges[d, D]
        if lo <= pp <= hi:
            targets.append((d, D, pp))
    assert len(targets) == 1
    return targets[0]


def formal_reference(base, stop):
    """Continue only the reference and no-switch cocycle, not any raw tail."""
    m, current, s, records = base//2, (0, 1, base-3), 1, {}
    for phase in range(2, stop+1):
        c, d, p = current
        following = successor(base, current)
        r = p+d-c
        rn = following[2]+following[1]-following[0]
        a, high = (c, 1-d) if phase % 2 == 0 else (1-c, d)
        D = (rn-a) % 2
        C = (rn-a-D)//2+base*high
        records[phase] = {'phase': phase, 'reference': [c, d, r],
                          'formal_no_switch_memory': s,
                          'formal_residue': ((2*r+m+s)//2) % m, 'constant': C}
        epsilon = 1-2*d if phase % 2 == 0 else c+following[1]-1
        s, current = -s+2*epsilon, following
    return records


def full_fibers(base, values):
    return {(a, d, e, f, value-e+f) for value in values
            for a, d, e, f in product((0, 1), repeat=4)
            if 0 <= value-e+f < base}


def propagate(base, references, states, start, stop):
    """Exact one-row raw propagation under the proved two-symbol alphabet."""
    m = base//2
    counts, first_boundary, first_exception = [len(states)], None, None
    row_occurrences = len(states)
    for phase in range(start, stop):
        C = references[phase]['constant']
        targets = set()
        for row in states:
            for output in (C, C+m):
                # This independent digit inequality avoids unnecessary 16-bit-case loops.
                if 0 <= output-row[4] < base:
                    targets.update(target for _, target in integer_columns.__wrapped__(base, row, output))
        states = targets
        counts.append(len(states))
        row_occurrences += len(states)
        values = {row[4]+row[2]-row[3] for row in states}
        if first_boundary is None and values & {-1, 0, 2*m, base}:
            first_boundary = phase+1
        if first_exception is None and values & {-1, base}:
            first_exception = phase+1
        if not states:
            break
    return {'start_phase': start, 'requested_stop_phase': stop,
            'final_phase': start+len(counts)-1, 'nonempty_at_stop': bool(states),
            'raw_row_counts': counts, 'raw_row_occurrences': row_occurrences,
            'first_target_boundary_phase': first_boundary,
            'first_target_exceptional_phase': first_exception,
            'final_frontier_sha256': sha256(json.dumps(sorted(states), separators=(',', ':')).encode()).hexdigest(),
            'first_final_raw_row': list(min(states)) if states else None}


def signed_visit(base, length, critical_a):
    half = length//2
    positive, negative = (-critical_a) % length, (half-critical_a) % length
    phase, sign = (positive, 1) if positive < half else (negative, -1)
    assert 3 <= phase <= half-3
    assert 3*pow(-2, phase, 2*base+7) % (2*base+7) == (-10*sign) % (2*base+7)
    return {'phase_decimal': str(phase), 'sign': sign, 'parity': phase % 2,
            'J_relative_decimal': str(half-2), 'modular_visit_identity_checked': True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=ROOT/'results/odd_pulse_signed_root_controls.json')
    args = parser.parse_args()
    small = json.loads(gzip.decompress((ROOT/'results/odd_pulse_memory_certificate.json.gz').read_bytes()))['controls']
    family = json.loads((ROOT/'results/odd_pulse_scalar_validation.json').read_text())['records']
    records = {}
    for row in family:
        member = family_member(row['exponent'])
        visit = signed_visit(member['base'], member['root_length'], member['critical_A_phase'])
        phase = int(visit['phase_decimal'])
        assert phase > row['extinction_phase']
        records[member['base']] = {'base_decimal': str(member['base']), 'family_exponent': row['exponent'],
                                  'visit': visit, 'archived_actual_tail_extinction_phase': row['extinction_phase'],
                                  'visit_is_after_archived_extinction': True,
                                  'formal_memory_at_visit': None,
                                  'formal_memory_not_computed_reason': 'No astronomical reference prefix is enumerated.'}
    small_details = []
    for row in small:
        base, m = row['base'], row['base']//2
        critical_a = row['critical_phases'][1 if row['complement_first_site'] else 0]
        visit = signed_visit(base, row['pair_count'], critical_a)
        phase, J = int(visit['phase_decimal']), int(visit['J_relative_decimal'])
        death = row['extinction_phase']-row['critical_phases'][0]
        assert phase > death
        references = formal_reference(base, J)
        expected = [0, 0, 1] if visit['sign'] == 1 else [1, 1, 2*m-1]
        assert references[phase]['reference'] == expected
        restarted = []
        for radius in (0, 1, 2, 4, 8, 16, 32, 64):
            start, stop = max(2, phase-radius), min(J, phase+radius+1)
            q = references[start]['formal_residue']
            values = sorted({q, q+m} & set(range(1, 2*m)))
            control = propagate(base, references, full_fibers(base, values), start, stop)
            control.update({'radius': radius, 'source_formal_residue': q, 'source_values': values,
                            'source_is_hypothetical_full_first_carries_and_raw_fibers': True,
                            'source_root_reachability_asserted': False})
            restarted.append(control)
        details = {'base': base, 'visit': visit, 'archived_actual_tail_extinction_phase': death,
                   'formal_at_visit': references[phase], 'formal_at_previous_phase': references[phase-1],
                   'formal_reference_columns': len(references),
                   'formal_reference_trace_sha256': sha256(json.dumps(references, sort_keys=True, separators=(',', ':')).encode()).hexdigest(),
                   'formal_continuation_is_actual_tail_asserted': False,
                   'restarted_formal_residue_windows': restarted}
        if phase % 2 == 0:
            edge_residues = [1, 2] if visit['sign'] == 1 else [m-1, m-2]
            details['even_visit_edge_residue_controls'] = []
            for q in edge_residues:
                control = propagate(base, references, full_fibers(base, (q, q+m)), phase-1, J)
                control['source_residue'] = q
                details['even_visit_edge_residue_controls'].append(control)
        else:
            stop = min(J, phase+64)
            interior = propagate(base, references, full_fibers(base, range(1, 2*m)), phase-1, stop)
            boundary = propagate(base, references, full_fibers(base, (-1, 0, 2*m, base)), phase-1, stop)
            assert interior['raw_row_counts'][0]+boundary['raw_row_counts'][0] == 16*base
            details['odd_visit_unrestricted_raw_window'] = {
                'source': 'every legal raw row (a,d,e,f,p) with four carry bits and 0<=p<base',
                'initial_raw_rows': 16*base, 'forward_column_cap': 65,
                'interior_initial_component': interior, 'boundary_initial_component': boundary,
                'components_may_overlap_after_the_first_column': True,
                'complete_union_extinct': not interior['nonempty_at_stop'] and not boundary['nonempty_at_stop'],
                'complete_union_extinction_phase': max(interior['final_phase'], boundary['final_phase'])
                    if not interior['nonempty_at_stop'] and not boundary['nonempty_at_stop'] else None,
                'source_root_reachability_asserted': False}
        small_details.append(details)
        existing = records.setdefault(base, {'base_decimal': str(base)})
        existing.update({'visit': visit, 'archived_actual_tail_extinction_phase': death,
                         'visit_is_after_archived_extinction': True,
                         'formal_memory_at_visit': references[phase]['formal_no_switch_memory'],
                         'formal_memory_not_computed_reason': None})
    odd = [row['odd_visit_unrestricted_raw_window'] for row in small_details if 'odd_visit_unrestricted_raw_window' in row]
    summary = {'distinct_archived_bases': len(records), 'small_complete_formal_reference_controls': len(small_details),
               'large_family_location_controls_including_overlap': len(family),
               'signed_visits_after_archived_extinction': sum(r['visit_is_after_archived_extinction'] for r in records.values()),
               'small_even_visits': sum(r['visit']['parity'] == 0 for r in small_details),
               'small_odd_visits': len(odd),
               'formal_residue_restarted_windows': sum(len(r['restarted_formal_residue_windows']) for r in small_details),
               'all_small_radius16_formal_windows_empty': all(not next(w for w in r['restarted_formal_residue_windows'] if w['radius']==16)['nonempty_at_stop'] for r in small_details),
               'odd_unrestricted_raw_windows_empty': sum(r['complete_union_extinct'] for r in odd),
               'small_minimum_visit_minus_archived_extinction': min(int(r['visit']['phase_decimal'])-r['archived_actual_tail_extinction_phase'] for r in small_details)}
    source_names = ('scripts/analyze_odd_pulse_signed_root_controls.py',
                    'results/odd_pulse_memory_certificate.json.gz', 'results/odd_pulse_scalar_validation.json',
                    'lychrelf/odd_prime_power_families.py', 'scripts/validate_odd_single_critical_depth.py',
                    'docs/odd-pulse-root-visit-occupancy.md', 'docs/odd-pulse-lifted-memory.md',
                    'docs/odd-pulse-extinction-atlas.md')
    result = {'schema': 'odd-pulse-signed-root-controls-v1', 'status': 'targeted_signed_root_controls_completed',
              'uniform_root_window_extinction_asserted': False, 'formal_cocycle_after_extinction_is_actual_asserted': False,
              'new_root_to_seed_replay_performed': False, 'large_root_cycles_enumerated': False,
              'new_large_range_scan_performed': False, 'ordinary_lychrel_existence_asserted': False,
              'summary': summary, 'visit_records': [records[b] for b in sorted(records)],
              'small_reference_and_window_controls': small_details,
              'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in source_names}}
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(summary, sort_keys=True))


if __name__ == '__main__':
    main()
