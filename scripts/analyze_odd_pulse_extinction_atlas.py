"""Compare the exact occupancy atlas with archived, independently replayed tails."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_pulse_extinction_atlas import advance, first_excursion_words, occupancy, terminal_excursion
from lychrelf.odd_pulse_logarithmic_transient import three_a_killer
from scripts.validate_odd_single_critical_depth import integer_columns

OUTPUT = ROOT/'results/odd_pulse_extinction_atlas_analysis.json'


def reference_successor(base, reference):
    c, d, p = reference
    m = base//2
    ranges = {(0, 0): (0, m), (0, 1): (m, 2*m-2), (1, 0): (2, m), (1, 1): (m, 2*m)}
    targets = []
    for D in (0, 1):
        pending = base*(1+d)-2*p-1+c-2*D
        lo, hi = ranges[d, D]
        if lo <= pending <= hi:
            targets.append((d, D, pending))
    assert len(targets) == 1
    return targets[0]


def archived_tails():
    family = json.loads((ROOT/'results/odd_pulse_scalar_validation.json').read_text())
    small = json.loads(gzip.decompress((ROOT/'results/odd_pulse_memory_certificate.json.gz').read_bytes()))
    result = []
    for record in family['records']:
        k = record['exponent']
        base = (1781**k-7)//2
        m = base//2
        reference = (0, 1, 2*m-2)
        trace = []
        for layer in record['trace']:
            c, d, p = reference
            trace.append({'phase': layer['phase'], 'reference': (c, d, p+d-c),
                          'values': list(map(int, layer['scalar_values']))})
            reference = reference_successor(base, reference)
        result.append({'name': f'family_k_{k}', 'base': base, 'trace': trace})
    for record in small['controls']:
        first = record['critical_phases'][0]
        trace = [{'phase': layer['phase']-first, 'reference': tuple(layer['reference']),
                  'values': sorted({row[3] for row in layer['states']})}
                 for layer in record['layers']]
        result.append({'name': f'base_{record["base"]}', 'base': record['base'], 'trace': trace})
    return result


def killer_hits(base, trace):
    m, hits = base//2, set()
    for layer in trace:
        t = layer['phase']
        c, d, r = layer['reference']
        values = layer['values']
        if t % 2 or c != d or not values:
            continue
        if c:
            r, values = 2*m-r, sorted(2*m-value for value in values)
        for value in values:
            for s in (2*(value-r)-m, 2*(value-r)+m):
                if s % 2 and set(values) <= {r+(s-m)//2, r+(s+m)//2}:
                    if three_a_killer(m, r, s)['applies']:
                        hits.add((t, 'D' if c else 'A', s, r))
    return [{'phase': t, 'model': model, 'discrepancy': str(s), 'reference_rho': str(r)}
            for t, model, s, r in sorted(hits)]


def analyze(tail):
    base, trace = tail['base'], tail['trace']
    m, labels, states, columns = base//2, [], [], []
    for layer, following in zip(trace, trace[1:]):
        t = layer['phase']
        c, d, _ = layer['reference']
        a, high = (c, 1-d) if t % 2 == 0 else (1-c, d)
        target_rho = following['reference'][2]
        D = (target_rho-a) % 2
        C = (target_rho-a-D)//2+base*high
        residue, state = occupancy(m, layer['values'])
        target = advance(m, residue, state, C)
        assert not target['first_boundary']
        next_residue, next_state = occupancy(m, following['values'])
        assert (target['residue'], target['state']) == (next_residue, next_state)
        labels.append(target['label'])
        states.append(state)
        columns.append({'phase': t, 'constant': str(C), 'residue': str(residue),
                        'occupancy': state, 'label': target['label']})
    assert trace[-1]['values'] == []
    excursion = terminal_excursion(states, labels)
    if excursion['initial_state'] == 'F':
        assert excursion['word'] in first_excursion_words(len(excursion['word']))
    return {'name': tail['name'], 'base_decimal': str(base),
            'extinction_phase': trace[-1]['phase'], 'processed_columns': len(columns),
            'three_a_d_hits': killer_hits(base, trace),
            'terminal_excursion': excursion, 'columns': columns}


def raw_counterexample(tail, analysis):
    base = tail['base']
    m = base//2
    reference = (0, 1, 2*m-2)
    states = {((0, 0, 1, f, 2*m-2+f), (1, 0, e, F, (m-1)//2-e+F))
              for f, e, F in product((0, 1), repeat=3)}
    saved, occurrences = [], 0
    for index, layer in enumerate(tail['trace']):
        actual = sorted({row[1][4]+row[1][2]-row[1][3] for row in states})
        assert actual == layer['values']
        occurrences += len(states)
        saved.append({'phase': layer['phase'], 'reference': list(layer['reference']),
                      'values_decimal': list(map(str, actual)), 'raw_stacks': len(states),
                      'raw_sha256': sha256(json.dumps(sorted(states), separators=(',', ':')).encode()).hexdigest()})
        if not states:
            break
        following = reference_successor(base, reference)
        c, d, p = reference
        output = base*(1+d)-p-1-following[1]
        targets = set()
        for stack in states:
            for inner_symbol, inner_target in integer_columns(base, stack[0], output):
                for _, outer_target in integer_columns(base, stack[1], inner_symbol):
                    targets.add((inner_target, outer_target))
        reference, states = following, targets
    assert not states and not analysis['three_a_d_hits']
    integer_columns.cache_clear()
    return {'name': tail['name'], 'base_decimal': str(base),
            'all_even_phases_and_all_containing_discrepancies_checked': True,
            'three_a_d_hits': [], 'raw_tail_replayed': True,
            'root_prefix_replayed': False,
            'raw_stack_occurrences': occurrences, 'trace': saved}


def main():
    tails = archived_tails()
    records = [analyze(tail) for tail in tails]
    controls = [raw_counterexample(tail, record) for tail, record in zip(tails, records)
                if tail['name'] in ('family_k_5', 'base_1455')]
    distinct = {record['base_decimal']: record for record in records}
    summary = {'archived_records': len(records), 'distinct_bases': len(distinct),
               'family_records': sum(record['name'].startswith('family') for record in records),
               'family_three_a_d_covered': sum(record['name'].startswith('family') and bool(record['three_a_d_hits']) for record in records),
               'small_records': sum(record['name'].startswith('base') for record in records),
               'small_three_a_d_covered': sum(record['name'].startswith('base') and bool(record['three_a_d_hits']) for record in records),
               'distinct_three_a_d_covered': sum(bool(record['three_a_d_hits']) for record in distinct.values()),
               'archived_columns_reclassified': sum(record['processed_columns'] for record in records),
               'maximum_terminal_excursion_length': max(len(record['terminal_excursion']['word']) for record in records),
               'terminal_word_counts_in_45_records': dict(sorted(Counter(record['terminal_excursion']['word'] for record in records).items())),
               'new_raw_counterexample_replays': len(controls),
               'new_raw_stack_occurrences': sum(record['raw_stack_occurrences'] for record in controls)}
    source_names = ('scripts/analyze_odd_pulse_extinction_atlas.py', 'lychrelf/odd_pulse_extinction_atlas.py',
                    'lychrelf/odd_pulse_logarithmic_transient.py', 'scripts/validate_odd_single_critical_depth.py',
                    'results/odd_pulse_scalar_validation.json', 'results/odd_pulse_memory_certificate.json.gz',
                    'docs/odd-pulse-memory.md', 'docs/odd-pulse-scalar-projection.md',
                    'docs/odd-pulse-logarithmic-transient.md', 'docs/odd-prime-power-families.md')
    result = {'schema': 'odd-pulse-extinction-atlas-analysis-v1',
              'status': 'archived_tail_atlas_comparison_passed',
              'uniform_tail_extinction_asserted': False,
              'uniform_exact_three_a_d_encounter_asserted': False,
              'uniform_five_column_terminal_excursion_bound_asserted': False,
              'new_full_range_scan_performed': False,
              'summary': summary, 'first_excursion_words_through_five': {str(n): first_excursion_words(n) for n in range(2, 6)},
              'records': records, 'counterexample_controls': controls,
              'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in source_names}}
    OUTPUT.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(summary, sort_keys=True))


if __name__ == '__main__':
    main()
