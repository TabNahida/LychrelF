"""Record stronger guard inversions that hit the unchanged state budget."""
from hashlib import sha256
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_core_descent import unsafe, inverse_core_stage


def run(base, guards, itinerary):
    current, stages = unsafe(base, guards), []
    for phase, last in enumerate(itinerary):
        try:
            current, stage = inverse_core_stage(current, base, last)
        except RuntimeError as error:
            return {'base': base, 'guards': guards, 'reverse_source_itinerary': itinerary,
                    'status': 'state_cap_incomplete', 'first_incomplete_phase': phase,
                    'reason': error.args[0], 'completed_stages': stages}
        stages.append({'original_last_digit': last,
                       'lower_counts': stage['lower_inverse']['counts'],
                       'upper_counts': stage['upper_inverse']['counts'],
                       'head_unminimized': stage['prepend_zero_inverse']['unminimized_states'],
                       'head_reduced': len(current[0])})
        if not current[1]:
            return {'base': base, 'guards': guards, 'status': 'empty_preimage', 'completed_stages': stages}
    return {'base': base, 'guards': guards, 'status': 'completed_nonempty', 'completed_stages': stages}


def main():
    records = [run(3, 9, [2, 1]+[1]*14), run(5, 6, [3, 2, 1]+[1]*7)]
    assert [r['status'] for r in records] == ['state_cap_incomplete']*2
    assert records[0]['reason'] == ('head cap', 20005)
    assert records[1]['reason'] == ('subset cap', 18541, 20000)
    result = {'schema': 'odd-core-descent-probe-v1', 'state_cap': 20000,
              'incomplete_batches_used_as_empty_languages': False, 'batches': records,
              'source_hashes': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in
                               ('scripts/probe_odd_core_descent.py', 'lychrelf/odd_core_descent.py',
                                'lychrelf/plateau_backward_languages.py')}}
    (ROOT/'results/odd_core_descent_probe.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'statuses': [r['status'] for r in records], 'reasons': [r['reason'] for r in records]}))

if __name__ == '__main__':
    main()
