"""Certify all-width plateau bounds in bases three and five."""
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.plateau_backward_languages import realize
from lychrelf.plateau_boundary_termination import build_batch, direct_plateau


def small_inputs(base, maximum_width, coarse_bound):
    profiles = []
    for width in range(maximum_width+1):
        histogram, records = {}, []
        longest, witness, trace = -1, None, None
        for pairs in product(range(2*base-1), repeat=width//2):
            for center in range(base) if width % 2 else (None,):
                word = [*pairs, 2*base-1 if center is None else 2*base+center]
                value, size = realize(word, base)
                initial, path = value, [[value, size]]
                while True:
                    output = direct_plateau(value, size, base)
                    if output is None:
                        break
                    value, size = output
                    path.append([value, size])
                    assert len(path)-1 <= coarse_bound
                steps = len(path)-1
                histogram[steps] = histogram.get(steps, 0)+1
                records.append([word, steps])
                if steps > longest:
                    longest, witness, trace = steps, initial, path
        profiles.append({'width': width, 'radial_classes': len(records),
                         'exit_time_histogram': {str(k): v for k, v in sorted(histogram.items())},
                         'maximum_successful_steps': longest,
                         'witness': [witness, width], 'witness_trace': trace})
    return profiles


def main():
    batches = [build_batch(base) for base in (3, 4, 5, 6, 7, 8, 10, 14, 26)]
    for batch in batches:
        if batch['status'] == 'empty_recurrent_core':
            batch['small_inputs'] = small_inputs(batch['base'], batch['arbitrary_input_minimum_width']-1,
                                                batch['coarse_all_width_step_bound'])
            batch['all_width_step_bound'] = max(batch['wide_arbitrary_step_bound'],
                max(row['maximum_successful_steps'] for row in batch['small_inputs']))
    assert [(b['base'], b['all_width_step_bound']) for b in batches if b['status'] == 'empty_recurrent_core'] == [(3, 17), (5, 14)]
    source_names = ('lychrelf/plateau_boundary_termination.py',
                    'lychrelf/plateau_backward_languages.py', 'lychrelf/binary_overflow_schedule.py',
                    'scripts/certify_plateau_boundary_termination.py',
                    'docs/plateau-boundary-termination.md')
    result = {'schema': 'plateau-boundary-termination-v1',
              'source_hashes': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in source_names},
              'batches': batches, 'all_width_plateau_termination_bases': [3, 5],
              'edge_realizability_asserted': False,
              'ordinary_reverse_add_termination_asserted': False,
              'base1634_trajectory_extended': False,
              'state_cap_increases': False}
    payload = gzip.compress(json.dumps(result, separators=(',', ':')).encode(), mtime=0)
    path = ROOT/'results/plateau_boundary_termination_certificate.json.gz'
    path.write_bytes(payload)
    print(json.dumps({'certificate': str(path.relative_to(ROOT)), 'bytes': len(payload),
                      'all_width_bounds': [[3, 17], [5, 14]], 'sha256': sha256(payload).hexdigest()}))


if __name__ == '__main__':
    main()
