"""Save exact first-exit languages and the all-base boundary counterfamily."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.plateau_backward_languages import (
    CAP, ambiguity_pair, bad, encoded, preimage, realize, shortest, six_state_detector,
)


def main():
    if sys.argv[1:] == ['--explore']:
        probes = []
        for base in (3, 4, 6, 10, 14, 26):
            current, stages = bad(base), []
            for delay in range(1, 8):
                for operation, alpha in (('F', 0), ('Z', 1)):
                    try:
                        current, counts = preimage(current, base, operation, alpha)
                    except RuntimeError as error:
                        status, product, subsets = error.args[0]
                        assert status in ('product cap', 'subset cap')
                        stages.append({'delay': delay, 'operation': operation,
                                       'complete': False, 'status': status,
                                       'product_states': product, 'subset_states': subsets})
                        break
                    stages.append({'delay': delay, 'operation': operation,
                                   'complete': True, 'counts': counts,
                                   'nonempty': bool(current[1])})
                if not stages[-1]['complete']:
                    break
            probes.append({'base': base, 'stages': stages})
        sources = ('lychrelf/plateau_backward_languages.py',
                   'scripts/certify_plateau_backward_languages.py')
        report = {'status': 'bounded_language_exploration_incomplete',
                  'state_cap': CAP, 'bases': probes,
                  'source_hashes': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
                  'universal_eventual_emptiness_asserted': False}
        path = ROOT/'results/plateau_backward_language_probe.json'
        path.write_text(json.dumps(report, indent=2)+'\n')
        print(json.dumps({'probe': str(path.relative_to(ROOT)), 'status': report['status']}))
        return
    if sys.argv[1:]:
        raise SystemExit('expected no argument or --explore')
    bases = []
    for base in (3, 4, 5, 6, 10, 14, 26, 1634):
        current = six_state_detector(base)
        detector = encoded(current)
        stages = []
        for step in range(1, 2 if base == 1634 else 4):
            if step > 1:
                current, counts = preimage(current, base, 'F', 0)
                stages.append({'delay': step, 'operation': 'F', 'alpha': 0,
                               'counts': counts, 'automaton': encoded(current)})
            current, counts = preimage(current, base, 'Z', 1)
            word = shortest(current, base)
            stages.append({'delay': step, 'operation': 'Z', 'alpha': 1,
                           'counts': counts, 'automaton': encoded(current),
                           'shortest_encoding': word, 'witness': realize(word, base)})
        bases.append({'base': base, 'exit_language': encoded(bad(base)),
                      'six_state_detector': detector, 'stages': stages})
    controls = [{'base': base, 'depth': depth, 'inputs': ambiguity_pair(base, depth),
                 'exits_after_one': [base % 2 == 0, base % 2 == 1]}
                for base in (3, 4, 5, 6, 10, 14, 26, 1634) for depth in (0, 1, 2, 7, 31)]
    sources = ('lychrelf/plateau_backward_languages.py',
               'scripts/certify_plateau_backward_languages.py',
               'docs/plateau-backward-languages.md')
    report = {'schema': 'plateau-backward-languages-v1', 'state_cap': CAP,
              'status': 'exact_finite_delay_languages_and_all_base_boundary_obstruction',
              'source_hashes': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
              'bases': bases, 'boundary_controls': controls,
              'all_base_six_state_detector_proved': True,
              'no_finite_boundary_decides_next_exit_proved': True,
              'infinite_plateau_asserted': False, 'new_ordinary_lychrel_asserted': False}
    payload = json.dumps(report, separators=(',', ':')).encode()
    path = ROOT/'results/plateau_backward_languages_certificate.json.gz'
    path.write_bytes(gzip.compress(payload, mtime=0))
    print(json.dumps({'certificate': str(path.relative_to(ROOT)), 'bases': len(bases),
                      'compressed_bytes': path.stat().st_size,
                      'sha256': sha256(path.read_bytes()).hexdigest()}))


if __name__ == '__main__':
    main()
