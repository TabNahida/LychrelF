"""Follow every endpoint/checksum candidate in bounded initial core widths.

Whole trajectories may leave that width bound. Save one outcome per input
in a compressed artifact; failure-based conclusions impose no period cap.
"""

import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.normalized_core_search import (
    candidate_count, explore_normalized_core, normalized_candidates,
)


STATUS = {'central_outside_width': 0, 'image_outside_width': 1,
          'normalized_cycle_found': 2, 'unresolved_step_limit': 3,
          'unresolved_width_limit': 4}


def cycle_key(cycle):
    values = tuple((entry['width'], int(entry['value'])) for entry in cycle)
    first = min(range(len(values)), key=values.__getitem__)
    return values[first:]+values[:first]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bases', type=int, nargs='+', default=[2, 14, 20, 24, 26, 36])
    parser.add_argument('--max-initial-width', type=int, default=7)
    parser.add_argument('--max-candidates', type=int, default=1000000)
    parser.add_argument('--max-steps', type=int, default=1024)
    parser.add_argument('--max-orbit-width', type=int, default=2048)
    parser.add_argument('--output', type=Path, default=ROOT/'results/normalized_core_termination.json.gz')
    args = parser.parse_args()
    if (any(b < 2 for b in args.bases) or args.max_initial_width < 0
            or min(args.max_candidates, args.max_steps, args.max_orbit_width) < 1):
        parser.error('invalid base, width, or resource bound')
    rows, cycles, cycle_indexes = [], [], {}
    started = time.monotonic()
    for base in args.bases:
        for width in range(args.max_initial_width+1):
            count = candidate_count(base, width)
            row = {'base': base, 'initial_width': width, 'total_fixed_width_cores': base**width,
                   'normalized_endpoint_checksum_candidates': count}
            if count > args.max_candidates:
                rows.append({**row, 'status': 'not_searched_candidate_budget', 'outcomes': []})
                continue
            outcomes, counts, depths = [], Counter(), Counter()
            deepest = None
            largest_width = 0
            for value in normalized_candidates(base, width):
                result = explore_normalized_core(value, base, width,
                            max_steps=args.max_steps, max_width=args.max_orbit_width)
                status = result['status']
                counts[status] += 1
                depths[result['steps_completed']] += 1
                largest_width = max(largest_width, result['maximum_visited_width'])
                cycle_id = None
                if status == 'normalized_cycle_found':
                    key = (base, cycle_key(result['cycle']))
                    if key not in cycle_indexes:
                        cycle_indexes[key] = len(cycles)
                        cycles.append({'id': len(cycles), 'base': base,
                                       'period_core_steps': result['period_core_steps'],
                                       'ordinary_reverse_add_period': result['ordinary_reverse_add_period'],
                                       'shell_gain': result['shell_gain'],
                                       'cycle': result['cycle']})
                    cycle_id = cycle_indexes[key]
                outcomes.append([value, result['steps_completed'], STATUS[status],
                                 result['maximum_visited_width'], cycle_id])
                if deepest is None or result['steps_completed'] > deepest['result']['steps_completed']:
                    deepest = {'initial_value': str(value), 'result': result}
            assert len(outcomes) == count
            row.update({'status': ('all_candidates_terminate' if not any(s in counts for s in
                       ('normalized_cycle_found', 'unresolved_step_limit', 'unresolved_width_limit'))
                       else 'bounded_orbits_classified'),
                        'counts': dict(counts), 'depth_histogram': dict(sorted(depths.items())),
                        'maximum_visited_width': largest_width,
                        'deepest_example': deepest, 'outcomes': outcomes})
            rows.append(row)
            print(json.dumps({k: v for k, v in row.items()
                              if k not in ('outcomes', 'deepest_example', 'depth_histogram')}), flush=True)
    report = {'experiment': 'normalized_core_termination',
              'proof_document': 'docs/normalized-core-termination.md',
              'max_initial_width': args.max_initial_width, 'max_steps': args.max_steps,
              'max_orbit_width': args.max_orbit_width, 'max_candidates_per_width': args.max_candidates,
              'outcome_columns': ['initial_value', 'steps_completed', 'status_code',
                                  'maximum_visited_width', 'cycle_id_or_null'],
              'status_codes': STATUS, 'rows': rows, 'cycles': cycles,
              'elapsed_seconds': time.monotonic()-started,
              'scope': 'Complete bounded initial-width candidate sets where recorded. An all-termination row excludes every normalized core cycle touching that width, without bounding its period or later width. Capped or skipped rows remain unresolved. Core equations alone do not certify Lychrel numbers.'}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    encoded = json.dumps(report, separators=(',', ':'))+'\n'
    if args.output.suffix == '.gz':
        with gzip.open(args.output, 'wt', encoding='utf-8') as stream:
            stream.write(encoded)
    else:
        args.output.write_text(encoded, encoding='utf-8')
    summary = {k: v for k, v in report.items() if k not in ('rows', 'cycles')}
    summary['full_outcome_archive'] = str(args.output.relative_to(ROOT)) if args.output.is_relative_to(ROOT) else str(args.output)
    summary['rows'] = [{k: v for k, v in row.items() if k != 'outcomes'} for row in rows]
    summary['cycles'] = cycles
    target = args.output.with_suffix('') if args.output.suffix == '.gz' else args.output.with_name(args.output.stem+'_summary.json')
    target.write_text(json.dumps(summary, indent=2)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
