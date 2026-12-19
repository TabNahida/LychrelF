"""Validate the all-period congruences and search their exact progressions.

Candidate budgets apply separately to each fixed-width progression. A
skipped width is recorded as unsearched, never as a negative result.
"""

import argparse
from collections import Counter
import json
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from lychrelf.core_congruences import (
    candidate_values, minimum_modular_radius, return_progression,
    universal_radius_divisor,
)


def reverse_width(value, base, width):
    digits = []
    for _ in range(width):
        value, digit = divmod(value, base)
        digits.append(digit)
    assert value == 0
    result = 0
    for digit in digits:
        result = base*result + digit
    return result


def core_image(value, base, width):
    z = value + base*reverse_width(value, base, width) + base-1-base**width
    if not 0 <= z < base**(width+1):
        return None
    image = z+1+reverse_width(z, base, width+1)
    return image if 0 <= image < base**(width+1) else None


def scalar_outcome(value, base, width, radius):
    original, initial_width = value, width
    for _ in range(2*radius):
        value = core_image(value, base, width)
        if value is None:
            return 'intermediate_width_failure'
        width += 1
    target = (base**radius-1)*base**(initial_width+radius)+original*base**radius
    return 'return' if value == target else 'target_mismatch'


def validate_projection():
    checked = first_valid = second_valid = 0
    for base in range(2, 13):
        for width in range(5):
            for value in range(base**width):
                checked += 1
                image = core_image(value, base, width)
                if image is None:
                    continue
                first_valid += 1
                assert (image-(4*value-1)) % (base-1) == 0
                expected = 4*value-5 if width % 2 == 0 else 1
                assert (image-expected) % (base+1) == 0
                second = core_image(image, base, width+1)
                if second is not None:
                    second_valid += 1
                    assert (second-(-1)**width) % (base+1) == 0
    return {'bases': [2, 12], 'widths': [0, 4], 'input_cores_checked': checked,
            'valid_first_steps_checked': first_valid,
            'valid_second_steps_checked': second_valid}


def search_width(base, radius, width, max_candidates):
    candidates = candidate_values(base, radius, width)
    count = max(0, (candidates.stop-1-candidates.start)//candidates.step+1)
    row = {'base': base, 'radius': radius, 'width': width,
           'total_cores': base**width, 'candidate_count': count,
           'excluded_by_congruences': base**width-count,
           'progression': return_progression(base, radius, width)}
    if count > max_candidates:
        return {**row, 'status': 'not_searched_candidate_budget',
                'directly_checked': 0, 'witnesses': []}
    outcomes, witnesses = Counter(), []
    for value in candidates:
        outcome = scalar_outcome(value, base, width, radius)
        outcomes[outcome] += 1
        if outcome == 'return':
            assert radius % minimum_modular_radius(base, value) == 0
            least = next(r for r in range(1, radius+1)
                         if scalar_outcome(value, base, width, r) == 'return')
            digits = [(value // base**i) % base for i in reversed(range(width))]
            witnesses.append({'value': str(value), 'digits_most_first': digits,
                              'least_return_radius': least})
    return {**row, 'status': 'return_exists' if witnesses else 'no_return_at_this_width_and_radius',
            'directly_checked': count, 'outcomes': dict(outcomes), 'witnesses': witnesses}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bases', type=int, nargs='+', default=[14, 20, 24, 36])
    parser.add_argument('--radii', type=int, nargs='+', default=[3, 4, 5, 6])
    parser.add_argument('--max-width', type=int, default=6)
    parser.add_argument('--max-candidates', type=int, default=250000)
    parser.add_argument('--output', type=Path, default=Path('results/core_period_congruences.json'))
    args = parser.parse_args()
    if (any(b < 2 for b in args.bases) or any(r < 1 for r in args.radii)
            or args.max_width < 0 or args.max_candidates < 1):
        parser.error('invalid base, radius, width, or candidate budget')
    started = time.monotonic()
    validation = validate_projection()
    rows = []
    for base in args.bases:
        for radius in args.radii:
            group = [search_width(base, radius, width, args.max_candidates)
                     for width in range(args.max_width+1)]
            rows.extend(group)
            print(json.dumps({'base': base, 'radius': radius,
                              'directly_checked': sum(r['directly_checked'] for r in group),
                              'widths_completed': [r['width'] for r in group if r['directly_checked'] == r['candidate_count']],
                              'witnesses': sum(len(r['witnesses']) for r in group)}), flush=True)
    report = {'status': 'modular_projection_validated_and_bounded_search_completed',
              'proof_document': 'docs/core-period-congruences.md',
              'validation': validation,
              'universal_radius_divisors': {str(b): universal_radius_divisor(b) for b in args.bases},
              'max_candidates_per_width': args.max_candidates, 'rows': rows,
              'total_directly_checked': sum(r['directly_checked'] for r in rows),
              'elapsed_seconds': time.monotonic()-started,
              'scope': 'Universal necessary congruences; exact finite-width searches only where a row is complete. No new all-width exclusion or Lychrel construction follows from a negative bounded row.'}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
