"""Audit candidate completeness and every recorded orbit using digit columns.

The transition oracle uses the complement-coordinate construction, not
the generator's integer core-map formula. Candidate completeness is checked
by scanning the independent full b+1 residue progression.
"""

import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def digit_oracle(word, base):
    """Apply the normalized map to a fixed-width least-first digit word."""
    complement = [base-1-digit for digit in word]
    width = len(word)
    t, carry = [], 1
    for i in range(width+1):
        column = carry
        if i < width:
            column += complement[i]
        if i >= 1:
            column += complement[width-i]
        carry, digit = divmod(column, base)
        t.append(digit)
    if carry:
        return 'central_outside_width'
    lower, carry = [], 0
    for left, right in zip(t, reversed(t)):
        carry, digit = divmod(left+right+carry, base)
        lower.append(digit)
    if carry == 0:
        return 'image_outside_width'
    assert carry == 1
    image = [base-1-digit for digit in lower]
    removed = 0
    while len(image) >= 2 and image[0] == 0 and image[-1] == base-1:
        image = image[1:-1]
        removed += 1
    return tuple(image), removed


def to_digits(value, base, width):
    result = []
    for _ in range(width):
        value, digit = divmod(value, base)
        result.append(digit)
    assert value == 0
    return tuple(result)


def permitted_last_digits(base):
    result, digit = set(), (base+1)//2
    while digit not in result:
        result.add(digit)
        digit = (digit+1)//2
    return result


def check_row(row, data, cycles, counts):
    if row['status'] == 'not_searched_candidate_budget':
        assert not row['outcomes']
        counts['skipped_rows'] += 1
        return
    base, width = row['base'], row['initial_width']
    records = row['outcomes']
    values = {record[0] for record in records}
    assert len(values) == len(records) == row['normalized_endpoint_checksum_candidates']
    allowed = permitted_last_digits(base)
    for value in range((-1)**width % (base+1), base**width, base+1):
        counts['full_checksum_progression_values_checked'] += 1
        if width < 2:
            continue
        low, high = value % base, value // base**(width-1)
        if low in allowed and high in (low-1, low):
            assert value in values, (base, width, value)
            values.remove(value)
    assert not values
    counts['complete_candidate_sets_verified'] += 1
    actual_counts = Counter()
    inverse_status = {v: k for k, v in data['status_codes'].items()}
    for value, steps, code, largest, cycle_id in records:
        word = to_digits(value, base, width)
        maximum = width
        seen = {}
        for step in range(steps):
            assert word not in seen
            seen[word] = step
            result = digit_oracle(word, base)
            assert not isinstance(result, str), (base, width, value, step)
            word, _ = result
            maximum = max(maximum, len(word))
            counts['independent_digit_map_steps'] += 1
        status = inverse_status[code]
        actual_counts[status] += 1
        assert maximum == largest
        if code in (0, 1):
            assert cycle_id is None
            assert digit_oracle(word, base) == status
            counts['independent_terminal_failures'] += 1
        elif code == 2:
            assert word in seen
            cycle = cycles[cycle_id]
            assert cycle['base'] == base
            assert steps-seen[word] == cycle['period_core_steps']
            expected = {to_digits(int(s['value']), base, s['width']) for s in cycle['cycle']}
            assert {state for state, index in seen.items() if index >= seen[word]} == expected
            counts['independent_cycle_entries'] += 1
        elif code == 3:
            assert steps == data['max_steps'] and word not in seen
            counts['unresolved_prefixes_verified'] += 1
        else:
            assert code == 4 and len(word) > data['max_orbit_width'] and word not in seen
            counts['unresolved_prefixes_verified'] += 1
    assert dict(actual_counts) == row['counts']
    if row['status'] == 'all_candidates_terminate':
        assert set(actual_counts) <= {'central_outside_width', 'image_outside_width'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, default=ROOT/'results/normalized_core_termination.json.gz')
    parser.add_argument('--output', type=Path, default=ROOT/'results/normalized_core_termination_validation.json')
    args = parser.parse_args()
    with gzip.open(args.input, 'rt', encoding='utf-8') as stream:
        data = json.load(stream)
    counts = Counter()
    cycles = {cycle['id']: cycle for cycle in data['cycles']}
    assert len(cycles) == len(data['cycles'])
    for cycle in cycles.values():
        base = cycle['base']
        states = cycle['cycle']
        gain = 0
        for i, state in enumerate(states):
            word = to_digits(int(state['value']), base, state['width'])
            target, absorbed = digit_oracle(word, base)
            following = states[(i+1) % len(states)]
            assert target == to_digits(int(following['value']), base, following['width'])
            assert absorbed == state['absorbed_pairs']
            gain += absorbed
            counts['independent_cycle_edges'] += 1
        assert len(states) == cycle['period_core_steps'] == 2*gain
        assert cycle['shell_gain'] == gain
    for row in data['rows']:
        check_row(row, data, cycles, counts)
        print(json.dumps({'base': row['base'], 'width': row['initial_width'],
                          'counts': dict(counts)}), flush=True)
    report = {'status': 'independent_normalized_core_termination_audit_passed',
              'source_sha256': sha256(args.input.read_bytes()).hexdigest(),
              'source': str(args.input.relative_to(ROOT)) if args.input.is_relative_to(ROOT) else str(args.input),
              'proof_document': 'docs/normalized-core-termination.md', **dict(counts),
              'scope': 'Every stored input outcome verified by complement digits; every completed candidate set checked against an independent full checksum progression. Skipped or capped cases are not exclusions.'}
    args.output.write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
