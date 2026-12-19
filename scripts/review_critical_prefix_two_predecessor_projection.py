#!/usr/bin/env python3
"""Independent finite controls of the first-critical two-row projection.

Only reference root cycles are imported. Both inverse rows are rebuilt from
raw digit equations, retaining every carry choice and terminal state. No
producer, bit-language, height filter, or projection helper is imported.
"""
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import positive_odd_base, root_cycle

ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))
SCRIPT = 'scripts/review_critical_prefix_two_predecessor_projection.py'
REPORT = 'results/critical_prefix_two_predecessor_projection_review.json'
SOURCES = [
    SCRIPT,
    'docs/critical-prefix-two-predecessor-projection.md',
    'scripts/verify_critical_prefix_two_predecessor_projection.py',
    'results/critical_prefix_two_predecessor_projection.json',
    'lychrelf/auxiliary_stationary_rays.py',
]


def check(base):
    walk = root_cycle(base)
    critical = next((i for i, row in enumerate(walk)
                     if row['second_sum'] == base - 1), None)
    if critical is None:
        return None
    half = base // 2
    length = critical + 2
    unequal_run = 0
    while critical - unequal_run - 1 >= 0:
        state = walk[critical - unequal_run - 1]['state']
        if state[0] == state[1]:
            break
        unequal_run += 1
    target = tuple(row['input_symbol'] for row in walk[:length])
    sign = 2 * walk[critical]['state'][0] - 1

    @lru_cache(None)
    def inverse(state, output):
        """Solve one row without a strip, bit, or carry-alignment assumption."""
        a, d, e, f, pending = state
        answer = set()
        for A, D, E, F in product((0, 1), repeat=4):
            twice = output - pending - a - D - e + base * (A + d + E)
            if twice % 2:
                continue
            symbol = twice // 2
            u = symbol + a - base * A
            v = symbol + D - base * d
            low = u + v + e - base * E
            high = u + v + F - base * f
            if (0 <= symbol <= 2 * base - 2 and
                    all(0 <= digit < base for digit in (u, v, low, high))):
                assert low + pending == output
                answer.add((symbol, (A, D, E, F, high)))
        return tuple(sorted(answer))

    layers = [set(product(ROOTS, repeat=2))]
    edges = []
    for output in target:
        records = {}
        following = set()
        for inner, outer in layers[-1]:
            choices = set()
            for middle, inner_next in inverse(inner, output):
                for _, outer_next in inverse(outer, middle):
                    choices.add((middle, (inner_next, outer_next)))
            records[inner, outer] = choices
            following.update(state for _, state in choices)
        edges.append(records)
        layers.append(following)

    # Every final raw state accepts. Backward suffix sets project onto C
    # while preserving consistency of both carry rows through every phase.
    suffixes = {state: {()} for state in layers[-1]}
    for records in reversed(edges):
        suffixes = {
            state: {(symbol,) + tail
                    for symbol, following in choices
                    for tail in suffixes[following]}
            for state, choices in records.items()
        }
    actual = set().union(*suffixes.values())

    expected = {target}

    def add(changes):
        word = list(target)
        for position, amount in changes:
            word[position] += amount
        expected.add(tuple(word))

    for change_last in (False, True):
        changes = [(critical - 1, sign * half), (critical, sign * half)]
        if change_last:
            changes.append((critical + 1, sign * half))
        add(changes)
    for position in range(critical - unequal_run - 1, critical - 1):
        amount = (2 * walk[position]['state'][1] - 1) * half
        for ending in ([], [(critical, sign * half)],
                       [(critical, sign * half), (critical + 1, sign * half)]):
            add([(position, amount)] + ending)

    assert len(expected) == 3 * (unequal_run + 1)
    assert actual == expected, (base, actual - expected, expected - actual)
    return {
        'base': base,
        'first_critical_index': critical,
        'critical_class': 'A' if sign == -1 else 'D',
        'preceding_unequal_run': unequal_run,
        'target_prefix': target,
        'projected_word_count': len(actual),
        'projected_words': sorted(actual),
        'reachable_raw_product_states_by_phase': [len(layer) for layer in layers],
        'reachable_raw_product_states': sum(map(len, layers)),
        'exact_language_equality': True,
    }


def main():
    controls = []
    for base in list(range(7, 502, 2)) + [515, 767, 2555]:
        if positive_odd_base(base):
            row = check(base)
            if row is not None:
                controls.append(row)
    totals = {
        'bases': len(controls),
        'projected_words': sum(row['projected_word_count'] for row in controls),
        'reachable_raw_product_states': sum(
            row['reachable_raw_product_states'] for row in controls),
    }
    assert totals == {'bases': 22, 'projected_words': 147,
                      'reachable_raw_product_states': 14170}
    result = {
        'status': 'independent_critical_prefix_two_row_projection_verified',
        'scope': 'all critical stationary-positive odd bases 7..501, plus 515, 767, 2555',
        'producer_imported': False,
        'producer_results_used_to_compute_or_select_languages': False,
        'shared_reference_cycle_provider': 'lychrelf.auxiliary_stationary_rays',
        'both_inverse_rows_rebuilt_from_raw_digit_equations': True,
        'height_or_carry_alignment_filter_used': False,
        'all_terminal_raw_states_accept': True,
        'complete_projected_languages_compared': True,
        'unbounded_theorem_proved_by_this_finite_check': False,
        'compatible_two_map_finite_tail_asserted': False,
        'short_kernel_return_exclusion_asserted': False,
        'totals': totals,
        'controls': controls,
        'source_sha256': {
            name: sha256((ROOT / name).read_bytes()).hexdigest()
            for name in SOURCES
        },
    }
    (ROOT / REPORT).write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'status': result['status'], 'totals': totals}))


if __name__ == '__main__':
    main()
