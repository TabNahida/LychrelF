#!/usr/bin/env python3
"""Literal integer controls for second-pair drift on a persistent Q head."""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = 'scripts/verify_odd_persistent_head_second_pair.py'
PAPER = 'docs/odd-persistent-head-second-pair.md'
REPORT = 'results/odd_persistent_head_second_pair.json'


def digits(value, width, base):
    answer = []
    for _ in range(width):
        value, digit = divmod(value, base)
        answer.append(digit)
    assert value == 0
    return answer


def reverse(value, width, base):
    answer = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        answer = answer * base + digit
    assert value == 0
    return answer


def value_of(word, base):
    return sum(digit * base**i for i, digit in enumerate(word))


def q(value, width, base):
    first = value + reverse(value, width, base)
    if first >= base**width:
        return None
    return first + reverse(first, width, base) + 1, width + 1


def radial(value, width, base):
    word = digits(value, width, base)
    return [word[i] + word[-1-i] for i in range(width // 2)]


def columns(value, width, base):
    source = digits(value, width, base)
    first, carry = [], [0]
    for left, right in zip(source, reversed(source)):
        outgoing, digit = divmod(left + right + carry[-1], base)
        carry.append(outgoing)
        first.append(digit)
    assert carry[-1] == 0
    second, second_carry = [], [1]
    for left, right in zip(first, reversed(first)):
        outgoing, digit = divmod(left + right + second_carry[-1], base)
        second_carry.append(outgoing)
        second.append(digit)
    second.append(second_carry[-1])
    following = value_of(second, base), width + 1
    assert following == q(value, width, base)
    return following, first, carry, second_carry


def profiles(base, width):
    """All radial classes with head b-3, not all digit splittings."""
    for inside in product(range(2 * base - 1), repeat=width // 2 - 1):
        pairs = (base - 3,) + inside
        for middle in (range(base) if width % 2 else (None,)):
            word = [min(pair, base - 1) for pair in pairs]
            if middle is not None:
                word.append(middle)
            word += [max(0, pair - base + 1) for pair in reversed(pairs)]
            yield value_of(word, base), width, word


def first_head_exit(value, width, base, cap):
    history = []
    for time in range(cap + 1):
        pairs = radial(value, width, base)
        history.append(pairs[:3])
        if pairs[0] != base - 3:
            return time, history
        assert time < cap, (base, history)
        following = q(value, width, base)
        assert following is not None
        value, width = following
    raise AssertionError('unreachable')


def control(base, widths):
    counts = Counter()
    exit_histogram = Counter()
    constant_histogram = Counter()
    longest = None
    for width in widths:
        for value, _, source_word in profiles(base, width):
            counts['source_radial_profiles'] += 1
            image = q(value, width, base)
            assert image is not None
            if radial(*image, base)[0] != base - 3:
                continue
            counts['persistent_head_images'] += 1
            x, n = image
            assert n >= 6
            word = digits(x, n, base)
            pairs = radial(x, n, base)
            second = pairs[1]
            assert (word[0], word[-1]) == (base - 4, 1)
            assert second <= 2 * base - 6
            following, first, carry, second_carry = columns(x, n, base)
            after = radial(*following, base)
            epsilon = carry[n-1]
            assert after[0] == base - 4 + epsilon
            counts['independent_column_comparisons'] += 1
            if epsilon:
                assert second >= base - 1
                u = first[1] + first[-2]
                delta, eta = second_carry[2], second_carry[n-1]
                assert after[1] == u + base - 4 - base * delta + eta
                if second == base - 1:
                    assert u == base - 1
                else:
                    inward = carry[n-2]
                    assert u == 2 * second - 2 * base + inward
                if u == base - 1:
                    assert after[1] in (base - 5, base - 4)
                else:
                    assert delta == eta == int(u >= base)
                    assert after[1] == u + base - 4 - (base - 1) * delta
                counts['exact_second_pair_recurrences'] += 1
            if second == base + 3:
                h = word[-2] - (base - 5)
                g = word[-3] - 7 + h
                assert h in (0, 1) and g in (0, 1)
                assert word[1] == 8 - h
                assert pairs[2] <= base + 7
                counts['image_adjacency_bounds_at_b_plus_3'] += 1
                inward = carry[n-2]
                assert after[1] == base + 2 + inward
                if inward:
                    third = pairs[2]
                    deeper = carry[n-3]
                    v = first[2] + first[-3]
                    assert third >= base - 1
                    assert v == 2 * third - 2 * base + 1 + deeper
                    assert v <= 16 < base - 1
                    assert after[2] == 2 * third - 2 * base + 8 + deeper
                    assert after[2] <= 23
                    counts['exact_third_pair_trap_recurrences'] += 1
                state, run = image, 0
                while True:
                    current = radial(*state, base)
                    if current[:2] != [base - 3, base + 3]:
                        break
                    run += 1
                    assert run <= (3 if base < 25 else 2)
                    state = q(*state, base)
                    assert state is not None
                constant_histogram[run] += 1
            if second <= base + 3:
                cap = 7 if base < 25 else 6
                exit_time, history = first_head_exit(*image, base, cap)
                exit_histogram[exit_time] += 1
                counts['finite_head_exit_bounds'] += 1
                if longest is None or exit_time > longest['first_changed_head_time']:
                    longest = {
                        'source_digits_low_first': source_word,
                        'image_digits_low_first': word,
                        'first_changed_head_time': exit_time,
                        'first_three_pairs_through_head_change': history,
                    }
            # This is only the one-step necessary interval implication.
            if second >= base + 4 and after[0] == base - 3 and after[1] >= base + 4:
                assert (base + 4 <= second <= (3 * base - 3) // 2 or
                        (3 * base + 7) // 2 <= second <= 2 * base - 6)
                counts['two_interval_implications'] += 1
    return {
        'base': base,
        'source_widths': list(widths),
        'counts': dict(counts),
        'head_exit_time_histogram': dict(sorted(exit_histogram.items())),
        'b_plus_3_initial_run_histogram': dict(sorted(constant_histogram.items())),
        'longest_observed_head_exit': longest,
    }


def repeated_cycle_witness():
    base = 19
    initial = [16, 18, 0, 13, 0, 6, 0]
    state = value_of(initial, base), len(initial)
    records = []
    for time in range(14):
        records.append({'time': time, 'width': state[1], 'value': state[0],
                        'digits_low_first': digits(*state, base),
                        'first_three_pairs': radial(*state, base)[:3]})
        if time < 13:
            state = q(*state, base)
            assert state is not None
    middle = records[1:13]
    assert all(row['first_three_pairs'][0] == 16 for row in middle)
    seconds = [row['first_three_pairs'][1] for row in middle]
    assert seconds == [25, 27, 32, 24, 25, 27, 32, 24, 26, 30, 20, 17]
    assert records[13]['first_three_pairs'][0] == 15
    assert all(second != 23 for second in seconds)
    return {'base': base, 'initial_digits_low_first': initial,
            'head_preserving_image_states': 12,
            'second_pair_four_cycle_traversals': 2,
            'records': records, 'infinite_orbit_asserted': False}


def main():
    controls = [control(19, range(5, 8))]
    controls += [control(base, range(5, 7)) for base in (21, 23, 25, 35, 51)]
    totals = Counter()
    for row in controls:
        totals.update(row['counts'])
    witness = repeated_cycle_witness()
    sources = [SCRIPT, PAPER, 'docs/odd-summary-dwell-and-head-trap.md',
               'docs/odd-kernel-head-provenance.md',
               'docs/odd-summary-image-provenance.md']
    result = {
        'status': 'persistent_head_second_pair_controls_verified',
        'base_scope_of_written_proof': 'all odd b>=19',
        'finite_trap_width_guard': 'image retained width at least six',
        'finite_trap_image_premise': 'Y=Q(Z), both heads b-3',
        'finite_trap_head_change_bound': {'19_21_23': 7, 'odd_b_at_least_25': 6},
        'infinite_tail_second_pair_intervals':
            '[b+4,(3b-3)/2] union [(3b+7)/2,2b-6]',
        'shared_dynamics_or_stationary_ray_imported': False,
        'integer_Q_and_column_carries_compared': True,
        'complete_radial_classes_in_stated_finite_scope': True,
        'unbounded_proof_inferred_from_finite_controls': False,
        'finite_head_exit_bound_claimed_optimal': False,
        'second_pair_eventual_constancy_proved': False,
        'auxiliary_Q_termination_proved': False,
        'short_kernel_return_exclusion_proved': False,
        'ordinary_Lychrel_existence_asserted': False,
        'totals': dict(totals), 'controls': controls,
        'repeated_nonconstant_second_pair_cycle': witness,
        'source_sha256': {name: sha256((ROOT / name).read_bytes()).hexdigest()
                          for name in sources},
    }
    (ROOT / REPORT).write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'status': result['status'], 'totals': dict(totals)}))


if __name__ == '__main__':
    main()
