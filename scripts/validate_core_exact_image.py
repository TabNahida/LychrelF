"""Audit exact F-image counts, finite padding saturation, and word generation."""

from collections import Counter
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.core_exact_image import (
    advance_first_layer_mask, core_preimage_count, exact_image_words,
    first_layer_options, padding_saturated_core_image, saturated_initial_mask,
)


def reverse(value, base, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = base*result+digit
    assert value == 0
    return result


def direct_core(value, base, width):
    z = value+base*reverse(value, base, width)+base-1-base**width
    if not 0 <= z < base**(width+1):
        return None
    target = z+reverse(z, base, width+1)+1
    return target if target < base**(width+1) else None


def literal_options(base, pair_sum, state):
    left, right = divmod(state, 2)
    answer = set()
    for low in range(base):
        high = pair_sum-low
        if not 0 <= high < base:
            continue
        t_low, t_high = base-1-low, base-1-high
        for input_sum in range(2*base-1):
            next_left, actual_low = divmod(input_sum+left, base)
            if actual_low != t_low:
                continue
            for next_right in (0, 1):
                if input_sum+next_right-base*right == t_high:
                    answer.add((2*next_left+next_right, input_sum, low, high))
    return answer


def multiplicities():
    outputs = predecessors = 0
    populations = []
    for base in range(2, 13):
        for width in range(1, 7):
            if base**width > 200000:
                continue
            counts = Counter()
            for value in range(base**(width-1)):
                target = direct_core(value, base, width-1)
                if target is not None:
                    counts[target] += 1
                predecessors += 1
            for value in range(base**width):
                assert core_preimage_count(value, base, width) == counts[value]
                outputs += 1
            populations.append({"base": base, "output_width": width,
                                "predecessors": base**(width-1), "outputs": base**width})
    return {"direct_predecessors_checked": predecessors,
            "all_output_multiplicities_checked": outputs, "populations": populations}


def transition_and_padding_checks():
    pair_checks = saturation_checks = 0
    for base in range(2, 41):
        for pair_sum in range(2*base-1):
            for state in range(4):
                assert set(first_layer_options(base, pair_sum, state)) == literal_options(base, pair_sum, state)
                pair_checks += 1
    for base in range(2, 101):
        transitions = {state: {target for target, _, _, _ in literal_options(base, base-1, state)}
                       for state in range(4)}
        expected = ({0: {1}, 1: {1, 3}, 2: {0, 2}, 3: {2}} if base % 2 == 0 else
                    {0: {0}, 1: {1, 2}, 2: {1, 2}, 3: {3}})
        assert transitions == expected
        after_first = {target for target, raw, _, _ in literal_options(base, base-1, 2) if raw < base}
        assert after_first == ({0, 2} if base % 2 == 0 else {1, 2})
        states = after_first
        for _ in range(2 if base % 2 == 0 else 0):
            states = set().union(*(transitions[state] for state in states))
        mask = sum(1 << state for state in states)
        assert mask == saturated_initial_mask(base)
        assert advance_first_layer_mask(base, base-1, mask) == mask
        saturation_checks += 1
    return {"complete_literal_pair_transition_sets": pair_checks,
            "padding_tables_and_fixed_points": saturation_checks}


def direct_normalized_image_checks():
    checked = inputs = 0
    scopes = []
    for base, source_limit in ((2, 10), (3, 7), (4, 8), (5, 6), (6, 7), (7, 5)):
        targets = set()
        for width in range(source_limit+1):
            for value in range(base**width):
                inputs += 1
                target = direct_core(value, base, width)
                if target is None:
                    continue
                size = width+1
                while size >= 2 and target % base == 0 and target//base**(size-1) == base-1:
                    target = (target-(base-1)*base**(size-1))//base
                    size -= 2
                targets.add((target, size))
        target_limit = source_limit-(5 if base % 2 == 0 else 1)
        for width in range(target_limit+1):
            for value in range(base**width):
                if width >= 2 and value % base == 0 and value//base**(width-1) == base-1:
                    continue
                assert padding_saturated_core_image(value, base, width) == ((value, width) in targets)
                checked += 1
        scopes.append({"base": base, "maximum_source_width": source_limit,
                       "complete_normalized_target_width": target_limit})
    return {"direct_source_cores_checked": inputs,
            "complete_normalized_membership_comparisons": checked, "scopes": scopes}


def saturation_and_enumeration_checks():
    padding_checks = word_checks = 0
    for base in range(2, 15):
        for width in range(5):
            if base**width > 30000:
                continue
            expected = set()
            for value in range(base**width):
                membership = padding_saturated_core_image(value, base, width)
                if membership:
                    expected.add(value)
                padded, size = value, width
                threshold = 3 if base % 2 == 0 else 1
                for padding in range(6):
                    found = bool(core_preimage_count(padded, base, size))
                    assert not found or membership
                    if padding >= threshold:
                        assert found == membership
                    padded = (base-1)*base**(size+1)+base*padded
                    size += 2
                    padding_checks += 1
                word_checks += 1
            generated = list(exact_image_words(base, width))
            assert len(generated) == len(set(generated)) and set(generated) == expected
    return {"padding_count_comparisons": padding_checks,
            "complete_word_generator_membership_checks": word_checks}


def main():
    result = {
        "status": "exact_core_image_language_audit_passed",
        "proof_document": "docs/core-exact-image-language.md",
        "preimage_multiplicities": multiplicities(),
        "pair_and_padding_tables": transition_and_padding_checks(),
        "direct_normalized_images": direct_normalized_image_checks(),
        "saturation_and_enumeration": saturation_and_enumeration_checks(),
        "scope": "The universal padding bound and exact language follow from the documented column equations; exhaustive finite arithmetic checks validate their implementation. No recurrence is inferred from image membership.",
    }
    (ROOT/"results/core_exact_image_validation.json").write_text(
        json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({key: value for key, value in result.items()
                      if key not in ("preimage_multiplicities", "direct_normalized_images")}))


if __name__ == "__main__":
    main()
