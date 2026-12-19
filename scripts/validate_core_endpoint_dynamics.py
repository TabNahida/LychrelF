"""Independent finite checks of the all-width core endpoint derivation."""

import json
from collections import Counter
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.core_congruences import candidate_values
from lychrelf.core_endpoints import (
    endpoint_ladder, forbidden_digit_step_bound, normalize_core,
    recurrent_endpoint_candidate,
)


def digits(value, base, width):
    result = []
    for _ in range(width):
        value, digit = divmod(value, base)
        result.append(digit)
    assert value == 0
    return result[::-1]


def number(word, base):
    value = 0
    for digit in word:
        value = base * value + digit
    return value


def reverse(value, base, width):
    return number(digits(value, base, width)[::-1], base)


def core_map(value, base, width):
    bound = base**(width + 1)
    central = value + base * reverse(value, base, width) + base - 1 - base**width
    if not 0 <= central < bound:
        return None
    image = central + 1 + reverse(central, base, width + 1)
    return image if 0 <= image < bound else None


def normalize_oracle(value, base, width):
    word = digits(value, base, width)
    count = 0
    while len(word) >= 2 and word[0] == base - 1 and word[-1] == 0:
        word = word[1:-1]
        count += 1
    return number(word, base), len(word), count


def image_endpoints(value, base, width):
    value, width, removed = normalize_oracle(value, base, width)
    assert width >= 1
    word = digits(value, base, width)
    assert 1 <= word[-1] < base
    assert word[0] in (word[-1], word[-1] - 1)
    return value, width, removed


def exact_return(value, base, width, radius):
    image = value
    for step in range(2 * radius):
        image = core_map(image, base, width + step)
        if image is None:
            return False
    target = (base**radius - 1) * base**(width + radius) + base**radius * value
    return image == target


def main():
    checks = Counter()
    # This lemma test does not use the special core-map first addition.
    for base in range(2, 13):
        for width in range(1, 5):
            bound = base**width
            for value in range(bound):
                summed = value + reverse(value, base, width)
                if summed < bound:
                    continue
                complement_output = 2 * bound - 1 - summed
                image_endpoints(complement_output, base, width)
                checks["arbitrary_overflow_lemma_instances"] += 1

    map_scope = []
    for base in (*range(2, 17), 26):
        max_width = 3 if base == 26 else 4
        map_scope.append({"base": base, "max_width": max_width})
        for width in range(max_width + 1):
            bound = base**(width + 1)
            for value in range(base**width):
                image = core_map(value, base, width)
                complement = base**width - 1 - value
                first = complement + base * reverse(complement, base, width) + 1
                if first < bound:
                    second = first + reverse(first, base, width + 1)
                    expected = 2 * bound - 1 - second if second >= bound else None
                else:
                    expected = None
                assert image == expected
                checks["complement_domain_and_value_checks"] += 1
                assert normalize_core(value, base, width) == normalize_oracle(value, base, width)
                if image is not None:
                    normalized, next_width, removed = image_endpoints(image, base, width + 1)
                    assert normalize_core(image, base, width + 1) == (
                        normalized, next_width, removed)
                    checks["normalized_image_endpoint_checks"] += 1
                    if width and value % base:
                        last = value % base
                        carry = first // base**width - (base - 1 - last)
                        assert carry in (0, 1)
                        if removed:
                            assert 2 * last == base + carry
                            checks["padding_digit_checks"] += 1
                        else:
                            assert normalized % base == 2 * last - carry
                            checks["nonpadding_digit_checks"] += 1
                if width:
                    limit = forbidden_digit_step_bound(base, value % base)
                    if limit is not None:
                        current, current_width = value, width
                        for step in range(limit + 1):
                            following = core_map(current, base, current_width)
                            if following is None:
                                break
                            assert step < limit, (base, width, value, limit)
                            current, current_width, removed = normalize_oracle(
                                following, base, current_width + 1)
                            assert removed == 0
                        else:
                            raise AssertionError("forbidden digit exceeded its proven lifetime")
                        checks["forbidden_digit_failure_checks"] += 1

    small_returns = []
    for base in range(2, 9):
        for width in range(5):
            for value in range(base**width):
                candidate = recurrent_endpoint_candidate(value, base, width)
                for radius in (1, 2, 3):
                    checks["small_return_checks"] += 1
                    if exact_return(value, base, width, radius):
                        assert candidate, (base, width, value, radius)
                        small_returns.append({"base": base, "width": width,
                                              "value": value, "radius": radius})
    checks["small_returns_preserved"] = len(small_returns)

    # Target the first radius beyond the completed radius-two graph study.
    # This is a bounded scalar search, not an all-width graph conclusion.
    radius_three = []
    for base in (3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 20, 24, 36):
        for width in range(7):
            if base**width > 400_000:
                break
            congruent = candidate_values(base, 3, width)
            evaluated = 0
            witnesses = []
            for value in congruent:
                if not recurrent_endpoint_candidate(value, base, width):
                    continue
                evaluated += 1
                if exact_return(value, base, width, 3):
                    witnesses.append(value)
            radius_three.append({"base": base, "width": width,
                                 "total_values": base**width,
                                 "congruence_candidates": len(congruent),
                                 "endpoint_candidates_evaluated": evaluated,
                                 "return_values": witnesses})

    # Independent regression for the two opposing scalar-drift examples.
    drift = []
    for width in (1, 2):
        first = core_map(1, 4, width)
        second = core_map(first, 4, width + 1)
        difference = (4**(width + 2) - second) - 4 * (4**width - 1)
        drift.append({"base": 4, "width": width, "value": 1,
                      "first_image": first, "second_image": second,
                      "deficit_difference": difference})
    assert drift[0]["deficit_difference"] < 0 < drift[1]["deficit_difference"]

    report = {
        "status": "all_core_endpoint_checks_passed",
        "proof_document": "docs/core-endpoint-dynamics.md",
        "checks": dict(checks),
        "map_validation_scope": map_scope,
        "overflow_lemma_scope": {"bases": list(range(2, 13)), "widths": [1, 2, 3, 4]},
        "small_return_scope": {"bases": list(range(2, 9)), "widths": list(range(5)),
                               "radii": [1, 2, 3]},
        "small_returns": small_returns,
        "endpoint_ladders": {str(b): list(endpoint_ladder(b)) for b in (2, 4, 6, 10, 14, 20, 24, 26, 36)},
        "radius_three_bounded_search": radius_three,
        "radius_three_totals": {
            "total_values": sum(row["total_values"] for row in radius_three),
            "congruence_candidates": sum(row["congruence_candidates"] for row in radius_three),
            "endpoint_candidates_evaluated": sum(row["endpoint_candidates_evaluated"] for row in radius_three),
            "return_count": sum(len(row["return_values"]) for row in radius_three)},
        "nonmonotone_deficit_examples": drift,
        "limitations": "Endpoint theorems do not exclude all longer primitive cycles. The scalar search is finite and cannot prove an all-width absence.",
    }
    output = ROOT / "results/core_endpoint_dynamics_validation.json"
    output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": report["status"], "checks": report["checks"],
                      "radius_three_totals": report["radius_three_totals"]}))


if __name__ == "__main__":
    main()
