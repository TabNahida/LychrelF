"""Resolve base-36 short-core survivors beyond the initial 64-step bound.

Exiting the finite-core architecture does not prove that the full numerical
trajectory reaches a palindrome or cannot re-enter a shell later.
"""

import argparse
from collections import Counter
import json
from pathlib import Path

from search_shell_core_map import core_step, normalized_orbit


ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"
OUTER_PREFIX = "1X5OLSG4PJW8IX6MPKUCCBD9H1V9H"
OUTER_SUFFIX = "H9W1H9DBBBUKQM5YI7WKQ3FSMO5X"


def core_word(value, width):
    digits = []
    for _ in range(width):
        value, digit = divmod(value, 36)
        digits.append(ALPHABET[digit])
    assert value == 0
    return "".join(reversed(digits))


def trace(value, width, limit):
    seen = {}
    states = []
    shift = 0
    for step in range(limit + 1):
        key = (value, width)
        if key in seen:
            old_step, old_shift = seen[key]
            return {"status": "verified_core_recurrence" if shift > old_shift else "nongrowing_recurrence",
                    "start_core_step": old_step, "period_core_steps": step - old_step,
                    "shell_gain": shift - old_shift, "states": states}
        seen[key] = (step, shift)
        if step == limit:
            return {"status": "core_step_limit_reached", "steps_completed": step, "states": states}
        image, central, failure = core_step(value, 36, width)
        if failure:
            return {"status": failure, "steps_completed": step,
                    "exit_core_value": value, "exit_core_width": width,
                    "failed_central_value": central, "shell_shift": shift, "states": states}
        record = {"value": value, "width": width, "shell_shift": shift,
                  "central_value": central, "raw_image": image, "raw_image_width": width + 1}
        value, width = image, width + 1
        absorbed = 0
        while width >= 2 and value % 36 == 0 and value // 36 ** (width - 1) == 35:
            value = (value - 35 * 36 ** (width - 1)) // 36
            width -= 2
            shift += 1
            absorbed += 1
        record["absorbed_pairs"] = absorbed
        states.append(record)
    raise AssertionError("bounded trace must return")


def verify_recorded_arithmetic(survivors):
    """Check each retained step using ordinary integer digit reversal."""
    def reverse_integer(value):
        result = 0
        while value:
            value, digit = divmod(value, 36)
            result = 36 * result + digit
        return result

    def shell(core_value, width, k):
        return int(OUTER_PREFIX + "Z" * k + core_word(core_value, width)
                   + "0" * k + OUTER_SUFFIX, 36)

    checked = 0
    for survivor in survivors:
        for record in survivor["states"]:
            k = 1 + record["shell_shift"]
            number = shell(record["value"], record["width"], k)
            reversal = reverse_integer(number)
            assert number != reversal
            first = number + reversal
            first_reversal = reverse_integer(first)
            assert first != first_reversal
            expected = shell(record["raw_image"], record["raw_image_width"], k)
            assert first + first_reversal == expected
            checked += 1
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--initial-core-steps", type=int, default=64)
    parser.add_argument("--followup-core-steps", type=int, default=256)
    parser.add_argument("--output", type=Path,
                        default=Path("results/shell_core_base36_survivors.json"))
    args = parser.parse_args()
    if not 1 <= args.initial_core_steps < args.followup_core_steps:
        parser.error("require 1 <= initial-core-steps < followup-core-steps")
    survivors = []
    totals = Counter()
    tested = 0
    for width in (1, 2, 3):
        for value in range(36 ** width):
            tested += 1
            first = normalized_orbit(value, 36, width, args.initial_core_steps)
            totals[first["status"]] += 1
            if first["status"] == "core_step_limit_reached":
                result = trace(value, width, args.followup_core_steps)
                reference = normalized_orbit(value, 36, width, args.followup_core_steps)
                assert result["status"] == reference["status"]
                assert result.get("steps_completed") == reference.get("steps_completed")
                survivors.append({"initial_core_value": value, "initial_core_width": width,
                                  "initial_core": core_word(value, width), **result})
    report = {
        "experiment": "base36_short_core_survivor_followup",
        "base": 36, "initial_widths": [1, 2, 3], "initial_cores_tested": tested,
        "initial_core_step_limit": args.initial_core_steps,
        "followup_core_step_limit": args.followup_core_steps,
        "initial_counts": dict(totals),
        "survivor_count": len(survivors),
        "followup_counts": dict(Counter(r["status"] for r in survivors)),
        "independent_integer_arithmetic_core_steps_checked": verify_recorded_arithmetic(survivors),
        "survivors": survivors,
        "scope": "the specified normalized core-map domain, not complete scalar trajectories",
        "proof_document": "docs/outer-carry-language.md",
        "note": "One completed core step represents two exact reverse-and-add steps. "
                "An exit occurs on the next attempted core step after steps_completed. "
                "No palindrome conclusion follows from a domain exit.",
    }
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: value for key, value in report.items() if key != "survivors"}))


if __name__ == "__main__":
    main()
