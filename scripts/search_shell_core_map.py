"""Exact finite-core searches for the maximum/zero two-run shell architecture.

Outer identities and nonpalindromicity remain separate proof obligations.
Each core-map iteration represents two numerical reverse-and-add steps.
"""

import argparse
from collections import Counter
import json
from pathlib import Path


def reverse_width(value, base, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = result * base + digit
    return result


def core_step(value, base, width):
    bound = base**width
    central = value - bound + base * reverse_width(value, base, width) + base - 1
    if not 0 <= central < base * bound:
        return None, central, "central_outside_width"
    image = central + 1 + reverse_width(central, base, width + 1)
    if not 0 <= image < base * bound:
        return None, central, "image_outside_width"
    return image, central, None


def normalized_orbit(value, base, width, limit):
    """Normalize matched maximum/zero boundary digits and detect a recurrence.

    Empty cores are allowed, with width zero and value zero. The displayed
    concatenation identities remain valid for an empty middle word.
    """
    seen, states, shell_shift = {}, [], 0
    for step in range(limit + 1):
        key = (value, width)
        if key in seen:
            start, old_shift = seen[key]
            gain = shell_shift - old_shift
            return {"status": "verified_core_recurrence" if gain > 0 else "nongrowing_recurrence",
                    "start_core_step": start, "period_core_steps": step - start,
                    "period_reverse_add_steps": 2 * (step - start), "shell_gain": gain,
                    "states": states, "return_core_value": value, "return_core_width": width}
        seen[key] = (step, shell_shift)
        if step == limit:
            return {"status": "core_step_limit_reached", "steps_completed": step}
        image, central, failure = core_step(value, base, width)
        if failure:
            return {"status": failure, "steps_completed": step}
        record = {"value": value, "width": width, "shell_shift": shell_shift,
                  "central_value": central, "raw_image": image, "raw_image_width": width + 1}
        value, width = image, width + 1
        absorbed = 0
        while width >= 2 and value % base == 0 and value // base**(width - 1) == base - 1:
            value = (value - (base - 1) * base**(width - 1)) // base
            width -= 2
            shell_shift += 1
            absorbed += 1
        record["absorbed_pairs"] = absorbed
        states.append(record)
    raise AssertionError("bounded loop must return")


def four_step_return(value, base, width):
    first, central, failure = core_step(value, base, width)
    if failure:
        return {"status": failure}
    second, next_central, failure = core_step(first, base, width + 1)
    if failure:
        return {"status": failure}
    target = (base - 1) * base**(width + 1) + base * value
    if second != target:
        return {"status": "four_step_identity_not_satisfied"}
    return {"status": "verified_core_recurrence", "first_image": first,
            "first_central": central, "second_central": next_central,
            "return_value": second, "return_width": width + 2,
            "period_reverse_add_steps": 4, "shell_gain": 1}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bases", type=int, nargs="+", default=[14, 20, 24, 26])
    parser.add_argument("--widths", type=int, nargs="+", default=[1, 2, 3])
    parser.add_argument("--mode", choices=["normalize", "four-step"], default="normalize")
    parser.add_argument("--max-core-steps", type=int, default=32)
    parser.add_argument("--output", type=Path, default=Path("results/shell_core_small_cycles.json"))
    args = parser.parse_args()
    if any(b < 2 for b in args.bases) or any(w < 1 for w in args.widths) or args.max_core_steps < 1:
        parser.error("bases >= 2, positive widths and step bound required")
    rows = []
    for base in dict.fromkeys(args.bases):
        for width in dict.fromkeys(args.widths):
            counts, accepted = Counter(), []
            for value in range(base**width):
                report = (normalized_orbit(value, base, width, args.max_core_steps)
                          if args.mode == "normalize" else four_step_return(value, base, width))
                counts[report["status"]] += 1
                if report["status"] == "verified_core_recurrence":
                    accepted.append({"core_value": value, "core_width": width, **report})
            row = {"base": base, "width": width, "tested": base**width,
                   "counts": dict(counts), "accepted": accepted}
            rows.append(row)
            print(json.dumps({k: v for k, v in row.items() if k != "accepted"}), flush=True)
    result = {"experiment": "exact_shell_core_map_search", "mode": args.mode,
              "max_core_steps": args.max_core_steps if args.mode == "normalize" else 2,
              "rows": rows,
              "scope": "core arithmetic only; compatible outer words and nonpalindromicity are required",
              "proof_document": "docs/base26-core-analysis.md",
              "note": "Width includes leading zeros. A rejected core-map step is not "
                      "a claim that the numerical trajectory reaches a palindrome. "
                      "The normalized map absorbs paired leading maximum digits and "
                      "trailing zeros into the two growing runs."}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
