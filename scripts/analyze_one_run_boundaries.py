"""Reproduce the exact one-run map, known control, and transfer obstructions.

This is a structural analysis, not a new bounded candidate enumeration.
All coefficients and polynomial comparisons use exact rational arithmetic.
"""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.core import digits_from_int, int_from_digits, is_palindrome, reverse_add
from lychrelf.one_run_boundaries import (
    explore_one_run_boundaries, one_run_bulk_constraints, reverse_one_run_coefficients,
)


def value(word, base):
    number = 0
    for digit in word:
        number = number * base + digit
    return number


def evaluate(coefficients, base, parameter):
    a, c = map(Fraction, coefficients)
    answer = a * base**parameter + c
    assert answer.denominator == 1
    return int(answer)


def control_analysis():
    reference = next(row for row in json.loads((ROOT / "results/known_examples.json").read_text())
                     ["known_examples"] if row["base"] == 4)
    report = explore_one_run_boundaries(4, "4197395034275840/3", "6545860/3", max_steps=6)
    assert report["status"] == "verified_one_run_boundary_family"
    assert report["cycle"]["period"] == 6 and report["cycle"]["parameter_growth"] == 3
    comparisons = []
    for check, stored in zip(report["phase_checks"], reference["certificate"]["phase_checks"]):
        compared = {}
        for field, stored_field in (("coefficients", "polynomial"),
                                    ("reverse_coefficients", "reverse_polynomial"),
                                    ("successor_coefficients", "successor_polynomial")):
            terms = {term["power"]: term["coefficient"] for term in stored[stored_field]}
            compared[field] = check[field] == [terms[3], terms[0]]
            assert compared[field]
        comparisons.append({"phase": check["step"], **compared})
    finite_checks = []
    for parameter in (0, 1, 2, 7, 19):
        number = evaluate(report["input_coefficients"], 4, parameter)
        initial = number
        for check in report["phase_checks"]:
            assert number == evaluate(check["coefficients"], 4, parameter)
            digits = digits_from_int(number, 4)
            assert not is_palindrome(digits)
            number = int_from_digits(reverse_add(digits, 4).result, 4)
        expected = evaluate(report["input_coefficients"], 4, parameter + 3)
        assert number == expected
        finite_checks.append({"parameter": parameter, "initial_decimal": str(initial),
                              "after_six_steps_decimal": str(number),
                              "equals_initial_family_at_parameter_plus_three": True,
                              "six_nonpalindromic_phases": True})
    return {"source": reference["source"], "new_example_claimed": False,
            "reference_conversion": "Replace the stored q**3 monomial by Q; Q=4**k. The old reference has k=3*m.",
            "reference_polynomial_comparisons": comparisons,
            "exact_boundary_certificate": report,
            "independent_digit_regressions": finite_checks}


def extreme_examples():
    examples = []
    for base in (3, 10, 17):
        for initial_c in (-1, 0):
            a, c = Fraction(2), Fraction(initial_c)
            trace = []
            for step in range(6):
                proof = reverse_one_run_coefficients(base, a, c)
                ar, cr = map(Fraction, proof["reverse_coefficients"])
                assert (cr < 0) == (initial_c < 0)
                trace.append({"step": step, "coefficients": [str(a), str(c)],
                              "bulk_digit": proof["boundary"]["bulk_digit"],
                              "constant_increment": str(cr)})
                a, c = a + ar, c + cr
            examples.append({"base": base, "initial_coefficients": ["2", str(initial_c)],
                             "constant_direction": "decreasing" if initial_c < 0 else "increasing",
                             "trace": trace})
    return examples


def transfer_obstructions():
    # A finite counterexample completes the endpoint argument for base three.
    mapping = {0: 0, 1: 1, 2: 1, 3: 2}
    initial = [mapping[int(d)] for d in "103320200023" + "22" + "302333113230"]
    proposed = [mapping[int(d)] for d in "202232133233" + "11" + "223001203131"]
    actual = value(initial, 3) + value(initial[::-1], 3)
    target = value(proposed, 3)
    assert actual != target
    return {
        "scope": "literal_phasewise_substitutions_of_the_known_six_phase_base_four_family",
        "endpoint_substitution": {
            "map": {"0": "0", "1": "1", "2": "b-2", "3": "b-1"},
            "domain": "integer b>=3",
            "base_four_valid": True,
            "all_bases_at_least_five_obstruction": "The initial phase starts 1 and ends 0, so the next leading digit is 1 or 2. The proposed next leading digit b-2 is at least 3.",
            "base_three_counterexample": {"parameter": 0,
                "input_digits_most_first": initial, "proposed_next_digits_most_first": proposed,
                "input_decimal": str(value(initial, 3)),
                "actual_next_decimal": str(actual), "proposed_next_decimal": str(target),
                "difference_decimal": str(actual-target)},
        },
        "scaled_substitution": {"map": "digit j maps to s*j", "base": "b=3*s+1, integer s>=1",
            "s_equals_one_valid": True,
            "all_s_at_least_two_obstruction": "The next leading digit is s+c with c in {0,1}; the proposed next phase starts 2*s>s+1.",
            "bulk_period_two_alone_is_insufficient": True},
        "other_templates_excluded": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "results/one_run_boundary_analysis.json")
    args = parser.parse_args()
    table = []
    for base in range(2, 37):
        digits = [one_run_bulk_constraints(base, d) for d in range(base)]
        table.append({"base": base,
                      "all_growing_one_run_boundary_cycles_excluded": digits[0]["all_growing_one_run_boundary_cycles_excluded"],
                      "admissible_cycle_digits_and_minimum_periods": [
                          [d["digit"], d["boundary_period_must_be_multiple_of"]]
                          for d in digits if d["can_be_on_boundary_cycle"]],
                      "digit_constraints": digits})
    report = {"status": "exact_one_run_boundary_analysis",
              "proof_document": "docs/one-run-boundary-dynamics.md",
              "method": "canonical_same_origin_linear_coefficients_and_exact_fixed_width_reversal",
              "new_lychrel_example_claimed": False,
              "known_base_four_control": control_analysis(),
              "bulk_constraints_bases_two_through_thirty_six": table,
              "extreme_digit_monotonicity_examples": extreme_examples(),
              "literal_transfer_obstructions": transfer_obstructions(),
              "limitations": ["No global bound on finite boundary widths is proved.",
                              "Absence of a boundary return does not exclude a Lychrel number.",
                              "The base obstruction applies only to one growing constant-digit run."]}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"output": str(args.output), "known_control_period": 6,
                      "known_control_parameter_growth": 3,
                      "excluded_bases_in_table": [x["base"] for x in table
                                                  if x["all_growing_one_run_boundary_cycles_excluded"]],
                      "new_lychrel_example_claimed": False}, indent=2))


if __name__ == "__main__":
    main()
