import copy
import importlib.util
import json
from pathlib import Path
import unittest

from lychrelf.binary_middle_recurrence import (
    inward_step, prescribed_controls, recurrence_certificate,
)

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location(
    "middle_recurrence_validator", ROOT / "scripts/validate_binary_middle_recurrence.py")
VALIDATOR = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(VALIDATOR)


class BinaryMiddleRecurrenceTests(unittest.TestCase):
    def test_complete_certificate_and_sharp_condensation_calculation(self):
        result = recurrence_certificate()
        # Convert tuples exactly as the durable JSON representation does.
        report = VALIDATOR.check_certificate(json.loads(json.dumps(result)), check_hashes=False)
        self.assertEqual(report["maximum_consecutive_prescribed_returns"], 29)
        self.assertEqual([layer["supported_path_bound"] for layer in result["layers"]],
                         [27, 26, 26, 25, 11, 9, 8, 6, 1, 0])

    def test_all_small_inward_relations_against_full_exterior_arithmetic(self):
        rows, controls = VALIDATOR.reference_walk()
        self.assertEqual(prescribed_controls(), tuple(controls))
        for width in range(1, 5):
            for low in range(1 << width):
                for high in range(1 << width):
                    for row, control in zip(rows, controls):
                        expected = set(VALIDATOR.full_block_successors(width, (low, high), row))
                        actual = {state for state, _ in inward_step(width, (low, high), control)}
                        self.assertEqual(actual, expected)

    def test_retained_zero_prefix_and_finite_middle_necessity(self):
        # Direct middle addition is independent of the two-boundary formula.
        checked = 0
        controls = set(prescribed_controls())
        for width in range(1, 4):
            for middle_width in (2 * width, 2 * width + 1):
                modulus = 1 << middle_width
                for middle in range(modulus):
                    low = middle % (1 << width)
                    high = middle >> (middle_width - width)
                    for control in controls:
                        alpha, h, delta, inserted = control
                        total = middle + VALIDATOR.reversal(middle, middle_width) + alpha
                        if total // modulus != h:
                            continue
                        updated = total % modulus + inserted * modulus
                        new_width = middle_width + delta
                        target = (updated % (1 << width), updated >> (new_width - width))
                        self.assertIn(target, {state for state, _ in inward_step(width, (low, high), control)})
                        checked += 1
        self.assertGreater(checked, 1000)

    def test_incomplete_caps_do_not_report_an_obstruction(self):
        for result in (recurrence_certificate(maximum_width=9),
                       recurrence_certificate(candidate_cap=3)):
            self.assertTrue(result["status"].endswith("incomplete"))
            self.assertNotIn("uniform_bound", result)
            self.assertIsNotNone(result["frontier"])

    def test_missing_branch_and_changed_bound_are_rejected(self):
        original = json.loads(json.dumps(recurrence_certificate()))
        damaged = copy.deepcopy(original)
        damaged["layers"][1]["edges"].pop()
        with self.assertRaises(AssertionError):
            VALIDATOR.check_certificate(damaged, check_hashes=False)
        damaged = copy.deepcopy(original)
        damaged["layers"][0]["supported_path_bound"] -= 1
        with self.assertRaises(AssertionError):
            VALIDATOR.check_certificate(damaged, check_hashes=False)


if __name__ == "__main__":
    unittest.main()
