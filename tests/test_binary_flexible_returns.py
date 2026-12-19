"""Exact boundary controls and explicit incompleteness for free-carry returns."""
import copy
import gzip
import json
from pathlib import Path
import unittest
from lychrelf.binary_flexible_returns import boundary_step, certificate_for_gaps, operations, small_initial_controls
from scripts.validate_binary_flexible_returns import (
    full_block_successors, reference_walk, validate_batch, check_small_initial_controls,
)
ROOT = Path(__file__).resolve().parents[1]


class FlexibleReturnTests(unittest.TestCase):
    def test_every_small_boundary_matches_full_exterior_arithmetic(self):
        for gap in (0, 1):
            for (operation, alpha), row in zip(operations(gap), reference_walk(gap)):
                for width in range(1, 5):
                    for low in range(1 << width):
                        for high in range(1 << width):
                            state = (low, high)
                            self.assertEqual(boundary_step(width, state, operation, alpha),
                                             full_block_successors(width, state, row))

    def test_actual_middle_relation_including_touching_blocks(self):
        for operation, alpha in set(operations(1)):
            for width in range(1, 4):
                for middle_width in (2 * width, 2 * width + 1):
                    modulus = 1 << middle_width
                    for middle in range(modulus):
                        total = middle + int(format(middle, "0{}b".format(middle_width))[::-1], 2) + alpha
                        if operation in ("Z", "P") and total >= modulus:
                            continue
                        if operation in ("L", "R") and total < modulus:
                            continue
                        target_width = middle_width + int(operation in ("F", "P", "R"))
                        target = total + (modulus if operation == "P" else -modulus if operation in ("L", "R") else 0)
                        state = (middle % (1 << width), middle >> (middle_width - width))
                        next_state = (target % (1 << width), target >> (target_width - width))
                        self.assertIn(next_state, boundary_step(width, state, operation, alpha))

    def test_incomplete_graph_never_gives_a_bound(self):
        for row in (certificate_for_gaps((0, 1), 2), certificate_for_gaps((0, 1), 21, 3)):
            self.assertTrue(row["status"].endswith("incomplete"))
            self.assertNotIn("uniform_bound", row)
        with self.assertRaises(ValueError):
            certificate_for_gaps((1, 0))

    def test_complete_small_width_controls_and_deleted_success(self):
        controls = small_initial_controls()
        result = check_small_initial_controls(controls)
        self.assertEqual(result["full_integer_walk_attempts"], 4094)
        bad = copy.deepcopy(controls)
        bad["rows"][9]["accepted_by_gap"]["1"].pop()
        with self.assertRaises(AssertionError):
            check_small_initial_controls(bad)

    def test_changed_edge_and_bound_are_rejected(self):
        data = json.loads(gzip.decompress((ROOT / "results/binary_flexible_returns_certificate.json.gz").read_bytes()))
        batch = data["batches"][0]
        broken = copy.deepcopy(batch)
        broken["layers"][0]["edges"].pop()
        with self.assertRaises(AssertionError):
            validate_batch(broken)
        broken = copy.deepcopy(batch)
        broken["uniform_bound"]["maximum_consecutive_visible_returns"] -= 1
        with self.assertRaises(AssertionError):
            validate_batch(broken)


if __name__ == "__main__":
    unittest.main()
