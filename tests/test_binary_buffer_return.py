"""All-width return controls and corruption rejection."""

from copy import deepcopy
import unittest

from lychrelf.binary_buffer_return import return_walk
from scripts.certify_binary_buffer_return import build_payload
from scripts.validate_binary_buffer_return import validate_walk, verify_payload


class BufferReturnTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.payload = build_payload()

    def test_independent_audit(self):
        result = verify_payload(self.payload)
        self.assertEqual(result["projection"]["cases"], 12288)
        self.assertEqual(result["sample_return_walks"], 90)

    def test_reset_carry_corruption_is_rejected(self):
        walk = deepcopy(self.payload["walks"][0])
        walk["raw_steps"][-3]["carry"] = 0
        with self.assertRaises(AssertionError):
            validate_walk(walk)

    def test_return_length_corruption_is_rejected(self):
        walk = deepcopy(self.payload["walks"][0])
        walk["double_gap"] -= 1
        with self.assertRaises(AssertionError):
            validate_walk(walk)

    def test_construction_guards(self):
        for width, loops in ((6, 0), (7, -1), (True, 0), (7, 0.5)):
            with self.assertRaises(ValueError):
                return_walk(width, loops)


if __name__ == "__main__":
    unittest.main()
