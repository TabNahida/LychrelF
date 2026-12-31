"""Checks for the conditional ten-bit decimal language."""
import json
import unittest

from scripts import decimal_outlook as out


class OutlookTests(unittest.TestCase):
    def test_minima_counts_and_masks(self):
        data = json.loads(out.REPORT.read_text())
        rows = [(int(w, 2), *row) for w, *row in data["table"]]
        self.assertEqual(out.verify(rows), data)
        self.assertEqual(sum(a+b for _, _, _, a, b in rows), 9_999_999)
        self.assertEqual(data["by_length"][-2:], [[9, 142, 46], [10, 208, 68]])
        self.assertEqual(len(data["compatible_phases"]), 22)
        rows[0] = (*rows[0][:-1], 0)
        with self.assertRaises(ValueError):
            out.verify(rows)

    def test_first_output(self):
        self.assertEqual(out.measure(29), (554, True))
        self.assertEqual(out.measure(219), (554, False))
        self.assertEqual(out.measure(209, 11), (1108, True))
        self.assertEqual(out.measure(1), (84, True))
        self.assertEqual(out.measure(10)[1], True)
        for args in ((0,), (1, 0)):
            with self.assertRaises(ValueError):
                out.measure(*args)

    def test_exports(self):
        data = json.loads(out.LEAN.read_text())
        self.assertEqual(data["wrong_proof_rejected_by_both"], out.KEYS[0])
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(tuple(line.split()[1] for line in data["statements"]
                               if line.startswith("theorem ")), out.KEYS)


if __name__ == "__main__":
    unittest.main()
