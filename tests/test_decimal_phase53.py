from hashlib import sha256
import json
import unittest

from scripts import decimal_phase53 as phase


class Phase53Test(unittest.TestCase):
    def test_dag(self):
        self.assertEqual(phase.audit(), 788)

    def test_too_short(self):
        word = phase.DIGITS.read_text().strip()
        rows = phase.reference(word)
        with self.assertRaisesRegex(ValueError, "uncovered"):
            phase.build(rows, phase.observe(word, 14), end=53)
        with self.assertRaisesRegex(ValueError, "uncovered"):
            phase.build(rows, phase.observe(word, 16), end=56)

    def test_table(self):
        word = phase.DIGITS.read_text().strip()
        rows = phase.reference(word)
        self.assertEqual(len(set(rows)), 53)
        self.assertEqual(rows[:3], (bytes([2, 1, 15]), bytes([4, 3, 10]), bytes([8, 7, 0])))
        bad = list(rows)
        bad[32] = bad[0]
        with self.assertRaisesRegex(ValueError, "uncovered"):
            phase.build(bad, phase.observe(word, 15))

    def test_export(self):
        data = json.loads(phase.REPORT.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(data["wrong_proof_rejected_by_both"], "DecimalPhase53.separate")
        for key in phase.KEYS:
            self.assertTrue(any(line.startswith("theorem DecimalPhase53."+key+" ")
                                for line in data["statements"]), key)
        for name, expected in data["inputs"].items():
            self.assertEqual(sha256((phase.ROOT/name).read_bytes()).hexdigest(), expected, name)
