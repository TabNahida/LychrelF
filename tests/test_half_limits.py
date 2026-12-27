"""Check the decision horizon independently of the generated Lean tables."""
import json
import unittest

from scripts import half_limits as limits
from scripts import half_panels


class LimitTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.panels = half_panels.panels()
        cls.plans = list(map(limits.plan, cls.panels))

    def test_certificates(self):
        self.assertEqual(limits.lean(self.plans), limits.DATA.read_text())
        proof = json.loads(limits.LEAN.read_text())
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(proof["wrong_proof_rejected_by_both"], "Half.Time.horizon")
        for key in limits.KEYS:
            self.assertTrue(any(line.startswith("theorem "+key+" ") for line in proof["statements"]), key)

    def test_budget(self):
        data = limits.report(self.panels, self.plans)
        self.assertEqual(data, json.loads(limits.REPORT.read_text()))
        self.assertEqual([data["components"], data["path_lists"]], [342, 840])
        self.assertEqual(data["vector"][0], 258742030)
        self.assertIn([44, 146064, 292133, 4398046511109], data["rows"])
        self.assertIn([100, 458303980139, 916607960283, (1 << 98)+5], data["rows"])
        self.assertTrue(all(0 < r[2] < r[3] for r in data["rows"]))
        self.assertTrue(all(b*100000 <= a*170617 for a, b in zip(data["vector"], data["next_vector"])))

    def test_paths_checked(self):
        bad = self.plans.copy()
        bad[0] = (*bad[0][:-1], [])
        with self.assertRaisesRegex(ValueError, "DAG and path lists disagree"):
            limits.report(self.panels, bad)


if __name__ == "__main__":
    unittest.main()
