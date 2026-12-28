from hashlib import sha256
import json
import unittest

from scripts import decimal_crowds as c


class DecimalCrowds(unittest.TestCase):
    def test_whole_runs(self):
        # The right half of a long run can lie outside the measured strip.
        self.assertEqual(c.counts("9"*12, 5), ([1, 2, 3, 4, 5], [12]*5))
        self.assertEqual(c.counts("1000000000", 4), ([0, 1, 2, 3], [0, 8, 8, 8]))
        self.assertEqual(c.counts("000".join(["196", "196"]), 3)[0], [0, 1, 0])
        with self.assertRaises(ValueError):
            c.counts("1001", 2)

    def test_thresholds(self):
        for n in range(1, 140):
            self.assertEqual(c.guaranteed(n), max([k for k in range(1, n+1)
                                                    if c.enough(n, k)], default=0))
        for s in [1, 2, 10, 100, 1000, 10**30]:
            self.assertTrue(c.enough(15*s**21, s**11))

    def test_scales(self):
        data = c.report()
        self.assertEqual(data, json.loads(c.REPORT.read_text()))
        small, large = data["scales"][1], data["scales"][5]
        self.assertLess(small["power_bits"], small["square_bits"])
        self.assertGreater(large["power_bits"], large["square_bits"])
        self.assertEqual(large["power_bits"], 233015459453045709464)
        for r in data["samples"]:
            self.assertEqual(r["end_counts"][0], r["active_cells"])
            self.assertEqual(r["end_counts"][-1], r["rows"]*r["columns"])

    def test_proof(self):
        data = json.loads(c.LEAN.read_text())
        self.assertEqual(data["wrong_proof_rejected_by_both"], "DecimalCrowds.stronger")
        for key in ["batch", "energy", "conditional", "scales", "timescale"]:
            self.assertIn("theorem DecimalCrowds."+key+" :", data["statements"])
        for name, expected in data["inputs"].items():
            self.assertEqual(sha256((c.ROOT/name).read_bytes()).hexdigest(), expected, name)
