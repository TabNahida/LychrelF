"""The sharp age for the decimal 121000 prefix."""
import json
import unittest

from scripts import decimal_dawn as dawn


class DawnTests(unittest.TestCase):
    def test_arithmetic(self):
        report = json.loads(dawn.REPORT.read_text())
        cases = [dawn.witness(x, n) for n, x in dawn.STARTS.items()]
        self.assertEqual(cases, report["witnesses"])
        self.assertEqual(cases[0]["visits"][:5], [25, 28, 29, 30, 31])
        self.assertEqual(cases[1]["visits"][:3], [29, 30, 31])
        self.assertEqual(cases[1]["growth"][28:63], dawn.RECORD)
        self.assertEqual(len(dawn.RECORD), 35)
        self.assertEqual(dawn.evaluate([8, 16, 8, 0, 0, 0], 0),
                         (0, True, [17, 12, 17, 0, 0, 0]))
        with self.assertRaises(ValueError):
            dawn.witness(29, 28)

    def test_minima_and_exports(self):
        data = json.loads(dawn.LEAN.read_text())
        self.assertEqual(data["wrong_proof_rejected_by_both"], dawn.KEYS[0])
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(tuple(line.split()[1] for line in data["statements"]
                               if line.startswith("theorem ")), dawn.KEYS)
        rows = json.loads(dawn.REPORT.with_name("decimal_dawn_centres.json").read_text())
        self.assertEqual([int(r["least"]) for r in rows], list(dawn.STARTS.values()))
        self.assertEqual([r["width"] for r in rows], [56, 54])
        for r in rows:
            self.assertGreater(int(r["count_at_first_width"]), 0)
            self.assertEqual(dawn.witness(int(r["least"]), r["step"])["output"], r["output"])

    def test_inverse_rules(self):
        masks = dawn.inverses()
        # A first pair with sum eleven can only come from a flat step.
        self.assertEqual({q for q, _ in masks[26][11]}, {5})
        self.assertFalse(masks[27][11])
        self.assertTrue(dawn.covered(3+5*32, 2, 4, {(1, 3): 3}))
        self.assertFalse(dawn.covered(3+5*32, 2, 3, {(1, 3): 3}))

    def test_native_certificate(self):
        engine = dawn.ROOT / "build/native/decimal_dawn"
        if not engine.is_file():
            self.skipTest("build decimal_dawn to run the C++ audit")
        raw = dawn.compute(engine)
        self.assertEqual(dawn.verify(raw), json.loads(dawn.REPORT.read_text()))
        with self.assertRaises(ValueError):
            dawn.verify(raw.replace("rank 2 353 1", "rank 2 353 2"))

    def test_small_cuts(self):
        engine = dawn.ROOT / "build/native/decimal_dawn_centres"
        if not engine.is_file():
            self.skipTest("build decimal_dawn_centres to run the short census")
        data = dawn.small_centres(dawn.compute(engine, "--small"))
        self.assertIn((2, 4, 10076, 77), data)
        self.assertIn((3, 2, 110594, 470), data)


if __name__ == "__main__":
    unittest.main()
