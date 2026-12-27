"""Check the unrestricted ring proof and the independent literal iteration."""
import json
import subprocess
import unittest

from scripts import half_cycles as half
from scripts import half_panels as table

ENGINE = half.ROOT/"build/native/half_cycles"


class HalfTests(unittest.TestCase):
    def test_panels(self):
        data = table.panels()
        self.assertEqual(table.census(data), dict(panels=71, rows=2677, largest=123,
                                                 lifted=8403, terminal=500, loops=116))
        self.assertEqual(table.lean(data), half.DATA.read_text())
        proof = json.loads(half.LEAN.read_text())
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(proof["wrong_proof_rejected_by_both"], "Half.eventual")
        for key in half.KEYS:
            self.assertTrue(any(line.startswith("theorem "+key+" :") for line in proof["statements"]), key)

    def test_trace_and_totals(self):
        data = half.report(half.TRACES.read_text())
        self.assertEqual(data, json.loads(half.REPORT.read_text()))
        self.assertEqual(data["all_starts_in_regime"], 136376053838)
        self.assertEqual(data["rows"][-1], [44, 21089, 68328114187, 42, 11344707053756,
                                          1031183513589, 37, 11221452971772])
        self.assertEqual(half.classify(84), ("H", 0))
        self.assertEqual(half.classify(164), ("H", 2))
        self.assertEqual(half.classify(11344707053756), ("H", 42))
        self.assertEqual(half.classify(11221452971772), ("F", 37))

    def test_bad_trace(self):
        with self.assertRaisesRegex(ValueError, "incorrect first event"):
            half.report("D 4 1\nF 1 1 8\n", 4)
        with self.assertRaisesRegex(ValueError, "trace incomplete"):
            half.classify(11221452971772, 37)

    @unittest.skipUnless(ENGINE.is_file(), "build half_cycles with xmake")
    def test_native(self):
        small = subprocess.check_output([ENGINE], text=True, input="4 22\n")
        self.assertEqual(small, half.TRACES.read_text().split("D 23 ")[0])
        half.report(small, 22)
        for bounds in ("3 5", "46 41", "46 47"):
            self.assertNotEqual(subprocess.run([ENGINE], text=True, input=bounds,
                                               capture_output=True).returncode, 0)


if __name__ == "__main__":
    unittest.main()
