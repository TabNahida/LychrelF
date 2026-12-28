import json
import random
import unittest

from scripts import copy_budget as c


class CopyBudget(unittest.TestCase):
    def test_product(self):
        summary = c.upper()
        self.assertEqual(summary, json.loads(c.REPORT.read_text())["upper"])
        self.assertEqual(summary["raw_edges"], 18*19**4*4)
        self.assertEqual((summary["maximum"], summary["maximum_196"]), (10, 7))
        self.assertEqual(summary["inequalities"], 6462)

    def test_arithmetic(self):
        rng = random.Random(110)
        for x in ("1", "9", "10", "90", "196", "909090", "10999", "100000000"):
            for n in range(16):
                for t in range(20):
                    v = "".join(str(rng.randrange(10)) for _ in range(n))
                    k = (3*t+(7 if x == "196" else 10))//5
                    self.assertIsNone(c.collision(x, v, k, t), (x, v, k, t))

    def test_lower(self):
        self.assertEqual(c.lower(), json.loads(c.REPORT.read_text())["lower"])
        self.assertEqual(c.collision("9", "99", 4, 5), 5)
        x, v = c.templates()
        x[0][-1] = (x[0][-1]+1) % 19
        with self.assertRaises(ValueError):
            c.check_cycle(x, 39, 20, False)
        v[0][25:28] = [9]*3
        with self.assertRaises(ValueError):
            c.check_cycle(v, 25, 18, True)

    def test_proof(self):
        result = json.loads(c.LEAN.read_text())
        self.assertEqual(result["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(result["wrong_proof_rejected_by_both"], c.KEYS[0])
        self.assertEqual(set(result["inputs"]), {"formal/"+m+".lean" for m in c.MODULES})
        for path, digest in result["inputs"].items():
            self.assertEqual(c.proof_replay.replay.digest(c.ROOT/path), digest)
        for key in c.KEYS:
            self.assertIn("theorem "+key+" :", result["statements"])

    @unittest.skipUnless((c.ROOT/"build/native/copy_budget").is_file(), "build with xmake")
    def test_search(self):
        c.native()
