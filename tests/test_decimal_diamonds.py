"""Power-of-ten boundaries, conditional sampling and concrete sharpness."""
from hashlib import sha256
import json
import random
import unittest

from scripts import decimal_diamonds as q


class DiamondTests(unittest.TestCase):
    def test_moves(self):
        rng = random.Random(196)
        for n in range(1, 8):
            for _ in range(50):
                p = (rng.randrange(1, 19),)+tuple(rng.randrange(19) for _ in range(n-1))
                expected = set()
                for h in (0, 1):
                    g, unequal, digits = q.t.dawn.evaluate(p, h)
                    expected.add(("".join(q.t.ALPHABET[i] for i in digits), g, not unequal))
                self.assertEqual(set(q.moves("".join(q.t.ALPHABET[i] for i in p))), expected)

    def test_first_returns(self):
        cases = list(q.returns(12))
        self.assertEqual(len(cases), 183)
        self.assertTrue(all(f for _, f, _ in cases))
        self.assertEqual([(p[0], len(p)-1, h) for p, _, h in cases if h],
                         [("455A", 7, [4]), ("7GHC", 11, [8])])
        self.assertTrue(any(not f for _, f, _ in q.returns(13)))

    def test_examples(self):
        record = json.loads(q.REPORT.read_text())
        self.assertEqual(q.calculate(), record)
        self.assertEqual([z["hits"][0][0] for z in record["examples"]], [4, 8, 9, 10])
        self.assertEqual(record["examples"][-1]["observed"], [[0, 48], [1, 49], [2, 50], [13, 52]])
        self.assertEqual(record["error"]["observed"], [[0, 2], [13, 6]])

    def test_proof_sources(self):
        info = json.loads(q.PROOF.read_text())
        self.assertEqual(info["inputs"], {"formal/"+s+".lean": sha256(
            (q.ROOT/"formal"/(s+".lean")).read_bytes()).hexdigest() for s in q.MODULES})
        self.assertEqual(info["wrong_proof_rejected_by_both"], q.KEYS[0])
        self.assertEqual([s.split()[1] for s in info["statements"] if s.startswith("theorem ")],
                         q.KEYS)


if __name__ == "__main__":
    unittest.main()
