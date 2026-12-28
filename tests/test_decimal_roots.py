from itertools import product
import json
from hashlib import sha256
import unittest

from scripts import decimal_roots as r


class DecimalRoots(unittest.TestCase):
    def test_parent_detector(self):
        reached = {r.add(str(i)) for i in range(1, 10_000)}
        for y in range(1, 10_000):
            self.assertEqual(r.parent(str(y)), str(y) in reached, y)

    def test_examples(self):
        data = r.report()
        self.assertEqual(data, json.loads(r.REPORT.read_text()))
        self.assertEqual(data["columns"], [1444, 4, 18])
        head = data["examples"][:4]
        self.assertEqual({(c["steps"], c["digits"]) for c in head}, {(57, 28)})
        self.assertEqual({c["common_image"] for c in head}, {"9442681822581660752291773438"})

    def test_free_choices(self):
        for seed in (1, 9, 10, 196, 4994, 10001, 1098900):
            rows = [r.example(seed, 102, "".join(bits)) for bits in product("01", repeat=4)]
            self.assertEqual(len({c["root"] for c in rows}), 16)
            self.assertEqual(len({c["common_image"] for c in rows}), 1)
        self.assertTrue(r.example(196, 22, "")["root"])

    def test_bad_arguments(self):
        for args in ((196, 101, "0000"), (196, 102, "1x"), ("01", 54, "11"),
                     ("9"*29, 54, "11"), (196, "10x", ""), (196, 0, "")):
            with self.assertRaises(ValueError):
                r.db.run("decimal_roots", *args)

    def test_lean_sources(self):
        proof = json.loads((r.ROOT/"results/decimal_roots_lean.json").read_text())
        self.assertEqual(proof["wrong_proof_rejected_by_both"], "DecimalRoots.wave")
        self.assertIn("theorem DecimalRoots.conditional :", proof["statements"])
        for name, digest in proof["inputs"].items():
            self.assertEqual(sha256((r.ROOT/name).read_bytes()).hexdigest(), digest)
