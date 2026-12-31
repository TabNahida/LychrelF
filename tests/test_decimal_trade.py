"""Sharp trade-off, invalid certificates and reproducible Lean inputs."""
from hashlib import sha256
import json
import lzma
import unittest

from scripts import decimal_trade as trade
from scripts import decimal_trade_proof as proof


class TradeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = lzma.decompress(proof.CODES.read_bytes())
        cls.tree = trade.Tree(cls.raw)
        cls.report = json.loads(trade.REPORT.read_text())

    def test_shape(self):
        r = self.report
        self.assertEqual(sha256(self.raw).hexdigest(), r["sha256"])
        self.assertEqual(len(self.raw), r["bytes"])
        self.assertEqual({str(k): v for k, v in self.tree.leaves.items()}, r["leaves_by_depth"])
        self.assertEqual(max(self.tree.leaves), 14)
        self.assertEqual(sum(self.tree.leaves.values()), 1484478)
        self.assertEqual(r["edges"], 2*r["leaves"])
        self.assertEqual(r["distinct_branches"], 33991)
        self.assertEqual(self.tree.ceil[0], 5)

    def test_invalid(self):
        for obj in (b"", b"\0", b"\xff"+bytes(17), b"\xff"*15, b"\xff\x06"+bytes(17),
                    b"\xff"+bytes(19)):
            for parse in (trade.Tree, proof.decode):
                with self.subTest(obj=obj, method=parse):
                    with self.assertRaises(ValueError):
                        parse(obj)
        # Legal encoding, wrong prices. The edge inequality must fail.
        with self.assertRaisesRegex(ValueError, "edge"):
            trade.Tree(b"\xff"+bytes(18)).verify()
        with self.assertRaises(ValueError):
            self.tree.value(0)

    def test_examples(self):
        self.assertEqual(trade.examples(self.tree), self.report["examples"])
        for x in (1, 3, 9, 10, 88, 89, 100, 109, 1090, 196, 10**84+1, 10**106-1):
            row = self.tree.orbit(x, 90)
            self.assertLessEqual(max(row["balances"]), 5)
            if x == 196:
                self.assertLess(max(row["balances"][11:]), 0)
        a = self.tree.orbit(10000, 18)
        self.assertEqual((len(a["visits"]), a["gains"]), (11, 6))

    def test_replay(self):
        data = json.loads(proof.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(data["wrong_proof_rejected_by_both"], proof.KEYS[0])
        self.assertEqual(data["tree_sha256"], self.report["sha256"])
        for key in proof.KEYS:
            self.assertTrue(any(s.startswith("theorem "+key+" ") for s in data["statements"]))
        self.assertEqual(set(data["inputs"]),
                         {"formal/"+m+".lean" for m in proof.MODULES+proof.FINAL})
        for name, digest in data["inputs"].items():
            self.assertEqual(sha256((proof.ROOT/name).read_bytes()).hexdigest(), digest)
        sources, order = proof.generate()
        self.assertCountEqual(order, proof.PAIRS)
        self.assertEqual(len(sources), 38)
        self.assertEqual({m+".lean": sha256(t.encode()).hexdigest() for m, t in sources.items()},
                         data["generated"])


if __name__ == "__main__":
    unittest.main()
