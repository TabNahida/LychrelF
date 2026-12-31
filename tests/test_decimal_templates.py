"""Check the label decoder, horizons and both readers on small graphs."""
from copy import deepcopy
from hashlib import sha256
import json
import subprocess
import unittest

from scripts import decimal_templates as t


class LabelTests(unittest.TestCase):
    def test_lookup(self):
        names, nxt, gains = t.palette()
        shifts, table = t.lookup()
        self.assertEqual(t.SOURCE.read_text(), t.source())
        self.assertEqual(sorted(nxt), list(range(125)))
        self.assertEqual(set(gains), {0, 1})
        for i, s in enumerate(names):
            for c in t.ALPHABET if len(s) == 3 else [""]:
                v = t.pack(s+c)
                self.assertEqual(table[(v//128 + shifts[v%128])%512], i)

    def test_sharp(self):
        d = t.samples()
        self.assertEqual((d["labels"], d["quadruples"], d["safe"]), (125, 269, 26))
        self.assertEqual([s["digits"] for s in d["sharp"]],
                         ["104644650", "10592452959", "164755555745", "1822421224327"])
        self.assertEqual(d["sharp"][2]["hits"], [4])

    def test_integer_profiles(self):
        a, b = t.examples()
        self.assertEqual([len(v["start"]) for v in (a, b)], [132, 140])
        self.assertEqual([(v["growth_steps"], v["matching_inputs"]) for v in (a, b)],
                         [(395, 371), (440, 412)])

    def test_report(self):
        d = json.loads(t.REPORT.read_text())
        self.assertEqual(t.inspect(d["certificates"], d["before"], d["shapes"]), d)
        self.assertEqual([(r["head"], r["final_count"]) for r in d["shapes"]],
                         [("52333", 1283), ("1477", 2270), ("970155", 151),
                          ("3597894", 18), ("882676", 27)])
        self.assertEqual(sum(q["scores"] for q in d["certificates"]), 116967549)
        self.assertEqual(sum(q["transitions"] for q in d["certificates"]), 181928975)
        self.assertEqual(d["before"]["survivors"], 5946767)

    def test_missing_history(self):
        d = json.loads(t.REPORT.read_text())
        proof = d["certificates"][-1]
        broken = deepcopy(proof)
        broken["entries"][0][2] += 1
        with self.assertRaisesRegex(ValueError, "not all leaves"):
            t.verify_history(d["before"], broken)
        d["before"]["entries"].pop()
        with self.assertRaises(ValueError):
            t.verify_history(d["before"], proof)

    def test_lean(self):
        data = json.loads(t.PROOF.read_text())
        self.assertEqual(data["wrong_proof_rejected_by_both"], t.KEYS[0])
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        for file, digest in data["inputs"].items():
            self.assertEqual(sha256((t.ROOT/file).read_bytes()).hexdigest(), digest)


@unittest.skipUnless(all((t.periods.BIN/name).exists() for name in t.periods.ENGINES),
                     "build both period engines first")
class ScoreTests(unittest.TestCase):
    def test_score(self):
        plan = t.PLANS[0]
        data = t.projected(*plan)
        self.assertEqual(t.verify_labels(plan, data), set())
        self.assertEqual(data["scores"], 351)
        data["entries"].pop()
        with self.assertRaisesRegex(ValueError, "unexpected possible"):
            t.verify_labels(plan, data)

    def test_bad_proof(self):
        a, b = [t.periods.BIN/name for name in t.periods.ENGINES]
        cert = subprocess.check_output([a, "scores", "01", "3"])
        for altered in (cert[:12], cert+b"x", b"\0"+cert[1:], b"\xff"*4+bytes(len(cert)-4)):
            s = subprocess.run([b, "scores", "01", "3", "3", "15", "24"], input=altered,
                               capture_output=True)
            self.assertNotEqual(s.returncode, 0)

    @unittest.skipUnless((t.periods.BIN/"decimal_exclusion").exists(), "build decimal_exclusion")
    def test_both_shape_readers(self):
        w, p, *_ = t.SHAPES[0]
        data = t.shape(w, p, "5", 2, [], 1)
        self.assertEqual(data["head"], "5")


if __name__ == "__main__":
    unittest.main()
