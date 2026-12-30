from hashlib import sha256
import json
import unittest

from scripts import decimal_seam53 as s


class DecimalSeamTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(s.REPORT.read_text())
        cls.base = s.laps.digits(s.DEPTH).read_bytes().strip()
        cls.word = s.track(s.orbit(cls.base, 53), s.DEPTH)

    def test_report(self):
        self.assertEqual(s.verify(), self.report)
        lengths = self.report["sharp_lengths"]
        self.assertEqual(sorted(lengths), list(range(83, 136)))
        self.assertEqual([lengths[t] for t in (0, 47, 48)], [130, 83, 135])
        core = self.report["recurrent"]
        self.assertEqual(core["sizes"][-2:], [[1196, 1389], [0, 0]])
        self.assertEqual(core["loops"]["projections"], 2556)
        self.assertEqual(core["loops"]["pinned_marked"], 144)

    def test_splice(self):
        b = self.report["boundary"]
        self.assertEqual(b["first"]["solutions"], [[8, 0]])
        self.assertEqual(b["second"]["solutions"], [[0, 3]])
        for case in ("one_reset", "repeat_left"):
            self.assertEqual(b[case]["solutions"], [])
            self.assertGreater(b[case]["remainder"], 0)
            self.assertEqual(b[case]["mod8"], [])
        with self.assertRaises(ValueError):
            s.projection(self.word, self.word)  # wrong phase

    def test_damaged_certificates(self):
        for module, p, n, k in (("SeamBook", 47, 84, 12), ("SeamSeven", 29, 125, 7)):
            tables = s.book(module)
            with self.assertRaisesRegex(ValueError, "endpoints"):
                s.diagrams(self.word, p, n, k, tables[:-1]+[1])
            with self.assertRaisesRegex(ValueError, "unproved implication"):
                s.diagrams(self.word, p, n, k, [1]+[0]*n)
            tables[1] = 2+256*2  # cyclic reference to the very same row
            with self.assertRaisesRegex(ValueError, "diagram reference"):
                s.diagrams(self.word, p, n, k, tables)

    def test_matrix(self):
        self.assertEqual(s.characteristic([[1, 2], [3, 4]]), [1, -5, -2])
        self.assertEqual(s.characteristic([[0, 1], [0, 0]]), [1, 0, 0])
        data = self.report["recurrent"]["spectrum"]
        self.assertEqual(data["trace_square"], 1756092)
        self.assertGreater(data["dominance"], 0)

    def test_formal(self):
        data = json.loads(s.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(data["wrong_proof_rejected_by_both"], s.KEYS[0])
        self.assertEqual(set(data["inputs"]), {"formal/"+m+".lean" for m in s.MODULES})
        for key in s.KEYS:
            self.assertTrue(any(line.startswith("theorem "+key+" ") for line in data["statements"]),
                            key)
        for path, digest in data["inputs"].items():
            self.assertEqual(sha256((s.ROOT/path).read_bytes()).hexdigest(), digest, path)
