from hashlib import sha256
import json
import unittest

from scripts import decimal_extension as s


class DecimalExtensionTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(s.REPORT.read_text())
        cls.start = cls.data["start"]

    def test_board(self):
        self.assertEqual(s.verify(), self.data)
        self.assertEqual(self.data["pivots"], 21*self.data["complete_blocks"])
        self.assertEqual(self.data["first_growth_mismatch_addition"], 1034)

    def test_gates_and_markers(self):
        rows, last = s.rowbits(self.start, 2)
        q, times = s.audit(self.start, 2, rows)
        self.assertEqual(q, s.pairs(last, len(self.start)+106))
        self.assertEqual(times[:21], self.data["gain_times"])
        self.assertEqual(times[21:], [i+53 for i in times[:21]])
        for r, j, value in [(0, 0, 0), (0, 1, 2), (0, len(self.start), 2), (52, 3, 0),
                            (53, 26, 0), (105, len(rows[0])-2, 0)]:
            with self.subTest(row=r, col=j), self.assertRaises(ValueError):
                bad = rows[:]
                code = bad[r][j]
                new = value if value != code else 1
                bad[r] = bad[r][:j]+bytes([new])+bad[r][j+1:]
                s.audit(self.start, 2, bad)

    def test_free_corner(self):
        # A flat final step can inject a spurious one at the unused corner.
        rows, last = s.rowbits(self.start, 2)
        self.assertEqual(rows[-1][-1], 2)
        rows[-1] = rows[-1][:-1]+b"\x00"
        q, _ = s.audit(self.start, 2, rows)
        expected = s.pairs(last, len(self.start)+106)
        self.assertEqual(q, expected[:-1]+b"\x01")

    def test_splice(self):
        rows, mid = s.rowbits(self.start, 1)
        second, _ = s.rowbits(mid, 1)
        cap = len(self.start)+106
        padded = [r.ljust(cap+1, b"\x02") for r in rows+second]
        s.audit(self.start, 2, padded)
        # A perfectly valid first block can have the wrong successor.
        with self.assertRaises(ValueError):
            s.audit(self.start, 2, padded[:53]*2)
        with self.assertRaises(ValueError):
            s.audit("1"+self.start[1:], 2, padded)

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
