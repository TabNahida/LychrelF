from hashlib import sha256
import json
import unittest

from scripts import decimal_reset as reset


class DecimalReset(unittest.TestCase):
    def test_direct_digits(self):
        seen = {}
        for x in range(1, 10001):
            w = str(x)
            z = str(x+int(w[::-1]))
            d = 10**(len(z)-len(w))
            for j in range(1, len(w)+1):
                a, c = reset.signal.gate(w, z, d, j)
                if a != d*c-1:
                    continue
                q = tuple(reset.laps.sums(w.encode(), j))
                out = d, c, z[:j], z[-j:], tuple(reset.laps.sums(z.encode(), j))
                self.assertEqual(seen.setdefault(q, out), out)
                self.assertEqual(reset.outside(q), out)
                f = int(w[:j])+int(w[-j:][::-1])
                t = int(z[:j])+int(z[-j:][::-1])
                if d == 10:
                    self.assertEqual(q[-1], 9)
                if d == 10 or (f+1) % 11 == 0:
                    self.assertEqual((t+1) % 11, 0)
        self.assertGreater(len(seen), 20)

    def test_trigger(self):
        on = reset.small("99279990000450020001", 7)
        off = reset.small("906999017001001", 6)
        self.assertEqual(on["growth"], off["growth"])
        self.assertEqual(on["carry"], reset.ON)
        self.assertEqual(off["carry"], reset.OFF)
        self.assertEqual([v["q"][7] for v in (on, off)], [9, 2])
        self.assertEqual(sum(a != b for a, b in zip(reset.ON, reset.OFF)), 1)
        for g in ("10000100", "10000101"):
            self.assertEqual(reset.obstruction(g, reset.ON, [(0, 8)])["columns"], 2)
            complemented = "".join(str(1-int(c)) for c in reset.ON)
            self.assertEqual(reset.obstruction(g, complemented, [(0, 8)])["columns"], 2)
        with self.assertRaises(ValueError):
            reset.obstruction(on["growth"], reset.OFF, [(0, 8)])

    def test_short_runs(self):
        for item in reset.signal.observed():
            for j in (79, 80, 81):
                record = reset.maximum(item, j)
                self.assertEqual(record["maximum"], 106+2*(j-79))
                self.assertGreaterEqual(record["leading"], 10)
                self.assertNotEqual(record["trailing"], 9)
        with self.assertRaises(ValueError):
            reset.obstruction("10", "01", [(0, 3)])
        with self.assertRaises(ValueError):
            reset.obstruction("10", "011", [(0, 2)])

    def test_full_exclusion(self):
        expected = json.loads(reset.REPORT.read_text())
        self.assertEqual(reset.evaluate(), expected)
        self.assertEqual(expected["triple"]["columns"], 14)
        self.assertEqual(expected["triple"]["retained"][-1], [15, 242, 46093])

    def test_lean(self):
        data = json.loads(reset.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertIn(data["wrong_proof_rejected_by_both"], reset.KEYS)
        for key in reset.KEYS:
            self.assertTrue(any(line.startswith("theorem "+key+" ") for line in data["statements"]))
        self.assertEqual(set(data["inputs"]), {"formal/"+m+".lean" for m in reset.MODULES})
        for path, digest in data["inputs"].items():
            self.assertEqual(sha256((reset.ROOT/path).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
