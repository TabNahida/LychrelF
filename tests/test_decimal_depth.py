from copy import deepcopy
from hashlib import sha256
import json
import subprocess
import unittest

from scripts import decimal_depth as depth, decimal_record
from tests.test_seven_exterior import add

BIN = depth.ROOT / "build/native"
PROGRAMS = [prefix+"decimal_depth"+suffix for prefix in ("", "audit_") for suffix in ("", "_wide")]


class Depth(unittest.TestCase):
    def test_decimal_word(self):
        s = decimal_record.DIGITS.read_text().strip()
        x = s
        sizes = []
        for g in decimal_record.BITS:
            self.assertNotEqual(x, x[::-1])
            sizes.append(len(x))
            y = add(10, x)
            self.assertEqual(len(y)-len(x), int(g))
            x = y
        self.assertNotEqual(x, x[::-1])
        self.assertEqual((len(s), len(x)), (42340, 42354))
        self.assertEqual(s[:21144], x[:21144])
        self.assertEqual(s[-21144:], x[-21144:])
        self.assertEqual(s[21144]+s[-21145]+x[21144]+x[-21145], "3099")
        self.assertEqual(decimal_record.record(s), (x, sizes))
        for bad in (s[1:], "0"+s[1:], s[:-1]+"a", s[:21144]+s[21145:]):
            with self.assertRaises(ValueError):
                decimal_record.record(bad)
        w = decimal_record.WITNESS
        self.assertEqual(w.lean.read_text(), w.source(s))
        proof = json.loads(decimal_record.REPORT.read_text())
        for file, h in proof["inputs"].items():
            self.assertEqual(sha256((depth.ROOT/file).read_bytes()).hexdigest(), h)
        self.assertEqual(proof["theorems"], w.names)
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])

    def test_frontiers(self):
        r = json.loads(depth.REPORT.read_text())
        depth.verify(r)
        self.assertEqual(len(r["scan"]), 147)
        self.assertEqual([len(s) for s in r["cycles"]],
                         [8, 11, 12, 16, 22, 24, 24, 32, 33, 36, 40, 44])
        self.assertEqual(len(set(x[1] for x in r["terminals"])), 127)
        for k in ("cycles", "scan", "terminals"):
            with self.assertRaises(ValueError):
                depth.verify(dict(r, **{k: r[k][1:]}))
        y = deepcopy(r)
        y["terminals"][1] = r["terminals"][0]
        with self.assertRaises(ValueError):
            depth.verify(y)
        for field, val in (("skipped", 2), ("work", -1), ("height", 21144), ("widest", -1)):
            y = deepcopy(r)
            y["scan"][0]["inverse"][field] = val
            with self.assertRaises(ValueError):
                depth.verify(y)

    def test_encoding(self):
        self.assertEqual(depth.unpack("0011", "adcv"), ((0, 0), (-1, 1), (0, 0), (9, 1)))
        for s, word in (("1", "w"), ("0", "e"), ("01", "a"), ("1", "ab"), ("2", "a")):
            with self.assertRaises(ValueError):
                depth.unpack(s, word)
        for s in ("D 2 1 1 0 1 1 1 1 3", "F 10 ab\nD 2 1 1 0 1 1 1 1 1"):
            with self.assertRaises(ValueError):
                depth.parse(s, (2, 1))

    @unittest.skipUnless(all((BIN/f).exists() for f in PROGRAMS), "build the four depth binaries")
    def test_prior_record_with_both_word_sizes(self):
        expected = None
        for prog in PROGRAMS:
            raw = subprocess.check_output([BIN/prog], input="29 10 434 1 -\n", text=True)
            stats, ends = depth.parse(raw, (29, 10))
            self.assertEqual((stats["height"], stats["terminal"]), (434, 78))
            if expected is None:
                expected = ends
                self.assertFalse(any(depth.extendible(s, w) for s, w in ends))
            self.assertEqual(ends, expected)
            self.assertNotEqual(subprocess.run([BIN/prog], input="29 10 434 0 -\n", text=True,
                                               capture_output=True).returncode, 0)


if __name__ == "__main__":
    unittest.main()
