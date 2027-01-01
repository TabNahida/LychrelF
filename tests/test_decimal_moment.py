"""Check cubic carry transfers, signed thresholds and both growth proofs."""
from collections import Counter
from hashlib import sha256
import json
import lzma
import re
import unittest

from scripts import decimal_moment as m


class Moment(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(m.REPORT.read_text())

    def test_rates(self):
        self.assertEqual(m.graph_check(), self.data["graphs"])
        for length, factor, power, k in self.data["entries"]:
            self.assertEqual([length, factor, power, k], m.digits(length))
        for i in range(58, 3000):
            n, a, p, k = m.digits(i)
            self.assertEqual(a, 13 if i%2 else 26)
            self.assertLessEqual(307040*11**(n//2-1)*10**(3*k), 4**(n//2-1)*10**p)
        for n in (1, 43, 56):
            with self.assertRaises(ValueError):
                m.digits(n)

    def test_certificates(self):
        for flag, row in enumerate(self.data["operators"]):
            slide = bool(flag)
            a = m.operator(slide)
            v = row["test_vector"]
            self.assertEqual(row, m.proof_rows(slide, a, v))
            with self.assertRaises(ValueError):
                m.proof_rows(slide, a, [0]+v[1:])
            with self.assertRaises(ValueError):
                m.proof_rows(slide, a, [1]*len(v))
            a[0][0] += 1
            with self.assertRaises(ValueError):
                m.proof_rows(slide, a, v)
        with self.assertRaises(ValueError):
            m.positives([[1, 0], [0, 1]])

    def test_direct_leading_17(self):
        # No masks: form all short images by ordinary integer arithmetic.
        upper = 10**5
        seen = {i+int(str(i)[::-1]) for i in range(1, upper)}
        for length in range(2, 6):
            groups = Counter()
            hits = Counter()
            for x in range(10**(length-1), 10**length):
                s = str(x)
                if int(s[0])+int(s[-1]) != 17 or (length%2 and s[length//2] != "0"):
                    continue
                y = x+int(s[::-1])
                groups[y] += 1
                hits[y] += x in seen
            n = length//2-1
            total = sum((4*m.UNIT**n//size**2)*hits[y]**3 for y, size in groups.items())
            self.assertEqual(total, self.data["leading_17_scaled"][n][1+length%2])

    def test_entry_cut(self):
        raw = lzma.decompress(m.nine.ARCHIVE.read_bytes())
        g = m.nine.parse(raw)
        for i in (0, 1):
            with self.assertRaises(ValueError):
                next(m.nine.programs(i, g[i], ratio=(18, 1)))

    def test_proof(self):
        z = json.loads(m.LEAN.read_text())
        raw = lzma.decompress(m.nine.ARCHIVE.read_bytes())
        self.assertEqual(z["graph_sha256"], sha256(raw).hexdigest())
        self.assertEqual(z["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(z["wrong_proof_rejected_by_both"], m.KEYS[0])
        self.assertEqual(z["inputs"], {"formal/"+key+".lean":
                         sha256((m.ROOT/"formal"/(key+".lean")).read_bytes()).hexdigest()
                         for key in (*m.MODULES, m.LAST)})
        self.assertEqual(z["programs"], {key+".lean": sha256(text.encode()).hexdigest()
                         for key, text in m.generated(m.nine.parse(raw))})
        self.assertEqual(re.findall(r"^theorem ([\w.]+)", "\n".join(z["statements"]), re.M),
                         m.KEYS)

    @unittest.skipUnless(m.ENGINE.is_file(), "build decimal_moment to compare both matrices")
    def test_native(self):
        self.assertEqual(m.report(), self.data)


if __name__ == "__main__":
    unittest.main()
