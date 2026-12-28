import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_guard as d


def split_words(k, middle):
    for a in range(1, 8):
        for c in range(8):
            yield (str(a)+"9"+str(c)+"0"*k+middle+"0"*k+
                   str(7-c)+"9"+str(7-a))


class DecimalGuard(unittest.TestCase):
    def test_short_and_damaged(self):
        with TemporaryDirectory() as w:
            d.controls(Path(w))

    def test_centers(self):
        k, t, limit = 12, 40, 256
        tape, row = d.small(k, t, limit)
        self.assertEqual(len(tape), 8*t)
        plain = d.orbit.direct(196, t)
        ref = plain.splitlines()[:4]
        m = row[2]
        final = plain.splitlines()[-1][5:]
        for mid in ("", "9", "00", "951", "909090099999", "0"*17):
            words = set(split_words(k, mid))
            self.assertEqual(len(words), 56)
            for word in words:
                self.assertEqual(len(word), 2*(k+3)+len(mid))
                trace = d.orbit.direct(word, t).splitlines()
                self.assertEqual(trace[:4], ref)
                w = trace[-1][5:]
                self.assertEqual(w[:m], final[:m])
                self.assertEqual(w[-m:], final[-m:])

    def test_extensions(self):
        for k, t, cap in ((31, 81, 64), (30, 100, 128)):
            _, row = d.small(k, t, cap)
            w = d.orbit.direct(196, t).splitlines()[-1][5:]
            m = min(len(w)//2, row[2])
            ext = subprocess.run([d.db.ENGINE/"decimal_guard", "--extend", str(m)],
                                 input=w, text=True, capture_output=True, check=True)
            a, b, c = map(int, ext.stdout.split())
            r = d.orbit.continuation(w, m, a)
            self.assertEqual((b, c), (r["final_pairs"], r["max_agreement"]))
            with self.assertRaises(ValueError):
                d.orbit.continuation(w, m, a+1)

    def test_summary(self):
        data = json.loads(d.REPORT.read_text())
        self.assertEqual(len(data), 3)
        self.assertEqual([r["fixed_pairs"] for r in data], [73, 934, 13833])
        self.assertEqual([r["continuation"]["steps"] for r in data], [99, 1327, 19558])
        for row, (k, t, limit) in zip(data, d.RUNS, strict=True):
            self.assertEqual((row["zeros"], row["steps"], row["limit"]), (k, t, limit))
            self.assertEqual(row["cuts"]["bytes"], t*8)
            self.assertLessEqual(row["tail_states"], t*limit)
            self.assertEqual(row["continuation"]["initial_pairs"], row["fixed_pairs"])
        for a, b in zip(data[1:], json.loads(d.orbit.REPORT.read_text())["trajectories"]):
            self.assertEqual(a["transcript_sha256"], b["transcript_sha256"])
            self.assertEqual(a["max_agreement"], len(b["first_mismatch"])-1)
