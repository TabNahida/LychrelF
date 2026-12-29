import json
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

from scripts import decimal_centers as c
from scripts import decimal_cohorts as double
from scripts import decimal_fibre as fibre


class DecimalCenters(unittest.TestCase):
    def test_split_and_multiplicity(self):
        for m in range(5):
            keys = Counter(c.code(str(u).zfill(m) if m else "") for u in range(10**m))
            self.assertEqual(len(keys), c.options(m))
            for q, count in keys.items():
                for upper in (True, False):
                    w, n = c.split(m, q, upper)
                    self.assertEqual((len(w), c.code(w), n), (m, q, count))
        for m, q in [(-1, 0), (1, 10), (2, -1), (2, 19), (10, 19**5)]:
            with self.assertRaises(ValueError):
                c.split(m, q)

    def test_inverse(self):
        for m in range(1, 5):
            keys = Counter(fibre.image(i, m) for i in range(10**m))
            for n in range(2*10**m):
                words = list(fibre.splits(n, m))
                self.assertEqual(len(words), keys[n])
                self.assertTrue(all(fibre.image(u, m) == n for u in words))
        table = fibre.backward()
        self.assertEqual(table, json.loads(fibre.TABLE.read_text()))
        self.assertEqual([r["count"] for r in table["classes"]],
                         [135, 360, 1512, 378, 315, 735, 343, 168])
        self.assertEqual(sum(row["count"] for row in table["classes"]), 3946)
        self.assertEqual(fibre.image(5079696, 8), 74776746)

    def test_classes(self):
        report = json.loads(c.REPORT.read_text())
        text = c.RECORDS.read_text()
        self.assertEqual(report["rows_sha256"], sha256(text.encode("ascii")).hexdigest())
        data = [chunk+"\n" for chunk in text.rstrip("\n").split("\n\n")]
        groups, frames = [], []
        for ref, chunk, saved in zip(c.REFERENCES, data, report["references"], strict=True):
            n, group = Counter(), {}
            for counts, rows in c.parse(chunk, ref.WIDTH):
                m = counts["length"]
                for d, t, q, flags in rows:
                    group[d, t, m, q] = flags
                    if flags.startswith("11"):
                        n[m] += c.split(m, q)[1]
                self.assertEqual(dict(**counts, starts_twice=n[m]), saved["counts"][m])
            groups.append(group)
            frames.append(c.s.endpoints(ref))
        self.assertEqual(sum(len(v) for v in groups), 5730)
        depths = c.overlap(*frames)
        self.assertEqual(report["common_depths"], depths)
        results = [c.distinct(frames, groups, depths, hi) for hi in range(c.LAST+1)]
        self.assertEqual(report["distinct_by_limit"], results)
        self.assertEqual([v["digits"] for v in results], [0, 0, 0, 0, 124, 1235, 14465,
                                                          139586, 1849977])
        self.assertEqual(results[-1], dict(sums=1983407, digits=1849977,
                                           sums_thrice=7433, digits_thrice=3946))
        self.assertFalse(any(r["sums_thrice"] for r in results[:-1]))

    def test_reject_records(self):
        hit = "S 3 0 0 0 11\n"
        total = "D 0 53 1 1 1 1 0\n"
        self.assertEqual(len(list(c.parse(hit+total, 3, 0))), 1)
        for text in (hit, total, hit*2+total, hit+total*2, hit.replace("11", "111")+total,
                     hit.replace("3 0", "4 0")+total, hit+total.replace("53", "52")):
            with self.assertRaises(ValueError):
                list(c.parse(text, 3, 0))

    @unittest.skipUnless((c.s.db.ENGINE/"decimal_splices").is_file(), "build with xmake")
    def test_review(self):
        with TemporaryDirectory() as tmp:
            file = Path(tmp)/"hits"
            run = c.s.db.run
            for ref in c.REFERENCES:
                source = SimpleNamespace(WIDTH=4, DIGITS=ref.DIGITS)
                opts = ("decimal_splices", 4, 0, 3, "--start", 3, "--census")
                text = run(*opts, source=source.DIGITS)
                self.assertEqual(run(*opts, "--whole", source=source.DIGITS), text)
                file.write_text(text)
                fast = c.review(source, file, 0, 3)
                self.assertEqual(fast, c.review(source, file, 0, 3, whole=True))
                self.assertEqual(len(list(c.parse(c.compact(fast), 4, 3))), 4)
                for bad in (text+"F\n", text.splitlines()[0]+"\n"+text, text[:-30]):
                    file.write_text(bad)
                    with self.assertRaises(ValueError):
                        c.review(source, file, 0, 3)

    def test_sources(self):
        frame = double.records()
        self.assertEqual(double.source(frame), double.OUTPUT.read_text())
        seed = fibre.d.DIGITS.read_text().strip()
        f = fibre.verify(seed, fibre.backward())
        self.assertEqual(fibre.OUTPUT.read_text(), fibre.source(f))
        for mod in (double.d, fibre.d):
            x = mod.DIGITS.read_text().strip()
            path = c.ROOT/"formal"/(mod.WITNESS.module+".lean")
            self.assertEqual(path.read_text(), mod.WITNESS.source(x))

    def test_proof_reports(self):
        for module in (double.d, double, fibre.d, fibre):
            saved = json.loads(module.REPORT.read_text())
            self.assertEqual(saved["kernel_replay"], ["leanchecker", "nanoda_bin"])
            names = module.WITNESS.names if hasattr(module, "WITNESS") else module.NAMES
            self.assertEqual(saved["theorems"], names)
            for path, digest in saved["inputs"].items():
                self.assertEqual(sha256((c.ROOT/path).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
