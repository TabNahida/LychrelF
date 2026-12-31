"""Coverage of deficit-two patterns, mark locations and sweep certificates."""
from copy import deepcopy
from hashlib import sha256
import json
import re
import subprocess
import unittest

from scripts import decimal_pairs as d

NATIVE = all((d.periods.BIN / name).is_file() for name in d.periods.ENGINES)


class PairTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = json.loads(d.PLAN.read_text())
        cls.report = json.loads(d.REPORT.read_text())

    def test_short_shapes(self):
        # Decode the actual Lean table independently, including the offset
        # of the first adjacent equal bits from the first payment.
        code = (d.ROOT/"formal/DeficitEnds.lean").read_text()
        part = code.split("def ends :", 1)[1].split("def due ", 1)[0]
        shapes = {}
        for a, b in re.findall(r"\((\d+),\s*(\d+)\)", part):
            gap = int(a)
            w = format(int(b), f"0{13+gap}b")[::-1]+"0"
            self.assertEqual(len(w), 14+gap)
            left = next(i for i in range(len(w)-1) if w[i] == w[i+1])
            self.assertEqual(w[-2:], "00")
            self.assertNotIn(w[left:], shapes)
            shapes[w[left:]] = (gap, left-12)
        self.assertEqual(shapes, d.short_cores())
        self.assertEqual(shapes[d.CORE[3]], (5, 2))

    def test_coverage(self):
        self.assertEqual(self.report, d.compute(1, False))
        todo = set(d.finite())
        self.assertEqual(len(todo), 2083)
        self.assertEqual(len(d.cores()), 72)
        for s, (gap, _) in d.cores().items():
            for p in range(max(2*gap, 54), 304, 2):
                w = d.periodic(s, p)
                self.assertEqual(p-2*w.count("1"), 2)
                if s in d.CORE.values():
                    k = len(s)-2
                    self.assertEqual([j for j in range(p) if (w+w)[j:j+2] == "00"], [0, k])
                    if p < 256:
                        self.assertEqual(w in todo, p in (64, 88) or not d.allowed(k, p))
                    if p < 96 or not d.allowed(k, p):
                        continue
                    a = 90
                else:
                    if p-len(s) < 120:
                        self.assertIn(w, todo)
                        continue
                    a = 120
                ref = "".join(w[i % p] for i in range(-a, len(s)+a))
                self.assertEqual(d.wings(s, a), ref)

    def test_marks(self):
        plain, singles, pairs = d.windows(self.plan)
        self.assertEqual(len(plain), 69)
        self.assertEqual(sum(map(len, singles.values())), 62)
        self.assertEqual(set(pairs), {4, 5, 9})
        self.assertEqual(set(d.SPOTS), {-6, -2, 3})
        self.assertEqual([g for g, _ in d.eighteen(self.plan)], list(range(9, 288, 9)))
        self.assertEqual(self.report["windows"]["eighteen"]["tests"], 62)
        self.assertEqual(self.report["short_primitive"][d.periodic(d.CORE[3], 18)], [3, 12])
        for name in self.plan:
            copy = deepcopy(self.plan)
            del copy[name][next(iter(copy[name]))]
            with self.assertRaises(ValueError):
                d.windows(copy)
                list(d.eighteen(copy))

    def test_insertion(self):
        cases = {(k, n): w for k, n, w in d.insertion_cases()}
        self.assertEqual(len(cases), 18)
        for k, s in d.CORE.items():
            for p in range(256, 700, 2):
                n = 256+p % 16
                self.assertEqual((k, n) in cases, not d.allowed(k, p))
                if (k, n) in cases:
                    w = cases[k, n]
                    self.assertEqual(w[:120]+w[120:136]*((p-n)//16)+w[120:], d.periodic(s, p))
        rows = self.report["insertions"]
        self.assertEqual([tuple(row[:2]) for row in rows], list(cases))
        self.assertTrue(all(1 <= i <= 9 and last > 0 for _, _, i, last in rows))

    @unittest.skipUnless(NATIVE, "build both period engines with xmake")
    def test_native_insertion(self):
        self.assertEqual(d.insertions(), self.report["insertions"])
        for engine in d.periods.ENGINES:
            with self.assertRaises(subprocess.CalledProcessError):
                d.periods.native(engine, "insert", stdin="0001 3 1\n")

    def test_lean(self):
        data = json.loads(d.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertIn(data["wrong_proof_rejected_by_both"], d.KEYS)
        for key in d.KEYS:
            self.assertTrue(any(s.startswith("theorem "+key+" ") for s in data["statements"]), key)
        self.assertEqual(set(data["inputs"]), {"formal/"+m+".lean" for m in d.MODULES})
        for path, digest in data["inputs"].items():
            self.assertEqual(sha256((d.ROOT/path).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
