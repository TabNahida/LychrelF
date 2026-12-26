from collections import Counter
from hashlib import sha256
import json
import unittest

from scripts import decimal_halves as dh


class DecimalHalves(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.info = json.loads(dh.REPORT.read_text())
        cls.rows = [(int(p),x,int(k)) for line in dh.FINITE.read_text().splitlines()[1:]
                    for p,x,k in [line.split()]]

    def test_small(self):
        hits = set()
        for n in range(10,10000):
            x = y = str(n)
            d = len(x)//2
            for p in range(1,13):
                y = str(int(y)+int(y[::-1]))
                if p != 8 and y.startswith(x[:d]) and y.endswith(x[-d:]):
                    hits.add((p,x))
        self.assertEqual(hits,{(p,x) for p,x,_ in self.rows if len(x) <= 4})

    def test_finite(self):
        self.assertEqual(sha256(dh.FINITE.read_bytes()).hexdigest(),self.info["finite_sha256"])
        self.assertEqual(len({(p,x) for p,x,_ in self.rows}),5578)
        self.assertEqual(len(self.rows),5578)
        self.assertEqual(max(len(x) for p,x,_ in self.rows if p == 11),115)
        for p,x,k in self.rows:
            self.assertEqual(len(dh.observe(p,x,k)),k+1)
        for case in self.info["cases"]:
            p = case["steps"]
            self.assertEqual(case["finite"],sum(t == p for t,_,_ in self.rows))

    def test_templates(self):
        cases = set()
        counts = Counter()
        for row in self.info["templates"]:
            x = dh.template(row)
            self.assertEqual(len(x)//2,row["depth"])
            self.assertEqual(x,dh.shrink(x,row["middle"]))
            while len(x) <= 208:
                self.assertNotIn(x,cases)
                cases.add(x)
                history = dh.observe(12,x,len(row["middle"])-1)
                self.assertEqual(history,row["middle"])
                counts[len(x),1] += 1
                if len(history) == 3:
                    self.assertEqual(history,["6","8142","8184471"])
                    counts[len(x),2] += 1
                if not len(x)%2:
                    self.assertEqual(history,["","747"])
                y = dh.pad(x)
                self.assertEqual(len(y),len(x)+6)
                x = y
        self.assertEqual(len(self.info["templates"]),39)
        for p,x,k in self.rows:
            if p == 12:
                self.assertNotIn(x,cases)
                for j in range(1,k+1):
                    counts[len(x),j] += 1
        self.assertEqual(counts[134,1],4)
        self.assertEqual(counts[137,1],11)
        for n in range(136,209):
            if n != 137:
                self.assertEqual(counts[n,1],(0,11,1,18,0,9)[n%6])
                self.assertEqual(counts[n,2],int(n%6 == 1))
                self.assertEqual(counts[n,3],0)

    def test_limits(self):
        def maxima(field):
            return [tuple(e["rounds"] for e in c[field]["extrema"]) for c in self.info["cases"]]
        digits = [(0,0),(4,7),(1,2),(2,3),(1,2),(1,2),(2,2),(6,7),(0,1),(5,6),(1,3)]
        self.assertEqual(maxima("digits"),digits)
        self.assertEqual(maxima("sums"),digits[:8]+[(0,4),(5,6),(2,3)])
        for case in self.info["cases"]:
            for field in ("digits","sums"):
                table = case[field]
                for e in table["extrema"]:
                    if not e["rounds"]:
                        self.assertIsNone(e["least"])
                        continue
                    x = e["least"]["seed"]
                    if field == "digits":
                        dh.observe(case["steps"],x,e["rounds"])
                    else:
                        d = len(x)//2
                        values = dh.images(x,case["steps"]*(e["rounds"]+1))[::case["steps"]]
                        self.assertEqual([dh.di.pair_sums(x,d) == dh.di.pair_sums(y,d) for y in values],
                                         [True]*(e["rounds"]+1)+[False])

    def test_proof(self):
        self.assertEqual(dh.lean_source(self.info["templates"]),dh.FORMAL.read_text())
        report = json.loads(dh.LEAN.read_text())
        self.assertEqual(report["kernel_replay"],["leanchecker","nanoda_bin"])
        self.assertEqual(report["theorems"],dh.NAMES)
        for path,digest in report["inputs"].items():
            self.assertEqual(sha256((dh.ROOT/path).read_bytes()).hexdigest(),digest)
