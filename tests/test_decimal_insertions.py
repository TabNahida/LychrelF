from hashlib import sha256
import json
import subprocess
import unittest

from scripts import decimal_insertions as di, decimal_streams as ds
from scripts.decimal_depth import unpack


class DecimalInsertions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(di.REPORT.read_text())
        cls.streams = json.loads(ds.REPORT.read_text())

    def test_direct_small(self):
        for width in range(2,5):
            d, m = divmod(width,2)
            limits = [0,0]
            for value in range(10**(width-1),10**width):
                y = x = str(value)
                q = di.pair_sums(x,d)
                good = True
                for k in range(1,20):
                    for _ in range(8):
                        y = str(int(y)+int(y[::-1]))
                    if di.pair_sums(y,d) != q:
                        break
                    good = good and (y[:d], y[-d:]) == (x[:d], x[-d:])
                    if good:
                        limits[0] = max(limits[0], k)
                    limits[1] = max(limits[1], k)
            self.assertEqual(limits, [r["cases"][m]["maxima"][d-1]
                                     for r in self.report["consecutive"]])

    def test_least(self):
        for row in self.report["consecutive"]:
            for case in row["cases"]:
                x = case["least"]["seed"]
                d = len(x)//2
                self.assertEqual(d, case["first_depth"])
                y = x
                end = 8*(10,18)[len(x)%2]
                for t in range(end+9):
                    self.assertNotEqual(y, y[::-1])
                    if t%8 == 0:
                        match = (di.pair_sums(x,d) == di.pair_sums(y,d) if row["sums"] else
                                 (x[:d],x[-d:]) == (y[:d],y[-d:]))
                        self.assertEqual(match, t <= end)
                    if t == end:
                        self.assertEqual(y, case["least"]["last"])
                    y = str(int(y)+int(y[::-1]))
                self.assertEqual(case["all_from"], (128,117)[len(x)%2])
                self.assertLess(case["maxima"][case["all_from"]-2], end//8)

    def test_caps(self):
        r = self.report["census"]
        for case in r["examples"]:
            x, d = case["seed"], case["depth"]
            s = case["schedule"]
            self.assertEqual(x[d:-d], case["input"])
            self.assertEqual(di.middle(s, unpack(s, case["cut"]), x[d:-d]), case["output"])
            y = x
            for _ in range(8):
                y = str(int(y)+int(y[::-1]))
            self.assertEqual(y, x[:d]+case["output"]+x[-d:])
            with self.assertRaises(ValueError):
                di.exclude(s, unpack(s, case["cut"]))
        for key,count in r["replacements"]["empty_cuts"].items():
            s, v = key.split()
            self.assertEqual(di.exclude(s, unpack(s,v)), count)

    def test_table(self):
        lines = di.TABLE.read_text().splitlines()[1:]
        values = {s[:4]: tuple(map(int,s[5:].split())) for s in lines}
        self.assertEqual(len(values), 560)
        self.assertEqual([sum(row) for row in zip(*values.values())],
                         self.report["census"]["totals"])
        self.assertEqual(sum(sum(r[:2]) for r in values.values()), 141181)
        self.assertEqual(sum(values["3333"][:2]), 2466)
        self.assertEqual(sum(values["0060"][:2]), 2)
        self.assertIn("0000",values)
        self.assertTrue(all(int(k)%3 == 0 for k in values))

    def test_replay(self):
        r = json.loads((di.ROOT/"results/decimal_insertions_lean.json").read_text())
        self.assertEqual(r["kernel_replay"], ["leanchecker","nanoda_bin"])
        self.assertEqual(r["theorems"], ["DecimalInsertions.even","DecimalInsertions.odd"])
        for path, digest in r["inputs"].items():
            self.assertEqual(sha256((di.ROOT/path).read_bytes()).hexdigest(), digest)

    def test_spectrum(self):
        self.assertEqual(ds.primitive_graphs(),self.streams["graphs"])
        for r in self.streams["rates"]:
            vs = r["forks"]
            for sign,key in ((1,"lower"),(-1,"upper")):
                x = dict(zip(vs,r[key],strict=True))
                self.assertGreater(min(x.values()), 0)
                den = r["denominator"]
                a = r["numerator"]+(sign < 0)
                for u, row in vs.items():
                    n = max(k for v,k,c in row)
                    lhs = sum(c*den**k*a**(n-k)*x[v] for v,k,c in row)
                    self.assertGreater(sign*(lhs-x[u]*a**n),0)
        paths = self.streams["rates"][0]["forks"]
        x,y = "agahatdd","agbeakdc"
        def lengths(u):
            for v,k,c in paths[u]:
                self.assertEqual(c,1)
                if v in (x,y):
                    yield v,k
                else:
                    for z,t in lengths(v):
                        yield z,t+k
        self.assertEqual(sorted(lengths(x)), [(x,23),(x,24),(y,25),(y,27),(y,39)])
        self.assertEqual(sorted(lengths(y)), [(x,22),(y,16),(y,53)])

    def test_carry_scan(self):
        for i,k in ((True,"extendible"), (False,"finite")):
            self.assertEqual(ds.protection(i), self.streams[k])
        self.assertEqual(ds.guarantee(200),254)
        self.assertEqual(ds.guarantee(200,False)+8,260)
        for example in self.streams["examples"]:
            i = example["phase"]
            x = example["example"]
            q = di.pair_sums(x,200)
            self.assertTrue(ds.matches(q,i))
            self.assertFalse(ds.matches(q,1-i))
            for z in ("", "9990", "0"*55):
                y = x[:200]+z+x[200:]
                for t in range(255):
                    self.assertNotEqual(y,y[::-1])
                    if not z and t == 254:
                        self.assertEqual(y,example["final"])
                    y = str(int(y)+int(y[::-1]))

    def test_extra_pairs(self):
        g, arc, _ = ds.live_graph(ds.EIGHT)
        for phase in (0,1):
            v = ()
            h,l = "", ""
            for j in range(100):
                nxt = g[v][-1]
                a,b = arc[v,nxt][phase]
                h,l,v = h+str(a),str(b)+l,nxt
            for extra in ("", "999999999", "12053589"):
                x = h+extra+l
                for spare in self.streams["extendible"]["spare_pairs"]:
                    for _ in range(8):
                        x = str(int(x)+int(x[::-1]))
                    self.assertEqual((x[:100-spare],x[spare-100:]),(h[:-spare],l[spare:]))

    @unittest.skipUnless((di.ROOT/"build/native/decimal_insertions").is_file(), "build decimal_insertions")
    def test_native(self):
        data = subprocess.check_output([di.ROOT/"build/native/decimal_insertions"], text=True)
        rows = [s[2:].replace(" ","\t") for s in data.splitlines() if s.startswith("V ")]
        self.assertEqual(rows,di.TABLE.read_text().splitlines()[1:])
        for i,r in enumerate(self.report["consecutive"]):
            for m,case in enumerate(r["cases"]):
                self.assertIn(f"P {i} {m} "+" ".join(map(str,case["survivors"]))+"\n",data)
                self.assertEqual([int(line.split()[4+m]) for line in data.splitlines()
                                  if line.startswith(f"B {i} ")][:-1], case["maxima"])


if __name__ == "__main__":
    unittest.main()
