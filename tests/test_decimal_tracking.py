"""Independent sample replays for the decimal twelve-step tracking bounds."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_tracking as d


class DecimalTracking(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads(d.REPORT.read_text())
        cls.ex = d.Exterior()

    def test_exterior(self):
        self.assertEqual(self.record["exterior"], self.ex.profile)
        self.assertEqual(self.record["partition"], d.db.digest(d.TREE))
        self.assertEqual(self.record["neutral"]["maximum"][9], -74)
        self.assertEqual(self.ex.profile["cycle_tail"], [5, 2, 7]*3)
        n, edges = d.moving_graph(self.ex)
        self.assertEqual((n, len(edges), len({u for i,j,u in edges})), (11491, 24774, 231))
        self.assertEqual(self.record["groups"]["levels"][22],
                         self.record["groups"]["levels"][26])
        self.assertEqual(max(row[-1] for row in self.record["groups"]["levels"]), 3)
        self.assertEqual(d.halves.observe(12, self.record["one_round"], 1), ["", "747"])

    def test_inverse(self):
        for m, expected in ((3, [1884, 12180]), (4, [18840, 3398])):
            counts, hits = d.small(self.ex, m, 2)
            self.assertEqual(counts, expected)
            self.assertEqual(hits, [] if m==3 else [(793, 0, (18,), "6")])

    def test_examples(self):
        totals = {}
        for case in self.record["short"]["cases"]:
            for row in [case]+case["boundary"]:
                w = row["seed"]
                turns = len(row["depths"])
                limit = 4 if turns==2 else 10
                gap = len(w)-2*row["depths"][0]
                q = d.dl.sums(w)[row["depths"][0]:]
                self.assertEqual(d.prod(min(x+1,19-x) for x in q), row["count"])
                totals[len(w)] = totals.get(len(w),0) + row["count"]
                # Vary the innermost pairs without changing the first sum.
                k = row["depths"][0]
                self.assertEqual(d.dl.sums(w[k:-k]), tuple(case["sums"])[(10-gap)//2:]
                                 if turns==3 else (18,))
                other = w[:k]+w[k:-k][::-1]+w[-k:]
                self.assertEqual(d.halves.images(w,1)[1], d.halves.images(other,1)[1])
                for j in range(7):
                    history = d.halves.images(w, 12*turns)
                    self.assertTrue(all(t!=t[::-1] for t in history))
                    costs = []
                    for i, k in enumerate(row["depths"]):
                        k += 3*j
                        a,b = history[12*i:12*i+13:12]
                        self.assertGreaterEqual(k, 71)
                        self.assertEqual((a[:k],a[-k:]),(b[:k],b[-k:]))
                        costs.append(len(a)-2*k)
                    self.assertTrue(min(costs)>=0 and max(costs)<=limit)
                    w = d.halves.pad(w)
        self.assertEqual(totals, {145:1, 150:2340, 156:13632})

    def test_group_offsets(self):
        # Reconstruct the actions from actual digits, then peel each group
        # down to its last digit, checking both arithmetic and graph edges.
        _, edges = d.moving_graph(self.ex)
        words = {u for s,t,u in edges}
        cases = self.record["short"]["cases"]
        for case in cases:
            seq = d.halves.images(case["seed"],12*len(case["depths"]))
            cap = 5 if len(seq)==25 else 11
            trace = []
            for a,b in zip(seq,seq[1:]):
                i = (len(a)-cap+1)//2-2
                j = (len(b)-cap+1)//2-2
                growth = len(b)-len(a)
                mode = "L" if j>i else "H" if growth else "O"
                h = int(a[:i])+int(a[-i:][::-1])-10**growth*int(b[:i])
                lo, rem = divmod(int(a[-i:])+int(a[:i][::-1])-int(b[-i:]),10**i)
                self.assertEqual(rem, 0)
                if mode=="L":
                    h -= int(b[i])
                    lo -= int(b[-i-1])
                trace.append((mode,(h,lo),a[i:-i],b[j:-j]))
            for t,(mode,_,_,_) in enumerate(trace[:-7]):
                if mode!="L":
                    continue
                group = trace[t:t+8]
                word = d.encode([(g,d.pack(g,z)) for g,z,a,b in group])
                self.assertIn(word, words)
                while True:
                    self.assertEqual(d.demand(word&31),int(group[0][2][0])+int(group[0][2][-1]))
                    nxt = []
                    for g,(h,lo),a,b in group:
                        amt = int(a or "0")+int(a[::-1] or "0")+h*10**len(a)+lo
                        self.assertEqual(amt,(10 if g=="L" else 1)*int(b or "0"))
                        if len(a)>1:
                            q = int(a[0])+int(a[-1])
                            A = q+10*h-(10 if g=="H" else 1)*int(b[0])
                            B,rem = divmod(q+lo-(10 if g=="L" else 1)*int(b[-1]),10)
                            self.assertEqual(rem, 0)
                            nxt.append((g,(A,B),a[1:-1],b[1:-1]))
                    out = group[-1][3]
                    y = int(out[0])+int(out[-1])
                    if len(out)==1:
                        self.assertEqual(d.finish(word), y)
                        break
                    child = d.encode([(g,d.pack(g,z)) for g,z,a,b in nxt])
                    self.assertIn(child,d.children(word)[y])
                    group,word = nxt,child

    def test_reject(self):
        self.assertEqual(d.height([{1,2},{2},set()]), 3)
        with self.assertRaises(ValueError):
            d.height([{1},{0}])
        with TemporaryDirectory() as tmp:
            file = Path(tmp)/"broken"
            for line in ("0 1 1 1\n0 -1\n","0 2 1 1\n0 0\n","0 1 0 1\n0 0\n"):
                file.write_text(line)
                with self.assertRaises(ValueError):
                    d.layers(file,2,{(0,1,0)})

    def test_kernel_inputs(self):
        modules, keys = d.programs(self.record)
        self.assertEqual(len(keys), 24)
        for name, source in modules.items():
            self.assertEqual(source, (d.ROOT/"formal"/(name+".lean")).read_text())
        proof = json.loads((d.ROOT/"results/decimal_tracking_lean.json").read_text())
        self.assertEqual(proof["wrong_proof_rejected_by_both"], keys[0])
        for path, sha in proof["inputs"].items():
            self.assertEqual(d.db.digest(d.ROOT/path)["sha256"], sha)
        for key in keys:
            self.assertTrue(any(line.startswith("theorem "+key+" ")
                                for line in proof["statements"]))


if __name__ == "__main__":
    unittest.main()
