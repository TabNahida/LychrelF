from hashlib import sha256
import json
import unittest

from scripts import center_minima as cm, center_powers as cp
from scripts.return_seeds import step


class CenterPowers(unittest.TestCase):
    def test_replay(self):
        seeds = cp.read()
        report = cp.verify(seeds)
        self.assertEqual(report["digits"],10028)
        self.assertEqual([r["switch"] for r in report["switches"]],[323,2307,4289])
        self.assertEqual([(r["offset"],r["phase_four"],r["next_seed"])
                          for r in report["disjoint_orbits"]],[(7,950,951),(13,1362,1363)])
        proof = json.loads(cp.LEAN.read_text())
        for path,digest in proof["inputs"].items():
            self.assertEqual(sha256((cp.ROOT/path).read_bytes()).hexdigest(),digest)
        self.assertEqual(proof["digit_index_sha256"],sha256(cp.REPORT.read_bytes()).hexdigest())
        row = proof["modules"][cp.NAME]
        self.assertEqual(row["source_sha256"],sha256(cp.source(seeds).encode()).hexdigest())
        self.assertEqual(row["bases"],[1446,1794,3702])
        self.assertEqual(row["kernel_replay"],["leanchecker","nanoda_bin"])
        self.assertEqual(row["wrong_proof_rejected_by_both"],"Catalogue.base1446")

    def test_literal(self):
        for job,seed in zip(cp.JOBS,cp.read(),strict=True):
            b,bits,c,_,w,_ = job
            def word(k):
                return cp.pairs.insert(seed,w,int(c[-1])*(b-1),b,k)
            for k in (0,1,17):
                x = word(k)
                for flag in bits:
                    self.assertNotEqual(x,x[::-1])
                    y = step(b,x)
                    self.assertEqual(len(y)-len(x),int(flag))
                    x = y
                self.assertEqual(x,word(k+bits.count("1")//2))
            damaged = seed[:-1]+((seed[-1]+1)%b,)
            with self.assertRaises(ValueError):
                cp.pairs.certify(job,damaged)

    def test_exclusions(self):
        data = json.loads(cm.REPORT.read_text())
        audit = data["exterior"]
        self.assertEqual(data,cm.verify(audit))
        self.assertEqual([len(data["first"][str(p)]) for p in range(3,8)],[4,165,0,12,1])
        self.assertEqual(len(audit["cycles"]),8)
        for p,expected in [(8,(21,35,3)),(9,(29,14317,87))]:
            trees = [row for s,row in audit["trees"].items() if len(s)==p]
            self.assertEqual((len(trees),sum(n for n,d in trees),max(d for n,d in trees)),expected)
        self.assertEqual({s:r[1] for s,r in audit["inverse"].items()},
                         {"four":604,"flat":661774,"neutral":8188})
        self.assertEqual({row[0] for row in audit["cycles"]},{1785,3995})
        audit["cycles"][0][-2] += 1
        with self.assertRaises(ValueError):
            cm.verify(audit)

    def test_unequal_periods(self):
        n = cm.BASE-1
        errors = {(0,1,-1),(0,-1,1)}
        for d in range(85,n,85):
            for e in errors:
                q = [2*d+t for t in e]
                for growth in map(int,cm.ALT):
                    self.assertTrue(max(q)<n or min(q)>n)
                    k = int(min(q)>n)
                    low = [s-n*k for s in q]
                    high = low[-growth:]+low[:-growth]
                    self.assertGreater(len(set(high)),1)
                    q = [a+b for a,b in zip(high,low,strict=True)]
                self.assertGreater(len(set(q)),1)
