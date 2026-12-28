import json
from math import prod
import unittest

from scripts import decimal_gap as g


class DecimalGap(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(g.REPORT.read_text())

    def test_lookahead_and_locks(self):
        for m in (1,2,11,100):
            for n in (0,1,2,7,25):
                w = g.word(m,n)
                self.assertEqual(len(w), 10*m+8+n)
                q = g.d.decode(w)
                z = g.trace(q,g.ODD if n%2 else g.EVEN)
                self.assertEqual(z[1:1+10*m], bytes([18])*(10*m))
        with self.assertRaises(ValueError):
            g.trace(g.d.decode(g.word(1)),g.ODD)
        with self.assertRaises(ValueError):
            g.word(0)

    def test_closed_set(self):
        common,roots = g.check_prefix(g.BLOCK)
        trap = g.closure(roots)
        self.assertEqual(common, self.data["common"])
        self.assertEqual(trap, self.data["trapped"])
        self.assertEqual((len(trap["states"]),len(trap["edges"])), (24,24))
        self.assertTrue(all(row[4] in (2,3) for row in trap["states"]))
        self.assertTrue(all(row[3] >= 4 and row[5] >= 4 for row in trap["states"]))

    def test_two_separate_windows_with_integers(self):
        for j,tags in enumerate((g.EVEN,g.ODD)):
            mids = g.windows(tags)
            self.assertEqual(mids,self.data["windows"][j])
            q = g.d.decode(g.word(1,j))
            _,z,_ = g.edge(q,tags[0]//2%2)
            for k,(word,path) in enumerate(zip((q,z), mids, strict=True)):
                ends = g.d.example(word,"_")
                a = len(word)
                x = ends[:a]+path[0]+ends[a:]
                for t,center in enumerate(path[1:],1):
                    x = str(int(x)+int(x[::-1]))
                    self.assertEqual(x[a:-a],center)
                    self.assertEqual(x == x[::-1],k+t == 7)
        with self.assertRaises(ValueError):
            g.center("9091909",g.EVEN,True)

    def test_mixed_blocks_and_counts(self):
        choices = self.data["fourteen"]
        self.assertEqual(len(set(choices)),132)
        self.assertEqual(sum(prod(1+min(v,18-v) for v in g.d.decode(b)) for b in choices),
                         108211056608)
        for block in (choices[0]+g.BLOCK, g.BLOCK+choices[-1], choices[4]+choices[1]):
            common,roots = g.check_prefix(block)
            self.assertEqual(common[-1],"2"+"I"*len(block))
            self.assertEqual(g.closure(roots),self.data["trapped"])
            x = g.d.example(g.d.decode("1"+block+g.END),"_")
            for _ in range((4*len(block)+14)//3):
                x = str(int(x)+int(x[::-1]))
                self.assertNotEqual(x,x[::-1])
        counts = self.data["counts"]
        self.assertEqual(counts["10"],[1,86400])
        self.assertEqual(counts["14"],[132,108211056608])
        self.assertEqual(counts["100"][0],55975188634892004450799808891901704)
        for n in range(48,101):
            self.assertEqual(str(n) in counts,n%2 == 0)

    def test_lean_sources(self):
        from scripts import proof_replay as pr
        info = json.loads((g.ROOT/"results/decimal_gap_lean.json").read_text())
        self.assertEqual(info["kernel_replay"],["leanchecker","nanoda_bin"])
        for name,digest in info["inputs"].items():
            self.assertEqual(pr.replay.digest(g.ROOT/name),digest)

    @unittest.skipUnless((g.d.db.ENGINE/"decimal_gap").exists(), "xmake -b decimal_gap")
    def test_graph_and_exact_bounds(self):
        text = g.d.db.run("decimal_gap")
        self.assertEqual(g.report(text),self.data)
        with self.assertRaises(ValueError):
            g.vectors(text+text.splitlines()[0]+"\n")
        with self.assertRaises(ValueError):
            g.rates({0:[(1,1)],1:[(1,1)]},{0:(1,1),1:(2,2)},False)
