"""Uniform affine strips and the exact base-26 special case."""
import json
from itertools import product
import unittest

from scripts import alternating_roots as roots
from scripts.return_seeds import step, value


class AlternatingRootsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.summary = json.loads(roots.REPORT.read_text())
        cls.graphs = cls.summary["graphs"]
        cls.refs = {}
        for _, meta, seed in roots.jobs():
            b = meta["base"]
            if b in (26,114,126,5954):
                cls.refs[b] = meta, seed
            if len(cls.refs) == 4:
                break

    def test_support(self):
        rows = self.summary["rows"]
        self.assertEqual(len({r[0] for r in rows}),210)
        self.assertEqual(sum(r[0]%8 == 2 for r in rows),150)
        self.assertEqual([r[0] for r in rows if r[4] == 2],[114,126,242,834,1794,3702,5954])
        self.assertEqual(sum(r[3] for r in rows),76)
        self.assertEqual(max(r[0] for r in rows),1828994)
        for k, data in self.graphs.items():
            self.assertEqual(len(data["barrier"]),18)
            for j, label in enumerate(("images","roots")):
                item = data[label]
                self.assertEqual(item["rate_hundredths"],roots.RATES[int(k)][j])
                power = item["steps"]-item["offset"]
                self.assertGreaterEqual(item["terminal"]*100**power,
                                        item["scale"]**item["steps"]*item["rate_hundredths"]**power)

    def test_predecessor_enumeration(self):
        for b in (3,4,6,7,26,30):
            for a,c in product((-1,0),range(2)):
                actual = set()
                for t,C in product(range(2*b-1),range(2)):
                    A, slacks = roots.candidates(b,t,a,c,C)
                    if min(slacks) >= 0:
                        actual.add((t,C,A,slacks[0]))
                direct = set()
                for q,A in product(range(2*b-1),(-1,0)):
                    C,x = divmod(q+c,b)
                    y = q+b*a-A
                    if 0 <= y < b:
                        direct.add((x+y,C,A,q))
                self.assertEqual(actual,direct)

    def test_blocked_from_every_cut(self):
        for b in (26,30,34,38,114,126,5954,1828994):
            row = self.graphs[str(26 if b%8 == 2 else 30)]
            for flipped in (False,True):
                sums = roots.evaluate(b,row["barrier"],flipped)
                cuts = set(product((-1,0),range(2)))
                for t in sums:
                    cuts = {(A,C) for a,c in cuts for C in range(2)
                            for A,s in [roots.candidates(b,t,a,c,C)] if min(s) >= 0}
                self.assertFalse(cuts)

    def test_actual_targets(self):
        for b,(meta,seed) in self.refs.items():
            labels = self.graphs[str(26 if b%8 == 2 else 30)]
            invert = meta["carries"][1] == "0"
            sums = roots.evaluate(b,labels["barrier"],invert)
            for u in roots.references(meta,seed):
                for k in (0,1,7):
                    roots.sample(b,meta["width"],u,sums+[b-1]*k,invert)
                if b == 26:
                    count = 689089166900816281600000 if len(u) == 20 else 964724833661142794240000
                    self.assertEqual(roots.lower(b,u,sums,len(u)+36),(1,count))
                    for k in (0,1,7):
                        left = tuple(min(b-1,t) for t in sums)+(25,)*k
                        right = tuple(t-x for t,x in zip(sums+[25]*k,left,strict=True))
                        x = u[:8]+left+u[8:-8]+right[::-1]+u[-8:]
                        self.assertEqual(roots.splits(b,[x[i]+x[-1-i] for i in range(len(x)//2)]),
                                         count*b**k)
                        if k == 0 and len(u) == 20:
                            self.assertEqual(value(b, step(b,x)),
                                32781202231745460560083702393176608680112217023851733071485238186420660521473265)

    def test_reject(self):
        meta,seed = self.refs[26]
        with self.assertRaises(ValueError):
            roots.references(meta,seed[:-1]+(0,))
        neutral = ((25,8,1),(-1,0,0))*3+((25,8,1),)
        roots.check_edge(26,neutral,neutral,25,8)
        with self.assertRaises(ValueError):
            roots.check_edge(26,neutral,neutral,25,7)
        with self.assertRaises(ValueError):
            roots.barrier(26,[[(0,25,8)]],[0]*18)
        with self.assertRaises(ValueError):
            roots.powers(26,[[(0,25,8)]],[1],0)
        replay = json.loads(roots.LEAN.read_text())
        self.assertEqual(replay["wrong_proof_rejected_by_both"],roots.KEYS[0])
        self.assertEqual(len(replay["kernel_replay"]),2)
