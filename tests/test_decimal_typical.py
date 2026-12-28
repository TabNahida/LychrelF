import json
from pathlib import Path
import random
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_typical as t
from scripts import proof_replay


def witness(q):
    return "".join(str(min(9,x)) for x in q)+"".join(str(max(x-9,0)) for x in q[::-1])


def sums(word):
    return [int(x)+int(y) for x,y in zip(word,word[::-1])]


class TypicalDecimal(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads(t.REPORT.read_text())
        cls.patterns = cls.report["patterns"]

    def test_prefixes(self):
        self.assertEqual(t.basic(self.patterns),self.report["summary"])
        self.assertEqual(t.cover(self.patterns),(390,11))
        for lost in ("00010","10100111000","011000"):
            with self.assertRaises(ValueError):
                t.cover(set(self.patterns)-{lost})
        with self.assertRaises(ValueError):
            t.cover(set(self.patterns)|{"001"})

    def test_local_equations(self):
        for tag in range(26):
            m,a,c = t.letter(tag)
            for y,moves in enumerate(t.incoming(tag)):
                for q,u in moves:
                    mode,b,d = t.letter(u)
                    self.assertEqual(m,mode)
                    low = q+c-10*d
                    h,r = divmod(q+10*a-b,10 if m == "H" else 1)
                    self.assertEqual((r,h+low),(0,y))
                    self.assertTrue(0 <= h <= 9 and 0 <= low <= 9)

    def test_example(self):
        a = self.patterns["000010"]
        for k in (1,3,7,22):
            core = a["excursion"]*k
            target = "1"+"0"*7+a["left"]+core+a["right"]+"0"*7
            x = witness([int(c,19) for c in target])
            horizon = 8+(61*len(core)-332)//45
            bits = ""
            for j in range(horizon+1):
                self.assertNotEqual(x,x[::-1])
                if j == 6:
                    self.assertEqual(bits,"000010")
                    self.assertEqual(sums(x)[11:13+len(core)],[2]+[9]*len(core)+[3])
                y = str(int(x)+int(x[::-1]))
                bits += str(len(y)-len(x))
                x = y
        with self.assertRaises(ValueError):
            t.whole_example("000010",dict(a,excursion="0"))

    def test_literal_end_loss(self):
        rng = random.Random(7719)
        for _ in range(300):
            q = ([rng.randrange(1,19)]+[rng.randrange(19) for _ in range(4)]
                 +[rng.randrange(18)]+[18]*8+[rng.randrange(18)]
                 +[rng.randrange(19) for _ in range(6)])
            x = witness(q)
            n = str(int(x)+int(x[::-1]))
            g = len(n)-len(x)
            prev = sums(x)
            for a in (6,len(x)-14):
                self.assertEqual(prev[a:a+8],[18]*8)
                outer = int(t.number(prev[:a-3]) >= 10**(a-3))
                i = prev[a-1]+18*prev[a-2]+342*prev[a-3]
                following,cost = t.frame(i,g,outer)
                b = a+(g+cost)//2
                after = sums(n)
                self.assertEqual(after[b],18)
                self.assertLess(after[b-1],18)
                self.assertEqual(following,after[b-1]+18*after[b-2]+342*after[b-3])

    def test_all_front_inequalities(self):
        report = self.report["front"]
        header = " ".join(str(report[k]) for k in ("vertices","edges","iterations","span"))
        text = header+"\n"+" ".join(map(str,t.lean_values()))
        self.assertEqual(t.fronts(text),report)
        self.assertLess(400**165,10**122*73**165)

    @unittest.skipUnless(t.ENGINE.is_file(),"build decimal_typical to check integer vectors")
    def test_integer_vector(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"vector"
            g = "00010"
            a = self.patterns[g]
            t.verify_one(g,a,path)
            data = bytearray(path.read_bytes())
            data[8:16] = bytes(8)
            path.write_bytes(data)
            with self.assertRaises(ValueError):
                t.vector(path,g,a["anchor"],a["graph"])

    def test_permitted_set_cannot_expand(self):
        with self.assertRaisesRegex(ValueError,"unexpected permitted axiom"):
            proof_replay.verify_export(None,"bad",[],axioms=["unlisted"])


if __name__ == "__main__":
    unittest.main()
