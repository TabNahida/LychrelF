"""Unrestricted reverse-and-add images and the power-of-two subfamilies."""
import json
import unittest

from scripts import two_widths as tw
from scripts.return_seeds import step, value


class TwoWidthsTests(unittest.TestCase):
    def test_reports(self):
        self.assertEqual(json.loads(json.dumps(tw.verify())),json.loads(tw.REPORT.read_text()))
        log = json.loads(tw.LEAN.read_text())
        self.assertTrue(log["wrong_proof_rejected_by_both"])
        self.assertEqual(len(log["kernel_replay"]),2)
        for name in tw.KEYS:
            self.assertIn("theorem "+name,"\n".join(log["statements"]))

    def test_direct_small(self):
        for b in range(2,12):
            prior = set()
            for d in range(1,15):
                if b**d > 25000:
                    break
                same, larger = set(),set()
                for x in range(b**(d-1),b**d):
                    a,r = x,0
                    for _ in range(d):
                        a,t = divmod(a,b)
                        r = r*b+t
                    (same if x+r < b**d else larger).add(x+r)
                c = tw.census(b,d)
                self.assertEqual(c[2:6],[len(same),len(prior),len(same&prior),len(same|prior)])
                if d >= 2:
                    direct = [value(b,x) for x in tw.words(b,d)]
                    self.assertEqual(set(direct),same&prior)
                    self.assertEqual(len(set(direct)),len(direct))
                prior = larger

    def test_uniformity(self):
        for b in (3,4,5,6,11,1000,15001,2**100):
            a = tw.graph(b)
            k = tw.kind(b)
            for tab, p, q in ((tw.DOUBLE,False,False), (tw.PALINDROME,True,False),
                              (tw.FROM_PALINDROME,False,True)):
                self.assertEqual(tw.counts(a,40,p,q),tw.series(tab[k],41))
        self.assertEqual(tw.census(10,10),[10,10,1107729,651605,21,1759313,8998240687,8,0])
        self.assertEqual(tw.census(10,100)[4],202446061219626491523096)

    def test_bad_series_and_choice(self):
        with self.assertRaises(ValueError):
            tw.rational(tw.graph(4),([0,1,1],[1,0,-2,0,-3,0,-2]))
        with self.assertRaises(ValueError):
            tw.graph(1)
        with self.assertRaises(ValueError):
            tw.target(6,8)

    def test_short_positive_times(self):
        expected = {3:[2],4:[1],5:[1,3],6:[1,2],7:[1,1,2,3,12]}
        for b in (4,8,16,256,2**32):
            for d, times in expected.items():
                observed = []
                for z in tw.words(b,d):
                    if d == 7 and z == tw.target(b,d):
                        continue
                    x = z
                    for t in range(1,b.bit_length()+13):
                        x = step(b,x)
                        if x == x[::-1]:
                            observed.append(t)
                            break
                        if b == 4 and t == 6 and z == (1,2,2,2,2,2,1):
                            self.assertEqual(x,tw.power(4,1,0))
                            break
                    else:
                        self.fail((b,z))
                if b == 4:
                    self.assertEqual(sorted(observed),times)
                else:
                    self.assertEqual(sorted(observed),
                                     [1]*len(times) if d != 7 else [1]*5+[b.bit_length()+1])

    def test_shifts(self):
        for b in (2,4,8,16,256,2**32):
            for j,k in ((0,0),(1,0),(2,7),(111,6),(1,40)):
                word = tw.power(b,j,k)
                self.assertEqual(len(word),8+2*j+k)
                original = value(b,word)
                for i in range(1,k+3):
                    for _ in range(b.bit_length()):
                        self.assertNotEqual(word,word[::-1])
                        word = step(b,word)
                    v = original*b**i
                    if i == k+2:
                        v += (b**2-1)*b**(j+k+3)
                    self.assertEqual(value(b,word),v)

    def test_exact_profiles(self):
        for b in (4,8,32,256,2**25):
            for d in (7,8,9,10,100,101):
                y = tw.target(b,d)
                if d <= 10:
                    self.assertIn(y,list(tw.words(b,d)))
                if d > 7:
                    self.assertEqual(y,step(b,tw.power(b,0,d-8)))
                # Construct both parents from their opposite sums.
                for p,sums,mass in ((d,[1,0,2*b-2]+([2*b-3] if d >= 8 else []),
                                  1 if d == 7 else 2),
                                  (d-1,[b+1,b-1,b-3],b*(b-2)**2)):
                    sums += [2*b-2]*(p//2-len(sums))
                    lo = [max(int(i == 0),s-b+1) for i,s in enumerate(sums)]
                    hi = [min(b-1,s) for s in sums]
                    size = 1
                    for a,c in zip(lo,hi,strict=True):
                        size *= c-a+1
                    self.assertEqual(size,mass)
                    core = (b-2 if d == 7 else b-1,)*(p%2)
                    source = tuple(lo)+core+tuple(s-a for s,a in zip(sums,lo))[::-1]
                    self.assertEqual(step(b,source),y)
                    self.assertNotEqual(source,source[::-1])
