"""Small independent checks for the depth bound at spacing twelve."""
import json
import unittest

from scripts import decimal_ceiling as c


class DecimalCeiling(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads(c.REPORT.read_text())
        cls.ex = c.t.Exterior()

    def test_cycle(self):
        table = c.frames(self.ex)
        self.assertEqual(len(table), 36)
        self.assertEqual(c.departures(self.ex), self.record["losses"])
        self.assertEqual(sum(self.record["losses"]), 1134)
        accepted = set()
        for d in range(9):
            a, b, _ = table[4*d+3]
            for q in range(19):
                for carry in (0, 1):
                    hi = a + (q+carry)//10
                    if 0 <= hi < 10 and hi+(b+q)%10 == table[4*((d+3)%9)][2]:
                        accepted.add((d, q))
        self.assertEqual(len(accepted)*19**5*10, self.record["terminal"]["native_trials"])

    def test_smaller_graphs(self):
        rules = c.letters()
        graph = c.start(self.ex, True)
        for k, expected in enumerate(self.record["passage"]["levels"][:4]):
            masks, targets = c.lift(self.ex, *graph, rules, k)
            graph = c.expand(*graph, rules, k, masks, targets)
            self.assertEqual(list(map(len, graph)), expected)
            self.assertEqual(sum(z == k+1 for d, i, z in graph[0]), 36)
        self.assertEqual(self.record["passage"]["shifts"][-1], [33166, 0])

    def test_finite_middles(self):
        # Direct full-width arithmetic and a stationary cut must agree
        # even for a centre with leading zeros.
        maxima = self.record["terminal"]["durations"]
        self.assertEqual((sum(maxima), 8+len(maxima), maxima[-1]), (4965863, 55, 80))
        for r in range(9):
            d = c.BASE+r
            steps = c.horizon(self.ex, d)
            for s in ("0"*13, "9"*13, "0009584312003", "8312796305891"):
                a, u, v, b = c.t.halves.frames()[3]
                x = (a+u)[:d]+s+(v+b)[-d:]
                for j in range(len(steps)):
                    x = str(int(x)+int(x[::-1]))
                    a, u, v, b = c.t.halves.frames()[(j+4)%12]
                    if not x.startswith((a+u)[:d]) or not x.endswith((v+b)[-d:]):
                        break
                    if len(x) != 2*d+13+(j+4)//4:
                        break
                    if any(int(x[h])+int(x[-h-1]) != int((a+2*u)[h])+int((2*v+b)[-1-h])
                           for h in range(d, d+1+(j >= 8))):
                        break
                else:
                    self.fail("unexpected infinite-test candidate")
                self.assertEqual(c.follow(steps, int(s)+int(s[::-1])), j)

    def test_sharp(self):
        self.assertEqual(c.example(), self.record["example"])
        x, y = self.record["example"]
        self.assertEqual(int(x)+int(x[::-1]), int(y))
        self.assertEqual((len(x), len(y)), (151, 152))
        self.assertEqual([row["later"] for row in self.record["recurrent"]], [None, 3, 1])
