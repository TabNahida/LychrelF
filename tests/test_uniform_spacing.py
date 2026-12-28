import json
from math import lcm
import unittest

from scripts import uniform_spacing as p, verify_catalogue_export as replay


def value(b, word):
    return sum(d*b**i for i, d in enumerate(reversed(word)))


def reverse(b, x):
    n = 0
    while x:
        x, r = divmod(x, b)
        n = b*n+r
    return n


def columns(b, x, w, d):
    """Extract carries from remainders of ordinary integer addition."""
    v = reverse(b, x)
    def carry(k):
        m = b**k
        return (x % m+v % m)//m
    return x+v, ([carry(i) for i in range(d+1)], [carry(w-i) for i in range(d+1)])


class UniformSpacing(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(p.REPORT.read_text())

    def test_returns(self):
        for example in self.data["examples"]:
            s, d, g = (example[key] for key in ("ordinary", "depth", "rounds"))
            a, gap, records = 2**s, example["gap"], example["records"]
            phases = len(records[-1][1])
            self.assertEqual(g % phases, 0)
            self.assertEqual(example["bases"][1]-example["bases"][0], gap)
            expected = 21 if phases == 3 else (a-1)**d*(a+1 if phases == 2 else 1)
            self.assertEqual(gap, expected)
            for b, seed in zip(example["bases"], example["words"], strict=True):
                x, w = value(b, seed), len(seed)
                self.assertEqual(w, 2*d+1)
                trace = []
                for i in range(g):
                    group = []
                    for h in range(s+1):
                        x, entry = columns(b, x, w, d)
                        w += int(h == s)
                        self.assertLessEqual(b**(w-1), x)
                        self.assertLess(x, b**w)
                        group.append(entry)
                    trace.append(group)
                    if (i+1) % phases == 0:
                        self.assertEqual(x//b**(w-d), value(b, seed[:d]))
                        self.assertEqual(x % b**d, value(b, seed[-d:]))
                for j, (ks, ls) in enumerate(records):
                    for i, group in enumerate(trace):
                        e, f = trace[i-1][-1]
                        k, l = a*(e[j]+f[j]), a*(e[j+1]-f[j])+group[-1][1][j]
                        for t, (c, r) in enumerate(reversed(group[:-1])):
                            k += (c[j]+r[j+1]) << t
                            l += (c[j+1]+r[j]) << t
                        self.assertEqual((k, l), (ks[i % phases], ls[i % phases]))
        self.assertEqual([e["bases"] for e in self.data["examples"][:2]], [[155, 236], [71, 92]])

    def test_denominators(self):
        for s in (2, 3, 6, 12):
            a = 1 << s
            for d in (2, 5, 13):
                for period in (1, 2):
                    data = p.build(s, d, period)
                    rows = [l for _, l in data[2]]
                    last = 1
                    for row in p.offsets(a, rows):
                        size = lcm(*(y.denominator for y in row))
                        self.assertEqual(size % last, 0)
                        self.assertEqual(size//last, a-1 if len(set(row)) == 1 else a*a-1)
                        last = size
                    self.assertEqual(last, data[-1])
                    p.check_pair(s, d, 3*period, data)
        y = list(p.offsets(4, [l for _, l in p.exception()[2]]))
        self.assertEqual([int(v*21) for v in y[1]], [5, 6, 10])

    def test_parameters(self):
        self.assertEqual(self.data["pairs"], 352)
        self.assertEqual(len(self.data["examples"]), 4)
        for args in ((1, 5), (3, 0), (2, 1, 2), (2, 3, 3)):
            with self.assertRaises(ValueError):
                p.build(*args)
        for count in (0, 1, 3):
            with self.assertRaises(ValueError):
                p.check_pair(2, 2, count, p.build(2, 2, 2))
        with self.assertRaises(ValueError):
            p.check_pair(2, 2, 3, p.exception(), 0)

    def test_proof(self):
        proof = json.loads(p.LEAN.read_text())
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(proof["wrong_proof_rejected_by_both"], p.KEYS[0])
        self.assertEqual(set(proof["inputs"]), {"formal/"+m+".lean" for m in p.MODULES})
        for path, digest in proof["inputs"].items():
            self.assertEqual(replay.digest(p.ROOT/path), digest)
        for key in p.KEYS:
            self.assertIn("theorem "+key+" :", proof["statements"])


if __name__ == "__main__":
    unittest.main()
