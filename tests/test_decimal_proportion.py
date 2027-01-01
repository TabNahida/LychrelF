from collections import Counter
from hashlib import sha256
import json
from unittest import TestCase, skipUnless

from scripts import decimal_proportion as s


def add(x):
    return x+int(str(x)[::-1])


class DecimalProportionTest(TestCase):
    def test_both_widths(self):
        # Recover the parent widths with no carry rules, for every fixed
        # middle and every possible depth through five digits.
        flags = Counter()
        for x in range(1, 10**5):
            y = add(x)
            flags[y] |= 1 if len(str(x)) == len(str(y)) else 2
        for n in range(2, 6):
            for d in range(1, n//2+1):
                counts = Counter()
                for y in range(10**(n-1), 10**n):
                    w = str(y)
                    key = tuple(int(w[j])+int(w[-j-1]) for j in range(d)), w[d:-d]
                    counts[key, flags[y]] += 1
                for q, v in {k for k, _ in counts}:
                    a, b, c, e = [counts[(q, v), j] for j in range(4)]
                    self.assertEqual(s.fixed(q, v), (a+b+c+e, b+e, c+e, e, b+c+e))

    def test_cuts(self):
        s.columns()
        self.assertEqual(s.fixed([1], "1"), (1, 0, 1, 0, 1))
        self.assertEqual(s.fixed([7, 18, 7], "0000"), (56, 0, 0, 0, 0))
        self.assertEqual(s.fixed([7, 18, 7]+[0]*40, ""), (56, 0, 0, 0, 0))
        for q in ([], [0], [19], [1, -1]):
            with self.assertRaises(ValueError):
                s.info(q)
        with self.assertRaises(ValueError):
            s.fixed([2], "0_")
        for data in (["T 1 2 3"], [""], ["T 1 2 3 4 5 6 7", "1 "*11]):
            with self.assertRaises(ValueError):
                s.parse(data)

    def test_dyadic(self):
        for b in range(100):
            for j in range(60):
                k = (2**b*3**j-1).bit_length()
                self.assertLessEqual(2**j*s.fib(b+2), s.fib(k+2))
                self.assertLessEqual(2**j*s.fib(b+2), 2*s.fib((2**b*3**j).bit_length()))
        self.assertEqual(2**20-s.fib(22), 1_030_865)
        for k in range(55):
            self.assertEqual(s.fixed([1]*(k+1), str((k+1)%2))[-1], s.fib(k+2))
            q = [2, 2]+[1]*k
            p, _, g, _, hit = s.fixed(q, str(k%2))
            self.assertEqual((p, g), (6*2**k, s.fib(k+3)))
            self.assertGreaterEqual(hit, g)

    @skipUnless(s.ENGINE.exists(), "build decimal_proportion")
    def test_native(self):
        self.assertEqual(s.native(6), s.census(6))

    def test_totals(self):
        # A direct image set gives independent totals by target and width.
        limit = 100000
        hit = {add(x) for x in range(1, limit)}
        pre, reached, widths = Counter(), Counter(), set()
        for y in range(1, limit):
            t = add(y)
            if t < limit:
                pre[t] += 1
                reached[t] += y in hit
                widths.add((t, len(str(y))))
        nwidth = Counter(t for t, _ in widths)
        for k, n, m, best, goal, size, w in s.census(5)[1]:
            targets = [t for t in pre if pre[t] <= 2**k]
            t0 = min(targets, key=lambda t: (-reached[t], t))
            self.assertEqual((len(targets), sum(nwidth[t] == 2 for t in targets)), (n, m))
            self.assertEqual((best, goal, size, w), (reached[t0], t0, pre[t0], nwidth[t0]))

    def test_report(self):
        r = json.loads(s.REPORT.read_text())
        self.assertEqual(r["targets"][-1], [14, 781883, 41, 10, 239929932, 800, 1])
        rows = [z for z in r["families"] if z[0] == 9]
        self.assertEqual(sum(z[4] for z in rows), 1234620)
        self.assertEqual(sum(z[5] for z in rows), 573)
        self.assertEqual(sum(z[6]+z[7] for z in rows), 9*10**8)
        for row in r["examples"]:
            k = row["k"]
            self.assertEqual(row["fixed_reached"], s.fib(k+2))
            self.assertEqual(row["shorter"], s.fib(k+3))
            self.assertLessEqual(row["global_reached"], s.fib(k+5))

    def test_formal(self):
        data = json.loads(s.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(data["wrong_proof_rejected_by_both"], s.KEYS[0])
        self.assertEqual(set(data["inputs"]), {"formal/"+m+".lean" for m in s.MODULES})
        for key in s.KEYS:
            self.assertTrue(any(line.startswith("theorem "+key+" ") for line in data["statements"]),
                            key)
        for path, digest in data["inputs"].items():
            self.assertEqual(sha256((s.ROOT/path).read_bytes()).hexdigest(), digest, path)
