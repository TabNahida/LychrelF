"""Check the formulas on actual integers and on symmetric binary strings."""
from collections import Counter
import json
import unittest

from scripts import pal_chains as pc


def rev(b, x):
    y = 0
    while x:
        x, a = divmod(x, b)
        y = b*y+a
    return y


def palindromes(d):
    for n in range(1 << ((d-1)//2), 1 << ((d+1)//2)):
        s = bin(n)[2:]
        yield s+s[:d//2][::-1]


class PalindromeChainTests(unittest.TestCase):
    def test_unrestricted(self):
        self.assertEqual(pc.summary(pc.TABLE.read_text()), json.loads(pc.REPORT.read_text()))
        for b in range(2, 257):
            k, a = pc.longest(b)
            self.assertEqual(pc.direct(b, a), k)
        self.assertEqual(pc.longest(3), (5, 1))
        self.assertEqual(pc.longest(7), (8, 1))
        self.assertEqual(pc.longest(11), (6, 3))
        self.assertEqual(pc.longest(10), (4, 1))

    def test_palindromic_targets(self):
        for b, width in [(2, 15), (3, 9), (4, 7), (5, 6), (6, 5), (10, 4)]:
            prior = set()
            for d in range(1, width+1):
                hits, first, images = Counter(), Counter(), [set(), set()]
                for x in range(b**(d-1), b**d):
                    r = rev(b, x)
                    y = x+r
                    if y != rev(b, y):
                        continue
                    g = int(y >= b**d)
                    images[g].add(y)
                    hits[g] += 1
                    if r != x:
                        first[g] += 1
                self.assertEqual(pc.landing(b, d), (hits[0], hits[1], *map(len, images)))
                self.assertEqual(pc.first_hit(b, d), (first[0], first[1]))
                self.assertEqual(pc.both(b, d), len(prior & images[0]))
                prior = images[1]

    def test_spaced_forms(self):
        for d in range(1, 22):
            table = [0]*6
            for s in palindromes(d):
                x = int(s, 2)
                y = x
                k = 1
                while True:
                    y += rev(2, y)
                    y += rev(2, y)
                    if rev(2, y) != y:
                        break
                    k += 1
                    self.assertLessEqual(k, 4)
                    table[2*(k-2)+((x >> 1) & 1)] += 1
                runs = [len(p) for p in s.split("0") if p]
                gaps = [len(p) for p in s.split("1") if p]
                a = set(runs) == {1} and all(g >= 4 for g in gaps)
                z = set(runs) == {3} and all(g == 3 or g >= 5 for g in gaps)
                self.assertEqual(k == 4, a or z, s)
            self.assertEqual(pc.alternate(d), table)

    def test_replays(self):
        for path, keys in ((pc.LEAN, pc.KEYS), (pc.BINARY_LEAN, pc.BINARY_KEYS)):
            proof = json.loads(path.read_text())
            self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
            self.assertEqual(proof["wrong_proof_rejected_by_both"], keys[0])
            for name in keys:
                self.assertIn("theorem "+name+" ", "\n".join(proof["statements"]))
