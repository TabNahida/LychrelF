"""Independent short-strip and length checks for the base-five bounds."""
from itertools import product
import json
from math import prod
from pathlib import Path
import subprocess
import unittest

from scripts import quinary_heads as heads, quinary_mass as mass
from scripts.return_seeds import step

BIN = Path(__file__).resolve().parents[1]/"build/native"


def brute(path, lo, hi):
    """Change each input sum, then apply ordinary addition to the complete number."""
    x = path[0]
    result = [0, 0, 0, 0]
    for sums in product(range(9), repeat=hi-lo):
        u = list(x)
        for i, q in enumerate(sums, lo):
            u[i] = min(4, q)
            u[-1-i] = q-u[i]
        actual = mass.along(tuple(u), len(path)-1)
        if any(len(v) != len(w) for v, w in zip(path, actual)):
            continue
        if any(mass.context(actual, j) != mass.context(path, j) for j in (lo, hi)):
            continue
        if mass.pairs(actual[-1]) != mass.pairs(path[-1]):
            continue
        parity = sum(sums) & 1
        result[parity] += prod(5-abs(4-q) for q in sums)
        result[parity+2] += 1
    return tuple(result)


class QuinaryMass(unittest.TestCase):
    def test_heads(self):
        words = heads.DIGITS.read_text().splitlines()
        info, common = heads.verify(words)
        self.assertEqual(info, json.loads(heads.REPORT.read_text()))
        self.assertEqual(heads.source(words, common), heads.SOURCE.read_text())
        self.assertEqual(info["align"], [29, 30])
        self.assertEqual(info["steps"], [69, 70])
        for j, line in enumerate(words):
            x = tuple(map(int, line))
            first = {}
            for t in range(147):
                first.setdefault(len(x), t)
                x = step(5, x)
            self.assertEqual(first[1589], 0)
            self.assertEqual([first[d]-j for d in range(1590, 1594)], [1, 3, 5, 7])
            offsets = [9, 11, 13, 14, 17, 21, 23, 24, 25, 28]
            for d in range(1594, max(first)+1):
                q, r = divmod(d-1594, 10)
                self.assertEqual(first[d], 22*q+offsets[r]+j)
        with self.assertRaises(ValueError):
            heads.verify(words[::-1])

    def test_pointwise_bounds(self):
        report = json.loads(mass.REPORT.read_text())
        powers = report["circuits"]
        table, actual = mass.verify(report["strips"], powers)
        self.assertEqual(report, actual)
        self.assertEqual(len(table), 47)
        self.assertGreater(report["lower"]["1589"][0], 350*10**543)
        self.assertGreater(report["lower"]["1589"][1], 118*10**192)
        for d in (1589, 1590, 1630, 1631, 1715, 1717, 2001, 2140, 3000, 5001, 10000):
            for j, (p, r, off) in enumerate(mass.RATES):
                n = mass.best(table, powers, d, j)
                self.assertGreater(n*r**(d-off), p**(d-off))
        with self.assertRaises(ValueError):
            mass.best(table, powers, 1588, 0)
        with self.assertRaises(ValueError):
            mass.baseline(next(mass.recipes()), [[1, 0, 2, 0]])

    @unittest.skipUnless((BIN/"quinary_entrance").is_file(), "build with xmake")
    def test_small_strips(self):
        paths = [mass.along(tuple(map(int, s)), m) for s, m in
                 (("102340002", 3), ("410210111", 3), ("4321004012", 4), ("110443211230", 5))]
        cases = [mass.task(path, 1, 4, 10000) for path in paths]
        expected = [brute(path, 1, 4) for path in paths]
        self.assertEqual(list(mass.strips(BIN, cases, False)), expected)
        self.assertEqual(list(mass.strips(BIN, cases, True)), expected)
        with self.assertRaises(ValueError):
            list(mass.strips(BIN, [([9]*3, *cases[0][1:])], True))

    @unittest.skipUnless((BIN/"quinary_rates").is_file(), "build with xmake")
    def test_small_circuit(self):
        args = b"0 0 1 1 0\n"
        raw = subprocess.check_output([BIN/"quinary_rates", "--graph"], input=args)
        obj = mass.parse(subprocess.check_output([BIN/"quinary_rates"], input=args).decode())
        mass.check_edges(raw, obj, "0", "0")
        with self.assertRaises(ValueError):
            mass.check_edges(raw, obj, "0", "1")
        with self.assertRaises(ValueError):
            mass.check_edges(raw[:-1], obj, "0", "0")


if __name__ == "__main__":
    unittest.main()
