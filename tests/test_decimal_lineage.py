from collections import Counter, defaultdict
import json
import random
import subprocess
import unittest

from scripts import decimal_lineage as s, decimal_strip as d
from tests.test_decimal_grid import counts

g = s.grid


class DecimalLineageTest(unittest.TestCase):
    def compare(self, words, expected):
        self.assertEqual(g.batch(words, s.ENGINE, len(s.COLUMNS)), expected)
        self.assertEqual([s.literal(w) for w in words], expected)

    def test_exhaustive(self):
        for w in range(2, 6):
            words = range(10**(w-1), 10**w)
            parents = Counter(d.step(x) for x in words)
            groups = defaultdict(list)
            for x in words:
                if d.step(x) >= 10**w:
                    groups[d.orbit(x, 2)].append(x)
            cases = [xs for xs in groups.values() if d.pair(xs[0], 0) >= 12]
            self.assertTrue(all(d.pair(x, 0) >= 12 for xs in cases for x in xs))
            self.compare([str(xs[0]) for xs in cases],
                         [(*counts(xs, parents), len({d.step(x) for x in xs})) for xs in cases])

    def test_nines(self):
        words = ["9"+"9"*n+"0"*n+"8" for n in range(1, 60)]
        words.extend("9"+"0"*n+"5"+"9"*n+"8" for n in range(1, 60))
        words.extend("3"+"9"*k+str(i)+"0"*k+"9" for i in range(10) for k in range(1, 5))
        expected = [s.literal(w) for w in words]
        self.assertEqual(g.batch(words, s.ENGINE, len(s.COLUMNS)), expected)

    def test_random(self):
        rng = random.Random(196)
        words = ["8"+"".join(str(rng.randrange(10)) for _ in range(w-2))+str(rng.randint(4, 9))
                 for w in (*range(2, 65), 93, 107, 188, 3829, 5142, 9101)]
        expected = [s.literal(w) for w in words]
        self.assertEqual(g.batch(words, s.ENGINE, len(s.COLUMNS)), expected)
        for x, row in zip(words, expected, strict=True):
            smaller = g.totals(*g.weights(g.sums(x)))
            self.assertTrue(all(u <= v for u, v in zip(smaller[:6], row)))
        for bad in ("0", "9", "10", "99x", "0909", "29"):
            with self.assertRaises(subprocess.CalledProcessError):
                subprocess.run([s.ENGINE], input=bad, text=True, check=True, capture_output=True)

    def test_reports(self):
        rows = json.loads(s.REPORT.read_text())
        s.verify_table(rows)
        self.assertEqual([r["counts"]["starts"]["digits"] for r in rows], [9609178, 19246204])
        self.assertEqual([r["certificate"]["first_impossible_flat_column"] for r in rows],
                         [33, 699])
        rows[1]["certificate"]["first_forced_nine"] += 1
        with self.assertRaises(ValueError):
            s.verify_table(rows)
        with self.assertRaises(ValueError):
            s.certificate([18]*s.DEPTH)
