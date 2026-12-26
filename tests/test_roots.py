"""Full ancestor sets. A lower bound on roots does not count disjoint orbits."""
from itertools import product
import json
from math import prod
from pathlib import Path
import subprocess
import unittest

from lychrelf import neutral_tree
from lychrelf.powers import power_of_two_family
from scripts import power_roots as powers, root_blocks, root_images as roots
from scripts.return_seeds import step


class RootTests(unittest.TestCase):
    def test_column_filter_does_not_reject_real_inputs(self):
        for b in range(2, 7):
            for d in range(2, 5):
                for a in range(1, b):
                    for other in product(range(b), repeat=d-1):
                        x = (a,)+other
                        w = step(b, x)
                        q = [x[j]+x[-1-j] for j in range(d//2)]
                        center = (x[d//2],) if d%2 else ()
                        self.assertEqual(powers.recover(b, w, d), (q, center))
                        seen = [w[j]+w[-1-j] for j in range(len(w)-1)]
                        self.assertIsNone(roots.blocked(b, seen, len(w)-d))

    def test_binary_all_ancestors(self):
        row = json.loads(roots.REPORT.read_bytes())["rows"][0]
        self.assertEqual(row["base"], 2)
        for item, count in zip(row["examples"], (16, 32), strict=True):
            target = tuple(map(int, item["target"]))
            d = len(target)-1
            self.assertIsNone(powers.recover(2, target, d+1))
            pairs, center = powers.recover(2, target, d)
            choices = [[a for a in range(int(i == 0), 2) if 0 <= q-a < 2]
                       for i, q in enumerate(pairs)]
            self.assertEqual(prod(map(len, choices)), count)
            self.assertEqual(count, item["proper_ancestors"])
            for left in product(*choices):
                w = left+center+tuple(q-a for q, a in zip(pairs, left))[::-1]
                self.assertEqual(step(2, w), target)
                self.assertNotEqual(w, w[::-1])
                for width in (d-1, d):
                    self.assertIsNone(powers.recover(2, w, width))

    def test_all_nine_obstructions_and_parities(self):
        data = roots.data()
        reports = json.loads(roots.REPORT.read_bytes())
        self.assertEqual(reports["weighted_sha256"], roots.paired.digest(roots.paired.REPORT))
        self.assertEqual(reports["verifier_sha256"], roots.paired.digest(Path(roots.__file__)))
        self.assertEqual(root_blocks.source(reports["rows"])[0], root_blocks.SOURCE.read_text())
        for job, row in zip(roots.paired.JOBS, reports["rows"], strict=True):
            b = job[0]
            self.assertEqual(b, row["base"])
            line = [roots.request(job), row["vertices"], row["edges"], row["max_unweighted_row"],
                    row["iterations"], row["support"], row["root_coordinate"],
                    row["floor_minimum_thousandths"], *row["short_images"],
                    len(row["obstruction"]), *row["obstruction"]]
            self.assertEqual(roots.verify(data, job, " ".join(map(str, line)), small=True), row)
            for e in (0, 1):
                _, trace = roots.paired.frames(data["initial"], job, e)
                q = row["obstruction"]
                longer = roots.example(b, trace, q+[b-1]*3)
                self.assertEqual(longer["proper_ancestors"], row["examples"][e]["proper_ancestors"]*b**3)
                if b % 2:
                    odds = roots.FLIP[b]
                    flipped = roots.example(b, trace, q+odds)
                    same = roots.example(b, trace, q+[b-1]*len(odds))
                    self.assertEqual((int(flipped["start"], b)-int(same["start"], b)) % 2, 1)

    def test_incomplete_or_invalid_obstructions(self):
        with self.assertRaises(ValueError):
            roots.widths(5, "0", [4, 3])
        with self.assertRaises(ValueError):
            roots.widths(5, "1", [6, 0, 0])
        with self.assertRaises(ValueError):
            roots.closed(5, [7, 0], "0111001001010", "0101011001010")
        with self.assertRaises(ValueError):
            roots.closed(3, [5], "0", "1")

    def test_power_counts(self):
        self.assertEqual(powers.report(), json.loads(powers.REPORT.read_bytes()))
        for b in (4, 8, 16, 32):
            for d in range(23, 29):
                count = powers.profile(b, d)[2]
                self.assertEqual(count, (1+(d%2 == 0))*(b-1)*(b//2)**4*b**((d-23)//2))
                self.assertEqual(powers.profile(b, d+2)[2], count*b)
                first = powers.verify(b, d, 0)
                last = powers.verify(b, d, count-1)
                self.assertEqual(first["target"], last["target"])
                self.assertLess(first["start"], last["start"])
                for index in (-1, count):
                    with self.assertRaises(ValueError):
                        powers.digits_at(b, d, index)
        for b, d in ((2, 23), (3, 25), (12, 24), (8, 22)):
            with self.assertRaises(ValueError):
                powers.profile(b, d)

    def test_quaternary_complete_small_set(self):
        target = tuple(map(int, "11321111123121220023201"))
        parents = [powers.digits_at(4, 23, i) for i in range(48)]
        self.assertEqual(sorted(set(parents)), parents)
        self.assertIsNone(powers.recover(4, target, 22))
        for p in parents:
            self.assertEqual(step(4, p), target)
            self.assertIsNone(powers.recover(4, p, 22))
            self.assertIsNone(powers.recover(4, p, 23))

    def test_power_tree_returns(self):
        """Splice every short tree return after the eight fixed pairs."""
        def returns(b, k, state=(0, 0)):
            if not k:
                if state == (0, 0):
                    yield []
                return
            for dest, q, _ in neutral_tree.moves(b, b.bit_length()-1, state):
                for rest in returns(b, k-1, dest):
                    yield [q, *rest]

        for b in (4, 8, 16, 32):
            m = b.bit_length()-1
            for k, weight in enumerate(neutral_tree.counts(b, 7)):
                for even in (0, 1):
                    width = 23+even+2*k
                    base, center, count = powers.profile(b, width)
                    target = power_of_two_family(b, k+9+even)[0 if even else m+1][::-1]
                    images = set()
                    total = 0
                    for block in returns(b, k):
                        q = base[:10]+block+base[10+k:]
                        total += prod(roots.multiplicities(b, q))
                        left = tuple(min(b-1, a) for a in q)
                        right = tuple(max(0, a+1-b) for a in reversed(q))
                        w = left+center+right
                        for d in (width-1, width):
                            self.assertIsNone(powers.recover(b, w, d))
                        y = step(b, w)
                        self.assertEqual(len(y), width)
                        self.assertNotIn(y, images)
                        images.add(y)
                        self.assertEqual(powers.recover(b, y, width), (q, center))
                        self.assertIsNone(powers.recover(b, y, width-1))
                        for _ in range(m+1):
                            self.assertNotEqual(w, w[::-1])
                            w = step(b, w)
                        self.assertEqual(w, target)
                    self.assertEqual(total, weight*(count//b**k))

    def test_native_obstruction(self):
        with roots.executable("paired_preimages") as exe:
            task = "2 10101010 10101010 1820 2 2 1"
            row = subprocess.check_output([exe, "--roots"], input=task, text=True)
            self.assertEqual(list(map(int, row.split()[15:])), [8, 0, 0, 0, 2, 2, 2, 1, 1])
            for bad in (task[:-1]+"3", task[:-3], "2 1 1 1800 -1", "2 1 1 1800 0"):
                p = subprocess.run([exe, "--roots"], input=bad, text=True, capture_output=True)
                self.assertNotEqual(p.returncode, 0)
                self.assertIn("outer", p.stderr)


if __name__ == "__main__":
    unittest.main()
