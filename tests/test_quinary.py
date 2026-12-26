"""Regression tests for the three different base-five counting problems."""
from collections import defaultdict
from itertools import product
from math import prod
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from scripts import quinary as q, quinary_codes as codes, quinary_entrance as lead
from scripts import quinary_palindromes as pal, quinary_search as paths, quinary_sets as sets
from scripts import quinary_fibers as fibers, quinary_short as short
from scripts.return_seeds import step


def total(digits):
    return int("".join(map(str, digits)), 5)


class QuinaryTests(unittest.TestCase):
    def test_all_small_one_step_fibers(self):
        # Try every possible width including both parities and inputs ending in zero.
        for d in range(1, 7):
            groups = defaultdict(list)
            for first in range(1, 5):
                for rest in product(range(5), repeat=d-1):
                    x = (first,)+rest
                    groups[step(5, x)].append(x)
            for y, preimages in groups.items():
                sums, center = fibers.inverse(y, d)
                self.assertEqual(prod(fibers.sizes(sums)), len(preimages))
                self.assertEqual([fibers.unrank(sums, center, i) for i in range(len(preimages))],
                                 preimages)
                if any(q % 2 for q in sums):
                    self.assertTrue(all(a != a[::-1] for a in preimages))
        for y, d in [((2, 0), 1), ((1, 0, 1), 1), ((1, 0, 0), 3), ((3,), 1)]:
            with self.assertRaises(ValueError):
                fibers.inverse(y, d)

    def test_one_step_count_and_timing(self):
        data, sums = fibers.record()
        self.assertEqual(data, json.loads(fibers.REPORT.read_bytes()))
        self.assertEqual(fibers.source(sums), fibers.SOURCE.read_text())
        first = data["rows"][0]
        self.assertEqual(first["splits"], [110, 133, 205, 196, 153])
        self.assertEqual(first["odd_sums"], 328)
        self.assertEqual(first["count"].bit_length(), 1206)
        self.assertEqual(first["count"], 2**525*3**205*5**153)
        self.assertGreater(first["count"], 62*10**361)
        self.assertEqual(data["total_by_width"]["1595"], first["count"]+data["rows"][1]["count"])
        for invalid in (-1, first["count"]):
            with self.assertRaises(ValueError):
                fibers.unrank(sums, (3,), invalid)

    def test_all_proper_ancestors_are_odd_and_one_step_away(self):
        first = short.DIGITS.read_text().strip()
        target = int(first, 5) + int(first[::-1], 5)
        self.assertTrue(2*5**1594 <= target < 5**1595)
        self.assertEqual(target % 4, 2)
        report, sums = fibers.record()
        ancestor = report["first_target"]
        self.assertEqual(ancestor["proper_ancestor_widths"], [1595])
        self.assertEqual(ancestor["positive_times"], [1])
        self.assertEqual(ancestor["including_target"], fibers.COUNT+1)
        for i in (0, 1, 10**125, fibers.COUNT-1):
            x = fibers.unrank(sums, (3,), i)
            self.assertEqual(total(x) % 2, 1)
            self.assertEqual(total(x)+total(x[::-1]), target)

    def test_short_start_and_first_times(self):
        seed = short.DIGITS.read_text().strip()
        report = short.verify(seed)
        self.assertEqual(report, json.loads(short.REPORT.read_bytes()))
        self.assertEqual(short.source(seed, report), short.SOURCE.read_text())
        self.assertEqual(report["onset"], [0, 2, 3, 6, 10, 12, 13, 14, 17, 20])
        self.assertEqual((len(seed), report["entrance_steps"]), (1595, 58))
        x = tuple(map(int, seed))
        seen = {}
        for t in range(221):
            seen.setdefault(len(x), t)
            x = step(5, x)
        for d, t in seen.items():
            turns, r = divmod(d-1595, 10)
            self.assertEqual(t, 22*turns+report["onset"][r])
        with self.assertRaises(ValueError):
            short.verify("0"+seed[1:])
        with self.assertRaises(ValueError):
            short.verify("1"+"0"*(len(seed)-2)+"1")

    @unittest.skipUnless((q.ROOT/"build/native/quinary_entrance").is_file(), "build with xmake")
    def test_expansion_job_boundaries(self):
        program = q.ROOT/"build/native/quinary_entrance"
        target, rows, data = short.plan()
        lines = data.splitlines()
        # A small search crosses the first release and checks every preceding layer.
        lines[0] = lines[0].replace(f" {short.STEPS} ", " 18 ")
        answer = subprocess.check_output([program, "--expand"], text=True,
                                         input="\n".join(lines[:19])+"\n")
        self.assertEqual(len(answer.splitlines()), 18)
        for t, line in enumerate(answer.splitlines(), 1):
            high, low = rows[t-1]
            x = high+tuple(map(int, line.split()[1]))+low
            for _ in range(t):
                x = step(5, x)
            self.assertEqual(x, target)
        for line in ("1 0 0 4", "0 1 0 -1", "0 0 2 -1", "0 0 0 -2", "2 0 0 -1"):
            p = subprocess.run([program, "--expand"], text=True, input="10 1 111\n"+line+"\n",
                               capture_output=True)
            self.assertNotEqual(p.returncode, 0)
            self.assertIn("invalid expansion boundary", p.stderr)

    def test_first_entrance_and_eight_returns(self):
        raw = list(q.inputs())
        self.assertEqual([len(w) for _, w in raw], [1622, 1709, 1773, 1884, 2545, 2604, 2922, 2941])
        x = lead.read()
        self.assertEqual(len(x), 1611)
        for _ in range(23):
            self.assertNotEqual(x, x[::-1])
            x = step(5, x)
        self.assertEqual(x, raw[0][1])
        for job, seed in raw:
            cut, high = job[4], 4*int(job[2][-1])
            for k in (0, 7):
                def word(t):
                    return seed[:cut]+(high,)*t+seed[cut:-cut]+(4-high,)*t+seed[-cut:]
                x = word(k)
                for bit in q.BITS:
                    self.assertNotEqual(x[:6], x[:-7:-1])
                    y = step(5, x)
                    self.assertEqual(total(y), total(x)+total(x[::-1]))
                    self.assertEqual(len(y)-len(x), int(bit))
                    x = y
                self.assertEqual(x, word(k+5))

    def test_rank_and_exact_counts(self):
        rows = codes.tables()
        self.assertEqual(codes.numbers(219), [codes.choose(i) for i in range(220)])
        for d, count in ((1772, 1), (1773, 1), (1887, 6), (2000, 286), (3000, 100017707001094)):
            self.assertEqual(codes.count(d), count)
            seeds = set()
            for i in sorted({0, count//2, count-1}):
                x, code, phase = codes.ranked(rows, d, i)
                self.assertEqual(len(x), d)
                codes.check_length(rows, x, code, phase)
                self.assertNotIn(x, seeds)
                seeds.add(x)
            for invalid in (-1, count):
                with self.assertRaises(ValueError):
                    codes.ranked(rows, d, invalid)
        with self.assertRaises(ValueError):
            codes.count(1771)

    def test_cross_family_index(self):
        data = json.loads(paths.REPORT.read_bytes())
        items = data["shells"]
        self.assertEqual(len(items), 12)
        self.assertEqual(paths.combined(items, 1621), 0)
        for d, count in ((1772, 11), (3000, 100017707237414)):
            self.assertEqual(paths.combined(items, d), count)
            indices = range(count) if d == 1772 else {0, count//2, count-1}
            seeds = {paths.select(items, d, i) for i in indices}
            self.assertEqual(len(seeds), len(indices))
            self.assertTrue(all(len(x) == d and x[0] and x != x[::-1] for x in seeds))
            with self.assertRaises(ValueError):
                paths.select(items, d, count)

    def test_palindrome_not_positive_visit(self):
        for i, length in zip((1, 2, 5), (1619, 1706, 2542)):
            w, _, _ = pal.trace(i)
            self.assertEqual(len(w[0]), length)
            self.assertEqual([t for t, x in enumerate(w) if x == x[::-1]], [0])
        a = pal.trace(1, 1)[0]
        b = pal.trace(1, 2)[0]
        self.assertNotEqual(a[0], b[0])
        self.assertEqual(a[14], b[14])
        with self.assertRaises(ValueError):
            pal.trace(2, 1)
        counts = json.loads(pal.GRAPH.read_bytes())["counts"]
        self.assertTrue(all(counts[12:]))
        self.assertEqual(counts[76], 92553411813999965249982551)
        self.assertGreaterEqual(1000*counts[77], 2543*counts[76])

    def test_bad_palindrome_graphs(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)/"invalid.txt"
            for arcs, reason in (("1 1", "repeated arc"), ("5", "edge"),
                                 ("8", "edge"), ("0", "terminal pair sum")):
                path.write_text(f"1\n0 {arcs}\n0 0\n")
                with self.assertRaisesRegex(ValueError, reason):
                    pal.verify_graph(path, 0, "0"*13)

    def test_all_width_classes_and_set_order(self):
        for d in range(1745, 1757):
            case, m = sets.at_width(d+36)
            self.assertGreaterEqual(m, 3)
            images = set()
            for a, b in product(("0", "1"), repeat=2):
                x = a+"0"*(m-1)
                y = b+"0"*(m-1)
                w = sets.sets.encode(5, x, y, case)
                self.assertEqual(len(w), d+36)
                p = step(5, w)
                self.assertEqual(p == p[::-1], a != "1" or b != "1")
                for _ in range(14):
                    p = step(5, p)
                images.add(p)
            self.assertEqual(len(images), 1)
        with self.assertRaises(ValueError):
            sets.at_width(1600)
        self.assertEqual(sets.SOURCE.read_text(), sets.source(sets.tables()))
