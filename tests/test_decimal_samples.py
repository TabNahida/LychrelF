"""Independent controls for protected intervals and the finite price certificate."""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
import lzma
from random import Random
import re
import subprocess
import unittest

from scripts import decimal_samples as m


def actual(n):
    return tuple(int(x)+int(y) for x, y in zip(n, n[::-1]))


def brute_gap(table, h, origin, prices, digit, target):
    """Forward search, tracking length and sum separately, with no quotient."""
    todo = [(origin, 0, 0)]
    seen = set(todo)
    best = Counter()
    for i, parity, rem in todo:
        j, a = divmod(i, h)
        if a == target and table[j][digit] >= 0:
            u = table[j][digit]
            value = prices[h*u+(digit+1-a) % h]
            best[parity, rem] = max(best[parity, rem], value)
        for q, t in enumerate(table[j]):
            if t >= 0:
                x = t*h+(q+1-a) % h, 1-parity, (rem+q) % 9
                if x not in seen:
                    seen.add(x)
                    todo.append(x)
    return sum(best.values())


class Samples(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = lzma.decompress(m.TABLE.read_bytes())
        cls.table = {b.split()[0].decode(): b for b in cls.raw.strip().split(b"\n\n")}
        cls.report = json.loads(m.REPORT.read_text())

    def test_actual_columns(self):
        rng = Random(1901)
        for _ in range(250):
            n = str(rng.randrange(10**51, 10**52))
            for _ in range(10):
                y = str(int(n)+int(n[::-1]))
                pairs = actual(n)
                up = len(y)-len(n)
                self.assertEqual((str(up), actual(y)[0]), m.leading(pairs[0], int(
                    (int(n[1:])+int(n[-2::-1])) >= 10**(len(n)-1))))
                s = rng.randrange(1, 8)
                w = pairs[s:s+12]
                z = m.trim(w, up)
                stops = [j for j, q in enumerate(w) if q != 9]
                if z:
                    self.assertEqual(z, actual(y)[s+stops[0]+1:s+stops[-1]+up])
                self.assertEqual(tuple(18-q for q in z), m.trim(tuple(18-q for q in w), up))
                n = y

    def test_automata(self):
        rng = Random(4701)
        for bits, row in self.report["blocks"].items():
            table = m.language(bits)
            self.assertEqual(len(table), row["states"])
            for i in range(350):
                w = tuple(rng.randrange(19) for _ in range(i % 16))
                if i % 5 == 0:
                    w = w[:3]+(9,)*40+w[3:]
                self.assertEqual(m.accepts(w, bits), m.scan(table, w) < 0, (bits, w))
                if m.accepts(w, bits):
                    self.assertLess(m.scan(table, w+(9, 1, 7)), 0)
        with self.assertRaises(ValueError):
            m.constant_tail(((1,)*19, (0,)*19))

    def test_residue_at_a_moving_cut(self):
        # Choose two disjoint blocks that retain a stop at the final
        # level. Vary a single unequal pair between them, with both
        # padding lengths. All 18 labels must occur equally often.
        rng = Random(6700)
        for bits in m.PRICES:
            def sample():
                while True:
                    w = tuple(rng.randrange(19) for _ in range(20))
                    left = 0
                    z = w
                    for up in map(int, bits):
                        if not z or all(x == 9 for x in z):
                            break
                        left += 1+next(j for j, q in enumerate(z) if q != 9)
                        z = m.trim(z, up)
                    else:
                        for j, q in enumerate(z):
                            if q != 9:
                                return w, left+j, q

            a, i, x = sample()
            b, r, y = sample()
            counts = Counter()
            for d, e, length in product(range(10), range(10), range(2)):
                if d == e:
                    continue
                w = a+(d+e,)+(3,)*length+b
                j = len(w)-len(b)+r
                for up in map(int, bits):
                    lo, hi = m.columns(w)
                    w = (0,)*up+tuple(lo[k]+hi[k-up] for k in range(up, len(w)))
                self.assertEqual((w[i], w[j]), (x, y))
                counts[(j-i-1) % 2, sum(w[i+1:j]) % 9] += 1
            self.assertEqual(counts, Counter({k: 10 for k in product(range(2), range(9))}))

    def test_gap_graph(self):
        for bits, h in [("0", 1), ("1", 1), ("00", 11)]:
            table = m.language(bits)
            game = m.Gap(table, h)
            prices = [((i+1)*37) % 101 for i in range(len(game.comp))]
            for d, tag in [(8, 3 % h), (14, 7 % h)]:
                total = game.charges(prices, d, tag)
                for i in range(0, len(prices), max(1, len(prices)//9)):
                    self.assertEqual(total[game.comp[i]], brute_gap(table, h, i, prices, d, tag))

    def test_saved(self):
        self.assertEqual(sha256(self.raw).hexdigest(), self.report["uncompressed_sha256"])
        self.assertEqual(list(self.table), list(m.PRICES))
        self.assertEqual(m.initial(), self.report["bootstrap_pairs_rounded_up_units"])
        self.assertEqual(m.cover(), self.report["cover"])
        self.assertEqual(self.report["inequalities"], 1_684_134)
        # Full replay of the larger rows is available in decimal_samples.py.
        for b in ["0", "1", "10", "11", "00", "100"]:
            self.assertEqual(m.read_prices(self.table[b], b), self.report["blocks"][b])
        raw = self.table["1"].split()
        raw[4:] = [str(m.UNIT).encode()]*14
        with self.assertRaisesRegex(ValueError, "continuation"):
            m.read_prices(b" ".join(raw), "1")
        with self.assertRaises(ValueError):
            m.read_prices(self.table["0"]+b" 1", "0")
        with self.assertRaises(ValueError):
            m.bootstrap("000", 2)

    def test_tail(self):
        for n in self.report["tail_examples"]:
            self.assertEqual(m.failures(n["digits"], n["steps"]), n["negative_exponent"])
        for t in range(28):
            x = 32**4*m.NUM**t
            lo, hi = 0, x
            while hi > lo+1:
                mid = (lo+hi)//2
                if mid**4*m.DEN**t < x:
                    lo = mid
                else:
                    hi = mid
            self.assertEqual(m.failures(2*hi+1, t), 0)
            self.assertEqual(m.failures(2*hi+2, t), 1)
        self.assertEqual(m.failures(1, 0), 0)
        self.assertEqual(m.failures(3, 10**9), 0)
        with self.assertRaises(ValueError):
            m.failures(10, -1)

    def test_price_interface(self):
        # The analytic proof also needs the independently proved integer
        # schedule to be using the very same rounded prices.
        tree = (m.ROOT/"formal/SampleTree.lean").read_text()
        fees = tree.split("def price :")[1].split("def pick :")[0]
        self.assertEqual({b.replace(",", ""): int(v) for b, v in
                          re.findall(r"\[([01,]+)\] => (\d+)", fees)}, m.PRICES)
        credits = tree.split("def credit :")[1].split("def price :")[0]
        self.assertEqual(dict((int(a), int(b)) for a, b in re.findall(
            r"\| (\d+) => (\d+)", credits)), dict(enumerate(m.CREDIT[1:], 1)))
        scale = int(re.search(r"def scale : Nat := (\d+)", tree)[1])
        self.assertEqual(scale*m.DEN, m.NUM*1000**4)
        init = (m.ROOT/"formal/SampleInit.lean").read_text().split("def initialTree")[0]
        self.assertEqual({b.replace(",", ""): int(v) for b, v in
                          re.findall(r"\[([01,]+)\] => (\d+) \* 1000(?:\^\d)?$", init, re.M)},
                         m.INITIAL)
        for bits, row in self.report["blocks"].items():
            self.assertEqual(row["cost_thousandths"], m.PRICES[bits])
            self.assertEqual(row["iid_triples"], bits in m.TRIPLES)

    def test_proof(self):
        z = json.loads(m.LEAN.read_text())
        self.assertEqual(z["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(z["wrong_proof_rejected_by_both"], m.KEYS[0])
        self.assertEqual(z["inputs"], {"formal/"+name+".lean":
                         sha256((m.ROOT/"formal"/(name+".lean")).read_bytes()).hexdigest()
                         for name in m.MODULES})
        self.assertEqual(re.findall(r"^theorem ([\w.]+)", "\n".join(z["statements"]), re.M),
                         m.KEYS)

    @unittest.skipUnless(m.ENGINE.is_file(), "build decimal_samples to compare prices")
    def test_native(self):
        for b in ("0", "1", "11", "00", "100"):
            self.assertEqual(subprocess.check_output([m.ENGINE, b]).strip(), self.table[b])
        bad = subprocess.run([m.ENGINE, "102"], capture_output=True)
        self.assertNotEqual(bad.returncode, 0)


if __name__ == "__main__":
    unittest.main()
