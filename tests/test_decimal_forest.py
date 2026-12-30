from hashlib import sha256
from itertools import product
import json
from math import prod
import unittest

from scripts import decimal_fibre, decimal_forest as f


def allowed(k, shorter):
    """Normalize one symmetric strip as an integer with both free boundary carries."""
    ok = set()
    width = 2*k-int(shorter)
    for outer in product(range(19), repeat=k-int(shorter)):
        for digit in range(10 if shorter else 1):
            sums = outer+((2*digit,) if shorter else ())+outer[::-1]
            value = sum(q*10**i for i, q in enumerate(sums))
            for low in (0, 1):
                if shorter:  # The halves share an actual central digit.
                    word = str((value+low) % 10**width).zfill(width)
                    for first in range(10):
                        ok.add(tuple(f.sums(str(first)+word)))
                else:  # The band has a gap. Its two inner carries are independent.
                    a = sum(q*10**i for i, q in enumerate(outer))
                    b = sum(q*10**i for i, q in enumerate(outer[::-1]))
                    right = str((a+low) % 10**k).zfill(k)
                    for high in (0, 1):
                        left = str((b+high) % 10**k).zfill(k)
                        ok.add(tuple(f.sums(left+right)))
    return ok


class DecimalForest(unittest.TestCase):
    def test_local_cuts(self):
        for shorter in (False, True):
            for k in (1, 2, 3):
                possible = allowed(k, shorter)
                for qs in product(range(19), repeat=k):
                    self.assertEqual(not f.blocked(qs, shorter), qs in possible, (qs, shorter))
        for qs in ((), (1, 19), (-1,)):
            with self.assertRaises(ValueError):
                f.blocked(qs, True)

    def test_counts_and_obstructions(self):
        data = json.loads(f.TABLE.read_text())
        self.assertEqual(data["fibre"], data["roots"]+len(data["targets"]))
        self.assertEqual(sum(data["other_sums"]), f.W-1)
        scale = 4*prod((10-abs(i-9))**n for i, n in enumerate(data["other_sums"]))
        count = 0
        for row in data["targets"]:
            qs = row["profile"]
            self.assertEqual(decimal_fibre.image(row["representative"], 8), row["middle"]+f.OFFSET)
            self.assertEqual(prod(10-abs(i-9) for i in qs), row["splits"])
            self.assertTrue(f.blocked(data["shorter_prefix"]+qs, True))
            count += row["splits"]
        self.assertEqual(count, 3487)
        self.assertTrue(f.blocked(data["equal_width"]["pairs"], False))
        digits = f.d.render(count*scale, 33764, 10)
        self.assertEqual(digits[:30], data["leading"])
        self.assertEqual(sha256(digits.encode()).hexdigest(), data["sha256"])

    def test_report(self):
        report = json.loads(f.REPORT.read_text())
        self.assertEqual(report["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(report["theorems"], f.NAMES)
        for name, digest in report["inputs"].items():
            self.assertEqual(sha256((f.ROOT/name).read_bytes()).hexdigest(), digest)

    @unittest.skipUnless(all((f.replay.orbit.db.ENGINE/name).is_file() for name in
                            ("decimal_orbit", "decimal_parents", "decimal_ancestry")),
                         "build with xmake")
    def test_census(self):
        head, tail = f.exterior()
        frames = f.targets()
        table, scale = f.census(frames, head, tail)
        self.assertEqual(table, json.loads(f.TABLE.read_text()))
        self.assertEqual(f.source(frames, head, tail, table, scale), f.OUTPUT.read_text())


if __name__ == "__main__":
    unittest.main()
