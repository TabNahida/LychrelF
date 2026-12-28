"""Column checks for all four origins of a decimal 62-step match."""
from hashlib import sha256
import json
import unittest

from scripts import decimal_four as f
from scripts.return_seeds import step


def columns(x, count):
    word = tuple(map(int, x))
    for _ in range(count+1):
        yield word
        word = step(10, word)


def sums(x):
    return tuple(a+b for a, b in zip(x[:37], reversed(x)))


class DecimalFour(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads(f.REPORT.read_text())

    def test_coverage(self):
        stats = f.coverage(f.DATA.read_text())
        self.assertEqual(stats, self.record["records"])
        self.assertEqual([v["paths"] for v in stats], [0, 2629, 267, 19352])
        self.assertEqual(sum(v["cycles"] for v in stats), 153536955926)
        self.assertEqual([len(v["marked"]) for v in stats], [0, 1, 2, 4])
        first, second, *other = self.record["traces"]
        self.assertEqual((first["layers"][-1], first["once"], len(first["paths"])),
                         (658154, 29474, 324))
        self.assertEqual(sum(a[-1].bit_count() for a in first["paths"]), 1346)
        self.assertEqual((second["layers"][-1], second["once"], second["paths"]),
                         (38072, 82, []))
        self.assertTrue(all(z["layers"][-1] == 0 for z in other))
        self.assertEqual(len(f.marked_cases(self.record["traces"])), 244)

    def test_prefix_and_counter_checks(self):
        r = self.record
        self.assertEqual(sum(len(v["heads"]) for v in r["shortlist"]), 54)
        self.assertEqual(sum(len(v["heads"]) for v in r["extended"]), 1264)
        self.assertEqual(sum(v["count"] for v in r["extended"]), 273842)
        self.assertEqual(sum(r["trials"]), 159588501)
        self.assertEqual(r["short"], {"overlaps": 2, "distinct": 2})
        self.assertEqual(sum(len(h) for _, _, h in r["hits"]), 866)
        self.assertEqual(len({a for a, b, j in r["cases"]}), 4)
        for i, n, words in r["hits"]:
            heads = r["extended"][i]["heads"]
            for word in words:
                index = heads.index(word[:8])
                _, partial = f.d.decode(word[8:], 1, n-16)
                u = index*f.d.trials(1, n-16)+partial
                self.assertEqual(f.decode_id(u, n, 8, heads), word)
        self.assertEqual(f.decode_id(0, 0, 0, [""]), "-")
        self.assertEqual(f.decode_id(189, 3, 0, [""]), "ss")
        with self.assertRaises(ValueError):
            f.prefixes("F a\nF a\nD 0 2 1 2\n", 1, 1)

    def test_counts(self):
        r = self.record
        self.assertEqual(r["data_sha256"], sha256(f.DATA.read_bytes()).hexdigest())
        self.assertEqual(r["widths_sha256"], sha256(f.WIDTHS.read_bytes()).hexdigest())
        cases = r["cases"]
        ends = [f.dp.outer(s, f.dp.unpack(s, w), f.HALF, j) for s, w, j in cases]
        self.assertEqual(f.counts(cases, ends, r["extended"], r["trials"], r["hits"]),
                         r["counts"])
        first, second = r["counts"]
        self.assertEqual((first["digits"], first["sums"]),
                         (136135300860, 26858412166977042969071777218560000000000))
        self.assertEqual((second["digits"], second["sums"]),
                         (1417566037936, 313932753363905238837850262352691200000000))
        for v in [first, second]:
            for row in v["by_mark"]:
                x = tuple(map(int, row["least_digits"]))
                y = tuple(map(int, row["least_sums"]))
                self.assertEqual(sums(x), sums(y))
                self.assertEqual(step(10, x), step(10, y))

    def test_end_of_chain(self):
        for n, j in [(99, 52), (100, 55), (100, 53), (100, 54), (101, 52),
                     (222, 55), (223, 55), (223, 52), (224, 52), (800, 55)]:
            seq = list(columns(f.witness(n, j), 62+j-51))
            self.assertEqual(len(seq[0]), n)
            self.assertEqual([i for i, v in enumerate(seq) if v == v[::-1]], [j])
            for i, (x, y) in enumerate(zip(seq, seq[62:])):
                self.assertEqual(len(y)-len(x), 22)
                self.assertEqual(x[:36], y[:36])
                self.assertEqual(x[-37:], y[-37:])
                self.assertEqual(x[36]-y[36], int(i == j-51))
                self.assertEqual(sums(x) == sums(y), i < j-51)
        for n, j in [(98, 52), (99, 53), (100, 52), (128, 51), (203, 56)]:
            with self.assertRaises(ValueError):
                f.witness(n, j)

    def test_widths_and_proofs(self):
        self.assertEqual(f.LEAN.read_text(), f.witness_table())
        proof = json.loads(f.PROOF.read_text())
        self.assertIn("DecimalReturn62.four_at_every_width", proof["theorems"])
        for path, digest in proof["inputs"].items():
            self.assertEqual(sha256((f.ROOT/path).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
