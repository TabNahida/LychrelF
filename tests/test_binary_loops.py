from itertools import product
import json
import subprocess
import unittest

from scripts import binary_loops as loops, binary_patterns as finite, strip_periods as strips


NATIVE = loops.ROOT/"build/native/binary_loops"


class BinaryRepeats(unittest.TestCase):
    def test_report(self):
        data = json.loads(loops.REPORT.read_text())
        self.assertEqual(loops.report(data["rows"]), data)
        self.assertEqual((loops.count(9), loops.count(15), loops.count(21)), (108, 900, 6804))
        self.assertEqual(loops.count(100), 1584141676379297774400)

    def test_primitive(self):
        # All admissible words, including those with shorter periods, partition by
        # their least divisor. On the odd side the only nonempty lengths are 3 mod 6.
        raw, least = loops.counts(120)
        for v in range(1, 121):
            self.assertEqual(raw[v], sum(least[d] for d in range(1, v+1) if v % d == 0))
            self.assertEqual(least[v] > 0, v % 2 == 0 or v % 3 == 0)

    def test_lexicographic(self):
        for v in range(2, 11):
            ix = loops.Index(v)
            actual = [(x, y) for x in ((0, 1), (1, 0))
                      for y in product(range(2), repeat=v)
                      if strips.primitive(y) and any(
                          strips.trace(2, x, y, divmod(p, 2), 8*v) for p in range(4))]
            self.assertEqual(len(actual), 2*ix.half)
            for i, pair in enumerate(actual):
                x, y, p = ix.select(i)
                self.assertEqual((x, y), pair)
                self.assertEqual(ix.rank(x, y), i)
                word, _ = finite.integer(x, y, p, 13*v+1)
                self.assertEqual(len(word), 26*v+10)

    def test_no_multiplicity(self):
        ix = loops.Index(2)
        self.assertEqual(loops.count(2), 4)
        for i in range(4):
            x, y, _ = ix.select(i)
            self.assertEqual(sum(bool(strips.trace(2, x, y, divmod(p, 2), 25))
                                 for p in range(4)), 3)

    def test_rejections(self):
        for v, i in ((0, 0), (2, -1), (2, 4), (5, 0), (9, 108)):
            with self.assertRaises(ValueError):
                loops.select(v, i)
        for y in ((0, 1)*3, (0, 1, 1)*2, (0,)*5+(2,), (1, 0)):
            with self.assertRaises(ValueError):
                loops.Index(6).rank((0, 1), y)
        with self.assertRaises(ValueError):
            loops.Index(5).rank(*finite.select(5, 0)[:2])

    @unittest.skipUnless(NATIVE.is_file(), "build binary_loops with xmake")
    def test_native(self):
        rows = json.loads(loops.REPORT.read_text())["rows"]
        text = subprocess.check_output([NATIVE, "12"], text=True)
        self.assertEqual([list(map(int, s.split())) for s in text.splitlines()], rows[:12])
        for arg in ("0", "27", "8x", ""):
            self.assertNotEqual(subprocess.run([NATIVE, arg], capture_output=True).returncode, 0)


if __name__ == "__main__":
    unittest.main()
