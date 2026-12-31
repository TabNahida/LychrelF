import json
from itertools import product
import unittest
from unittest.mock import patch

from scripts import decimal_guard as guard, decimal_wave as w


class TestWave(unittest.TestCase):
    def test_stream_and_change(self):
        w.streams()
        for t in range(8):
            self.assertEqual(w.row(t+4, 320)[85:], w.row(t, 288)[53:])
        with patch.object(w, "ROWS", ["9"+w.ROWS[0][1:], *w.ROWS[1:]]):
            with self.assertRaises(ValueError):
                w.streams()

    def test_block_arithmetic(self):
        for length in (1, 2, 3):
            for z in product((0, 2, 8, 9, 10, 16, 18), repeat=length):
                if z[0] == 9:
                    continue
                for side, u in ((1, 0), (11, 1)):
                    expected = [guard.image((side, *z), bit)[1][1+u:] for bit in range(2)]
                    self.assertEqual(tuple(bytes(a) for a in expected), w.alternatives(bytes(z), u, u))

    def test_costs_and_distinct_phases(self):
        with self.assertRaises(ValueError):
            w.entry(72)
        for d in range(73, 456):
            a, r = w.entry(d)
            s, k = w.entry(d+32)
            self.assertEqual((k, s.steps, s.phase), (r+1, a.steps, (a.phase+4) % 8))
            self.assertEqual((a.phase+a.steps) % 8, (6+4*r) % 8)
            self.assertGreaterEqual(a.steps+228*r+381, 57*d//8-48)
            if d >= 384:
                self.assertGreaterEqual(a.steps+228*r+381, 7*d)
        examples = json.loads(w.REPORT.read_text())["all_phases_at_200"]
        self.assertEqual(len({s["sums"] for s in examples["examples"]}), 8)
        self.assertGreater(int(examples["combined"]), 384*10**154)
        for i, s in enumerate(examples["examples"]):
            self.assertEqual(s, w.example(i, 200, 1378-(i-1) % 8))

    @unittest.skipUnless(w.ENGINE.is_file(), "build decimal_wave first")
    def test_short_checks(self):
        for s in (w.Segment(2, 89, 7, w.INTERFACE), w.Segment(6, 57, 4, w.INTERFACE),
                  w.Segment(1, 200, 24), w.Segment(0, 73, 13)):
            self.assertEqual(w.replay(s), w.native(s))
        a = w.inspect(w.Segment(2, 89, 228, w.INTERFACE), literal=False)
        self.assertEqual((a["kept"], a["alternatives"], tuple(a["interface"])),
                         (57, 900, w.INTERFACE))

    def test_invalid_joins(self):
        for p, m, tail in [(2, 57, "77"), (6, 56, "777"), (6, 57, "7"), (6, 57, "75")]:
            with self.assertRaises(ValueError):
                w.join(p, m, {w.decode(tail)})
        self.assertEqual(w.join(6, 59, {b""}), ["77"])

    def test_nonempty_middle_with_leading_and_trailing_zeros(self):
        for d, center in [(73, ""), (90, "00490"), (104, "9"*12), (200, "00")]:
            a, r = w.entry(d)
            q = w.row(a.phase, d)
            # Swap the split when the first digit stays positive.
            left = [max(z-9, int(i == 0)) for i, z in enumerate(q)]
            right = [z-x for x, z in zip(left, q)]
            x = "".join(map(str, left))+center+"".join(map(str, reversed(right)))
            self.assertNotEqual(x, x[::-1])
            n = a.steps+228*r+381
            for t in range(n):
                y = str(int(x)+int(x[::-1]))
                self.assertNotEqual(y, y[::-1])
                if t < n-33:
                    self.assertEqual(len(y)-len(x), (a.phase+t) % 2)
                x = y
