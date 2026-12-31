"""The nested periodic census and a complete two-engine period-32 exclusion."""
import json
import unittest

from scripts import decimal_horizon as h


class HorizonTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(h.REPORT.read_text())
        cls.first, cls.initial = h.original()
        cls.last = h.parse(h.WORDS.read_text())

    def test_census(self):
        info = h.profile(self.last, self.first, self.initial, self.data["stages"])
        self.assertEqual(info, self.data)
        self.assertEqual((info["bound"], info["census"]["words"]), (36825, 651))
        self.assertEqual(info["absent_periods"], [1, 3, 5, 6, 8, 10, 13, 15, 32])
        self.assertEqual(info["all_unmarked_periods"], [2, 7, 12, 19, 21, 22, 23, 25])
        self.assertEqual(info["census"]["by_period"][-1][2:], [90, 38])
        self.assertEqual(sum(1 for w in self.last if not self.first[w][1]), 259)
        self.assertEqual(info["with_separate_window"]["possible_blocks"], 338)
        self.assertEqual(info["with_separate_window"]["possible_phases"], 1016)

    def test_bad_projection(self):
        w = next(s for s in self.last if not self.first[s][1])
        with self.assertRaisesRegex(ValueError, "reintroduced phase"):
            h.nested({w: (64, 1, 1, 1)}, self.first)
        with self.assertRaisesRegex(ValueError, "lost depth"):
            h.nested({w: (1, 0, 1, 1)}, self.first)
        with self.assertRaises(ValueError):
            h.parse("01 4 0 0 0\n01 4 0 0 0\n")

    @unittest.skipUnless(all((h.p.BIN/name).exists() for name in h.p.ENGINES),
                         "build both decimal_periods engines first")
    def test_period_32(self):
        w, = [x for x in self.first if len(x) == 32]
        self.assertEqual(w, "00001011100010100010101001010001")
        self.assertNotIn(w, self.last)
        cap = h.CAPS[0]
        scans = [h.p.native(tool, "check", cap, 1, stdin=w+"\n") for tool in h.p.ENGINES]
        self.assertEqual([h.p.rows(txt, [w], cap)[w] for txt in scans],
                         [(34, 0, 0, 8639, 7909), (34, 0, 0, 7924, 8758)])
        kept, report = h.p.stage([w], scans, cap)
        self.assertFalse(kept)
        self.assertLess(report["rejection_bound"], self.initial)


if __name__ == "__main__":
    unittest.main()
