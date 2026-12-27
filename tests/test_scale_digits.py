import json
import unittest

from scripts import scale_digits as sd


class ScaleTests(unittest.TestCase):
    def test_middle_choice(self):
        for L, D in ((5, 71), (5, 72), (9, 103), (10, 104), (23, 95), (24, 98)):
            with self.subTest(L=L, width=D):
                row = sd.compare(L, D)
                self.assertEqual(row["last_width"], D+8)
                self.assertEqual(row["shared"], (D-17)//2)

    def test_arbitrary_centers(self):
        for L in (5, 7, 23):
            b = 2**L-1
            ref = sd.actual(L, sd.seed(b, []), "rim", [2*L])
            for mid in ([b-1], [0, b-2, 1], [b-1, 0]*11, [1]*15):
                path = sd.actual(L, sd.seed(b, mid), "rim", None)
                for i, (x, y) in enumerate(zip(ref, path, strict=True)):
                    self.assertEqual((x[:27], x[-27:]), (y[:27], y[-27:]))
                    self.assertEqual(len(x)+len(mid), len(y))
                    if i in (2*L, 8*L+1):
                        self.assertEqual(sd.isolated(L, mid, stop=i), (None, y[27:-27]))

    def test_only_eight_is_uniform(self):
        for k in range(8):
            self.assertIsNotNone(sd.isolated(14, [16382], k)[0])
        self.assertEqual(sd.isolated(14, [16382], 7)[0], 112)
        self.assertIsNone(sd.isolated(14, [16382], 8)[0])

    def test_thresholds(self):
        for name in sd.FILES:
            self.assertEqual(sd.symbolic(name, 23), sd.proof_data(name))
        with self.assertRaises(ValueError):
            sd.proper((31, 32, 32), [(30, 32, 33)])
        with self.assertRaises(ValueError):
            sd.proper((31, 32, 32), [(31, 0, 0)])
        with self.assertRaises(ValueError):
            sd.shape("two", [(1, 0, 1), (1, 0, 1)], True)
        with self.assertRaises(ValueError):
            sd.twins(31, 70)
        with self.assertRaises(ValueError):
            sd.seed(31, [31])

    def test_short(self):
        for L in (7, 14, 18, 19, 20, 30):
            b = 2**L-1
            first = sd.actual(L, sd.block(b, "short13"), "short13", [])
            second = sd.actual(L, sd.block(b, "short15"), "short15", [2*L])
            self.assertEqual(len(first[-1]), 21)
            self.assertEqual(len(second[-1]), 23)
            half = [2**(L-1)-x for x in (0, 1, 4, 4)]+[b-1, b-1, b-1, b-6]
            self.assertEqual(second[2*L], half+half[::-1])

    def test_dual_replay(self):
        proof = json.loads(sd.LEAN.read_text())
        self.assertEqual(proof["wrong_proof_rejected_by_both"], sd.KEYS[0])
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        text = "\n".join(proof["statements"])
        for key in sd.KEYS:
            self.assertIn("theorem "+key, text)


if __name__ == "__main__":
    unittest.main()
