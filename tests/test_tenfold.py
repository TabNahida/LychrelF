"""Checks of decimal shifts, middle reconstruction and exterior windows."""
import json
import unittest

from scripts import tenfold as tf


class TenfoldTests(unittest.TestCase):
    def test_report(self):
        data = json.loads(tf.REPORT.read_text())
        rows = [[r[key] for key in tf.COLUMNS] for r in data["avoidance"]]
        self.assertEqual(data, tf.verify(rows))
        self.assertEqual([r[2] for r in rows[-3:]], [26080336, 420050, 12652])
        replay = json.loads(tf.LEAN.read_text())
        self.assertEqual(replay["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(replay["wrong_proof_rejected_by_both"], "Tenfold.exclude")
        for key in tf.KEYS:
            self.assertIn("theorem "+key, "\n".join(replay["statements"]))

    def test_direct(self):
        seen = set()
        for n in range(1, 100000):
            x = n
            for t in range(1, 5):
                x += int(str(x)[::-1])
                if x == 10*n:
                    seen.add((str(n), t))
                if x >= 10*n:
                    break
        expected = {(w, t) for d in range(1, 6) for t in (1, 2) for w in tf.seeds(d, t)}
        self.assertEqual(seen, expected)
        self.assertEqual(list(tf.seeds(14, 2)), ["11350458864954"])
        self.assertEqual(list(tf.seeds(15, 2)), ["113504598864954"])

    def test_reconstruction(self):
        for d in (23, 28, 31, 35):
            group = {j: list(tf.seeds(d, j)) for j in (1, 2)}
            words = group[1]+group[2]
            self.assertEqual(len({x[:d//2] for x in words}), len(words))
            self.assertEqual(len({x[-(d//2):] for x in words}), len(words))
            for i in (1, d//2, d-1):
                self.assertEqual(tf.support_rank(words, i), tf.natural(d, i))

    def test_boundary(self):
        self.assertEqual(tf.paired(51, 20), 16)
        self.assertEqual(tf.paired(52, 20), 18)
        self.assertEqual(tf.paired(52, 19), 17)
        self.assertEqual(tf.paired(52, 26), 1)
        self.assertEqual(tf.paired(53, 26), 2)
        self.assertEqual(tf.natural(200, 100), 218922995835248557876)
        self.assertEqual(tf.amount(400, 2), 5247838801737110643)
        self.assertEqual(tf.natural(14, 1), 1)
        self.assertEqual(tf.natural(14, 13), 2)
        with self.assertRaises(ValueError):
            tf.paired(41, 21)

    def test_windows(self):
        self.assertFalse(tf.separated("1", "1", 0))
        self.assertFalse(tf.separated("10", "98", 4))
        self.assertTrue(tf.separated("1135045"+"9"*10, "4594688"+"9"*10, 10))
        for n in range(1, 15):
            one = tf.small(1, n)
            all_words = tf.small(0, n)
            self.assertLessEqual(one[2], all_words[2])
            self.assertEqual(one[3], 1)
            self.assertEqual(all_words[2]+2, all_words[3]*2)
