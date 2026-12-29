from hashlib import sha256
import json
import unittest

from scripts import decimal_seventeen as read


class DecimalSeventeen(unittest.TestCase):
    def test_witness(self):
        row = read.example(read.WITNESS, 44, 88)
        self.assertEqual(row["rows"][0], [0, 1, 5, 6])
        self.assertEqual(row["rows"][-1], [0, 0, 11, 18])
        self.assertEqual(row["final"], [2, 17])
        self.assertEqual(len(read.WITNESS), 214)
        self.assertEqual("".join(str(x[0]) for x in row["rows"]), "0000101110001010")
        with self.assertRaises(ValueError):
            read.example(read.WITNESS, 44, 44)

    def test_two_pairs(self):
        for word in ("1010111", "110001011"):
            self.assertFalse(read.lead_two(word))
            self.assertTrue(read.lead_two(word[1:]))
            self.assertTrue(read.lead_two(word[:-1]))
        # The first two digits may overlap with the last two.
        for x in range(10, 1000):
            w = str(x)
            growth = ""
            for _ in range(3):
                y = str(int(w)+int(w[::-1]))
                growth += str(len(y)-len(w))
                w = y
            self.assertIn(tuple(read.laps.sums(w.encode(), 2)), self.endings(growth))

    @staticmethod
    @read.cache
    def endings(word):
        return read.lead_two(word)

    def test_all_histories(self):
        data = read.evaluate()
        self.assertEqual(data, json.loads(read.REPORT.read_text()))
        self.assertEqual(len(data["before_two_outer_columns"]), 13)
        self.assertEqual(data["counts"][-2:], [50, 26])
        self.assertEqual(data["remaining"], 0)

    def test_width_boundary(self):
        neutral_at_end = 0
        for n in range(1, 10000):
            s = str(n)
            w = len(s)
            y = str(n+int(s[::-1]))
            d = 10**(len(y)-w)
            a, c = read.signal.gate(s, y, d, w)
            self.assertEqual((a, c), ((int(y[-1]), 1) if d == 10 else (0, 0)))
            gates = [read.signal.gate(s, y, d, j) for j in range(1, w+1)]
            gates.extend([(0, 0)]*3)
            for j in range(w, w+3):
                h = int(y[j]) if j < len(y) else 0
                low = int(y[-1-j]) if j < len(y) else 0
                self.assertIn((h+low, (d, *gates[j])), read.laps.choices((d, *gates[j-1]))[0])
            if a == d*c-1:
                neutral_at_end += 1
                self.assertEqual((d, a, c), (10, 9, 1))
                self.assertNotEqual(y, y[::-1])
        self.assertGreater(neutral_at_end, 0)

    def test_lean(self):
        data = json.loads(read.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertIn(data["wrong_proof_rejected_by_both"], read.KEYS)
        for key in read.KEYS:
            self.assertTrue(any(line.startswith("theorem "+key+" ") for line in data["statements"]))
        self.assertEqual(set(data["inputs"]), {"formal/"+m+".lean" for m in read.MODULES})
        for path, digest in data["inputs"].items():
            self.assertEqual(sha256((read.ROOT/path).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
