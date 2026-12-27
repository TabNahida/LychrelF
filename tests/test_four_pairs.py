"""The four-pair obstruction and the five tight gaps meeting it."""
import json
from random import Random
import unittest

from scripts import four_pairs as four


class FourPairTests(unittest.TestCase):
    def test_actual_digits(self):
        rng = Random(4402)
        for b in (61, 125, 253, 509, 1021):
            for width in (8, 9, 11, 38):
                for _ in range(60):
                    x = [rng.randrange(1, b)] + [rng.randrange(b) for _ in range(width-1)]
                    sums = [a+c for a, c in zip(x, reversed(x))]
                    h = 0
                    for s in reversed(sums[4:]):
                        h = (s+h)//b
                    n = rev = 0
                    for a, c in zip(x, reversed(x)):
                        n, rev = b*n+a, b*rev+c
                    y = []
                    n += rev
                    while n:
                        n, digit = divmod(n, b)
                        y.append(digit)
                    expect = tuple(y[i]+y[-1-i] for i in range(4))
                    self.assertEqual(four.step(b, sums[:4], h), (expect, len(y)-width))

    def test_three_and_four(self):
        for width in (6, 7, 9, 22, 70, 129, 1024):
            case = four.five(width)
            b = case["base"]
            start = tuple(case["start"])
            end, growth = four.follow(b, start[:3], case["three"]*3)
            self.assertEqual(end, start[:3])
            self.assertEqual(sum(growth), 3)
            state = start
            for row in case["four"]:
                target, growth = four.follow(b, state, row["incoming"])
                self.assertEqual(list(target), row["end"])
                self.assertEqual(len(growth)+(state[0] >= 2), width+(target[0] >= 2))
                self.assertEqual(growth, [0]*(len(growth)-1)+[1])
                state = target

    def test_limits(self):
        with self.assertRaises(ValueError):
            four.five(5)
        for s in ((0, 1), (1, 121), (1, -1)):
            with self.assertRaises(ValueError):
                four.step(61, s, 1)
        with self.assertRaises(ValueError):
            four.step(61, (1, 0), 2)

    def test_evidence(self):
        data = json.loads(four.REPORT.read_text())
        self.assertEqual(len(data), 2)
        for width, row in enumerate(data, 6):
            self.assertEqual(row["witness"], four.five(width))
            self.assertEqual(row["graph"]["lower"]["mean"], f"1/{width}")
            self.assertEqual(row["graph"]["depth"], 3)
        proof = json.loads(four.LEAN.read_text())
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(proof["wrong_proof_rejected_by_both"], four.KEYS[0])
        for name in four.KEYS:
            self.assertTrue(any(line.startswith("theorem "+name+" ") for line in proof["statements"]))


if __name__ == "__main__":
    unittest.main()
