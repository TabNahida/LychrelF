from decimal import Decimal, localcontext
from fractions import Fraction
import json
import unittest

from scripts import decimal_entropy as E, decimal_reset as reset


class DecimalEntropy(unittest.TestCase):
    def test_small_graphs(self):
        data = json.loads(E.REPORT.read_text())
        for k in range(1, 4):
            self.assertEqual(E.case(k), data["columns"][str(k)])
        self.assertEqual(data["examples"], E.inputs())
        self.assertEqual(data["changes"], E.single_changes())

    def test_unoriented_words(self):
        # Do not identify a pair with its complement in the reference.
        labels = {(q, r, "") for q in range(19) if q != 9 for r in range(19)}
        layers, _, _ = E.build(2)
        for i, d in enumerate(E.signal.D[:15]):
            reached = set()
            for q, r, tape in labels:
                c = int(q < 9)
                for b in (0, 1):
                    a = (r+b)//10
                    x = (q+c) % 10 + (9*c if d == 10 else (q+a) % 10)
                    y = (r+(q+c)//10) % 10 + ((q+a) % 10 if d == 10 else (r+b) % 10)
                    if x != 9:
                        reached.add((x, y, tape+str(c)))
            labels = reached
            v = [int(max(pair) >= 0) for pair in layers[i]]
            self.assertEqual(2*E.back(layers[:i], v)[0], len({t for _, _, t in labels}))

    def test_changed_readings(self):
        for trial in E.single_changes():
            self.assertEqual(sum(a != b for a, b in zip(trial["original"], trial["modified"])), 1)
            proof = reset.obstruction(E.W, trial["modified"], [(0, 53)]*3)
            self.assertEqual(proof["columns"], 4)
        layers, _, _ = E.build(2)
        self.assertFalse(E.accepts(layers, E.signal.observed()[1]["history"]))
        for tape in ("", "0", "X"*53):
            with self.assertRaises(ValueError):
                E.accepts(layers, tape)

    def test_spectral_bounds(self):
        for r in (Fraction(1), Fraction(6, 5), Fraction(3, 2), Fraction(2)):
            l, h = E.ln_bounds(r)
            with localcontext() as ctx:
                ctx.prec = 80
                value = (Decimal(r.numerator)/Decimal(r.denominator)).ln()
                self.assertLessEqual(l, value)
                self.assertLessEqual(value, h)
        for entry in json.loads(E.REPORT.read_text())["columns"].values():
            sep = entry["separation"]
            self.assertLess(Fraction(sep["bound"]), E.H)
            self.assertGreater(3*Fraction(sep["pivot_sum"]), 4*E.H)
            self.assertEqual(entry["bits"]["upper"]-entry["bits"]["lower"], 1)
        g = E.build(1)[0][-53:]
        for h in (1, 2**31):
            with self.assertRaises(ValueError):
                E.isolate(g, h)

    def test_output_row(self):
        layers, _, _ = E.build(1)
        for n in range(1, 8):
            full = 2*E.back(layers[:53]+layers[53:]*(n-1), [1]*len(layers[-53]))[0]
            count = E.count(layers, n)
            self.assertLessEqual(count, full)
            self.assertLessEqual(full, 2*count)
        with self.assertRaises(ValueError):
            E.count(layers, 0)
        with self.assertRaises(ValueError):
            E.build(0)


if __name__ == "__main__":
    unittest.main()
