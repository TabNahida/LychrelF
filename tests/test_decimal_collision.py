from fractions import Fraction
from hashlib import sha256
import json
import unittest

from scripts import decimal_collision as code


class DecimalCollision(unittest.TestCase):
    def test_local_relation(self):
        for d in (1, 10):
            for label in range(1+(d == 1)):
                endpoints = set()
                for q in set(range(19))-{9}:
                    y = (2*q+1+label) % 21 if d == 1 else (q+10) % 20
                    self.assertNotIn(y, endpoints)
                    endpoints.add(y)
                    options = code.heads(q, d)
                    if y == 9:
                        self.assertNotIn(label, options)
                        continue
                    r, gate = options[label]
                    self.assertEqual(y, r)
                    self.assertEqual(code.signed(gate), (d, -label if d == 1 else q % 10, q//10))
        self.assertEqual([code.constant(a) for a in (0, 1)], [76, 76])

    def test_bits_and_costs(self):
        rows, points = code.examples()
        for row in rows:
            delta = code.letters(row["word"])
            q, charge = row["start"][0], 0
            for d, bit, value in zip(code.signal.D, delta, row["tape"], strict=True):
                c = int(value)
                self.assertEqual(c, int(q < 9))
                k, cost = (2, 20-21*c) if d == 1 else (1, 10-20*c)
                charge = k*charge+cost
                q = k*q-cost+bit
            self.assertEqual(q, row["end"][0])
            self.assertEqual(charge-row["word"], code.D*row["start"][0]-q)
        x, u, y, v = map(Fraction, points)
        self.assertEqual(x+u, 1)
        self.assertEqual(y+v, 1)
        self.assertEqual((code.D*y) % 1, x)
        self.assertEqual((code.D*x) % 1, x)
        self.assertEqual(x.denominator, code.D-1)
        with self.assertRaises(ValueError):
            code.run((9,)*6, 0)

    def test_two_word_exclusions(self):
        data = json.loads(code.REPORT.read_text())
        self.assertEqual(data["exclusions"], [code.ceiling(code.HEAD, 100),
                                             code.ceiling(code.REPEAT, 52)])
        self.assertEqual(data["cyclic_sizes"],
                         [code.periodic_limit(7), code.periodic_limit(8)])
        self.assertEqual([len(g) for g in data["cyclic_sizes"]], [12, 6])
        wide = data["twelve"]
        self.assertEqual(code.run(tuple(wide["start"]), wide["inputs"]), wide)
        self.assertEqual(wide["start"], wide["end"])
        self.assertEqual(wide["word"], code.REPEAT)
        self.assertEqual(data["counts"][-1], [54, 108])
        rows, points = code.examples()
        self.assertEqual((rows, points), (data["samples"], data["points"]))

    def test_tiles(self):
        for i in range(26):
            self.assertEqual(code.encode(code.signed(i)), i)
            for u in range(19**2):
                x, y = divmod(u, 19)
                got = set()
                for z, a in code.laps.choices(code.signed(i))[x]:
                    for w, _ in code.laps.choices(a)[y]:
                        got.add(19*z+w)
                self.assertEqual(code.tiles(i)[u//8][1 << (u % 8)], sum(1 << v for v in got))

    def test_lean(self):
        data = json.loads(code.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(data["wrong_proof_rejected_by_both"], code.KEYS[0])
        for key in code.KEYS:
            self.assertTrue(any(line.startswith("theorem "+key+" ") for line in data["statements"]))
        self.assertEqual(set(data["inputs"]), {"formal/"+m+".lean" for m in code.MODULES})
        for path, digest in data["inputs"].items():
            self.assertEqual(sha256((code.ROOT/path).read_bytes()).hexdigest(), digest)


if __name__ == "__main__":
    unittest.main()
