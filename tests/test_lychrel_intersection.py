from itertools import product
import json
import unittest

from scripts import intersection as it


def rank(matrix, p):
    """Small finite-field control independent of the tensor identities."""
    basis = {}
    for row in matrix:
        v = row[:]
        for j, n in enumerate(v):
            if not n:
                continue
            if j not in basis:
                basis[j] = [x*pow(n, -1, p) % p for x in v]
                break
            for i, x in enumerate(basis[j]):
                v[i] = (v[i]-n*x) % p
    return len(basis)


def view(m, mask):
    def halves(bit):
        indices = [j for j in range(2*m) if (mask >> j) & 1 == bit]
        return [sum(a << j for a, j in zip(bits, indices))
                for bits in product(range(2), repeat=len(indices))]
    left, right = halves(0), halves(1)

    def entry(z):
        return int(bool(z & (z >> m)))

    return [[entry(i+j) for j in right] for i in left]


class IntersectionTests(unittest.TestCase):
    def test_all_variable_cuts(self):
        for m in range(4):
            for mask in range(1 << (2*m)):
                sides = [((mask >> i) & 1)+((mask >> (m+i)) & 1) for i in range(m)]
                q = 2**sides.count(1)
                M = view(m, mask)
                D = [[1-x for x in row] for row in M]
                for p in (2, 3, 5):
                    self.assertEqual(rank(D, p), q)
                    self.assertEqual(rank(M, p), q-1+(0 in sides)+(2 in sides))

    def test_all_widths(self):
        for b, threshold, stride in [
            (2, 36, 32), (3, 114, 14), (4, 30, 16), (6, 153, 20),
            (8, 60, 16), (9, 150, 20), (11, 76, 12), (13, 141, 12),
            (16, 73, 28), (32, 73, 28), (64, 73, 28), (2**13, 73, 28),
        ]:
            for width in range(threshold, threshold+stride*3):
                plan = it.exact_width(b, width)
                m, rem = divmod(width-plan.width, 2*plan.size)
                self.assertEqual(rem, 0)
                self.assertGreaterEqual(m, (width-threshold)//stride)
                for bit in ("0", "1"):
                    row = it.inspect(b, "1"*m, bit*m, plan)
                    self.assertEqual(len(row["input"]), width)
                    self.assertEqual(row["lychrel"], bool(m and bit == "1"))

    def test_width_residues(self):
        import math
        stride = math.lcm(*(t.stride for t in it.powers.TABLES))
        for d in range(73, 73+stride):
            models = [it.exact_width(b, d) for b in (16, 32, 256)]
            self.assertEqual(len({z.width for z in models}), 1)
            self.assertEqual([z.steps-models[0].steps for z in models], [0, 1, 4])
            self.assertEqual(models[0].steps, 10 if d % 2 else 8 if d % 4 else 12)
            self.assertEqual((d-models[0].width) % (2*models[0].size), 0)
        with self.assertRaises(ValueError):
            it.exact_width(48, 100)

    def test_truth_matrix_and_diagonal(self):
        choices = ["".join(x) for x in product("01", repeat=3)]
        for b in (*it.SPECS, 16, 32, 128, 2**20):
            outputs = set()
            halves = {}
            for x, y in product(choices, repeat=2):
                row = it.inspect(b, x, y)
                outputs.add(tuple(row["target"]))
                self.assertEqual(row["visits"], [] if int(x, 2) & int(y, 2) else [1])
                if y == "000":
                    pal = it.step(b, it.encode(b, x, y))
                    self.assertEqual(pal, pal[::-1])
                    halves[x] = pal[:len(pal)//2], pal[len(pal)//2:]
            self.assertEqual(len(outputs), 1)
            for x, y in product(choices, repeat=2):
                mixed = halves[x][0]+halves[y][1]
                self.assertEqual(mixed == mixed[::-1], x == y)

    def test_lean_inputs(self):
        from hashlib import sha256
        report = json.loads((it.ROOT/"results/intersection_lean.json").read_text())
        for name, digest in report["sources"].items():
            self.assertEqual(sha256((it.ROOT/"formal"/f"{name}.lean").read_bytes()).hexdigest(), digest)
