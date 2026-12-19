"""Check the interpretation of the two-pair and finite-graph bounds."""
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryFile
import unittest

from scripts.native import executable
from scripts import verify_growth_means as growth


def digits(b, x):
    out = []
    while x:
        x, d = divmod(x, b)
        out.append(d)
    return out


def step(b, x):
    y = 0
    for digit in digits(b, x):
        y = b*y+digit
    return x+y


class GrowthTests(unittest.TestCase):
    def test_every_four_and_five_digit_step(self):
        for b in range(2, 7):
            for x in range(b**3, b**5):
                w = digits(b, x)
                y = digits(b, step(b, x))
                s, q = w[0]+w[-1], w[1]+w[-2]
                H = ((q+s//b)//b if len(w) == 4 else (2*w[2]+(q+s//b)//b)//b)
                h = (q+H)//b
                a, v = y[0]+y[-1], y[1]+y[-2]
                self.assertEqual(len(y)-len(w), (s+h)//b)
                if s+h < b:
                    self.assertEqual((a, v), (2*s+h, q % b+q+H-b*h))
                else:
                    self.assertEqual(a, s+1-b if s >= b else b)
                    self.assertLess(v, b+a)

    def test_inequalities_with_trailing_zero_and_palindromes(self):
        for r in range(1, 6):
            N = 2**r
            lo, hi = 8*N**3-4*N**2+1, 8*N**3-3*N**2
            for b in range(lo, hi+1, 1 if r <= 2 else (hi-lo)//3):
                for start in (1, b-1, b**2, b**3, b**3+1, b**4-1, b**6+891*b):
                    n = start
                    initial = len(digits(b, n))
                    for t in range(120):
                        length = len(digits(b, n))
                        self.assertLessEqual(t, (2*r+3)*length+4*r+3+max(0, b**3-start))
                        if initial >= 4:
                            self.assertLessEqual(t, (2*r+3)*(length-initial)+4*r+3)
                        n = step(b, n)

    def test_full_local_graph_matches_block_addition(self):
        for b in (2, 3, 4):
            graph = None
            for d in (1, 2, 3):
                size = (2*b-1)*len(graph[0]) if graph else 2*b-2
                graph, _ = growth.layer(b, b**(d-1), graph, [0]*size)
                low, high, edges, delta = graph
                self.assertEqual(len(low), (2*b-2)*(2*b-1)**(d-1))
                for i, (L, H) in enumerate(zip(low, high)):
                    for carry in (0, 1):
                        j = edges[2*i+carry]
                        self.assertGreaterEqual(j, 0)
                        overflow = H+carry >= b**d
                        self.assertEqual(delta[2*i+carry], overflow)
                        right = digits(b, L % (b**d))+[0]*d
                        left = digits(b, (H+carry)//b**overflow)+[0]*d
                        self.assertEqual(low[j], sum((right[k]+left[d-1-k])*b**k for k in range(d)))

    def test_integer_certificate_mutations(self):
        folder = Path(__file__).resolve().parents[1]/"build/native"
        with executable("growth_means", bin_dir=folder if (folder/"growth_means").is_file()
                        else None) as binary:
            payload = subprocess.check_output([binary, "3", "3"])

        def check(data):
            with TemporaryFile() as f:
                f.write(data)
                f.seek(0)
                return growth.verify(f, 3, 3)

        self.assertEqual(len(check(payload)["layers"]), 3)
        for offset, expected in ((0, "header"), (12, "array length"),
                                 (16, "topological rank"), (len(payload)-4, "witness range")):
            damaged = bytearray(payload)
            struct.pack_into("=i", damaged, offset, -1)
            with self.assertRaisesRegex(ValueError, expected):
                check(damaged)
        pos = 12
        for _ in range(3):
            pos += 4*(1+struct.unpack_from("=i", payload, pos)[0])
        damaged = bytearray(payload)
        struct.pack_into("=q", damaged, pos+12, -2**60)
        with self.assertRaisesRegex(ValueError, "potential inequality"):
            check(damaged)
        with self.assertRaisesRegex(ValueError, "unexpected data"):
            check(payload+b"x")
        with self.assertRaises(EOFError):
            check(payload[:-4])
        with self.assertRaises((ValueError, EOFError)):
            check(payload[:-1])
