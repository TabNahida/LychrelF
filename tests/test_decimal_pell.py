"""Independent arithmetic, recurrence and proof-report checks for the 7436 families."""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
import subprocess
import unittest

from scripts import decimal_pell as p


def images(x, steps):
    out = [x]
    for _ in range(steps):
        x = x+int(str(x)[::-1])
        out.append(x)
    return out


class Pell(unittest.TestCase):
    def test_counts(self):
        data = json.loads(p.REPORT.read_text())
        self.assertEqual(data["outer_splits"], dict(A=294, B=84, C=21, D=56, E=144))
        self.assertEqual(data["families"], p.families())
        self.assertEqual(data["edges"], [list(e)+[c] for e, c in sorted(p.transitions().items())])
        self.assertEqual([sum(p.counts(i).values()) for i in range(6)],
                         [77, 3416, 776, 35056, 7256, 360556])
        self.assertEqual(sum(data["native_profiles"].values()), 104166360)
        for row in data["rows"]:
            n = row["gap"]
            self.assertEqual(row["classes"], p.counts(n))
            self.assertEqual(row["short"]+row["long"], row["total"])
            self.assertEqual(row["total"], sum(row["classes"].values()))
            for key, x in row["examples"].items():
                self.assertEqual(p.example(key, n), x)
                self.assertEqual(len(x), n+(8 if key == "E" else 7))
                h = images(int(x), 3)
                self.assertEqual(h[-1], int("7436"+"0"*n+"7436"))
                self.assertTrue(all(str(z) != str(z)[::-1] for z in h))

    def test_all_middles(self):
        for key in p.PATTERNS:
            for width in range(int(key != "E"), 5):
                n = width-int(key != "E")
                target = int("7436"+"0"*n+"7436")
                accepted = 0
                for digits in product("0123456789", repeat=width):
                    w = "".join(digits)
                    y = images(int(p.wrap(key, w)), 3)[-1]
                    self.assertEqual(p.accept(key, w), y == target)
                    accepted += y == target
                self.assertEqual(accepted*p.WEIGHT[key], p.counts(n)[key])

    def test_pell(self):
        a, b = 0, 1
        for k in range(101):
            self.assertEqual(p.pell(k), (a, b))
            self.assertEqual(p.transfer(k), p.counts(k))
            if k:
                self.assertGreaterEqual((3*5**k*a)**49, 10**(53*k))
            a, b = 2*a+b, a
        self.assertEqual(p.pell(1_000)[0], 2*p.pell(999)[0]+p.pell(998)[0])

    def test_middle_carries(self):
        # Enumerate the paths with their explicit digit choices for a four-pair gap.
        terms = Counter()
        for a, b, q, l, h in p.EDGES:
            terms[a, b, q, l, h] = sum(i+j == q for i in range(10) for j in range(10))
        self.assertEqual(terms, p.EDGES)
        self.assertEqual([p.closed_paths(k) for k in range(7)], [1, 0, 0, 0, 625, 12500, 187500])
        original = images(int("196"+"0"*4+"196"+"0"*4+"196"), 3)[-1]
        seen = set()
        for digits in product(*[[(i, q-i) for i in range(10) if 0 <= q-i < 10]
                                for q in (4, 14, 14, 4)]):
            left = "".join(str(i) for i, _ in digits)
            right = "".join(str(j) for _, j in digits[::-1])
            x = int("196"+left+"196"+right+"196")
            self.assertEqual(images(x, 3)[-1], original)
            seen.add(x)
        self.assertEqual(len(seen), 625)

    def test_padding(self):
        for g in (4, 5, 7, 20, 32):
            for r in range(24):
                self.assertGreaterEqual(p.packed_count(g, r), 3*10**p.packed_exponent(g, r))
        for v in ["", "3", "4", "08", "5999990", "6111112", "0605", "196"]:
            for g in range(4, 9):
                z = p.pack(g, v)
                a = images(int(z["zero_padded"]), 24)
                b = images(int(z["new_start"]), 24)
                self.assertEqual(a[3:], b[3:])
                self.assertNotEqual(a[0], b[0])
        self.assertEqual(p.packed_exponent(16_666_667, 0), 18027210)

    def test_odd_widths(self):
        for g in range(4, 25):
            n = int(p.pack(g, "196")["new_start"])
            d = 10**(g+3)
            a, b = images(196, 60), images(n, 60)
            for i, u in enumerate(a):
                if u >= d:
                    break
                if i >= 3:
                    self.assertEqual(b[i], (d*d+d+1)*u)
                self.assertEqual(str(b[i]) == str(b[i])[::-1], str(u) == str(u)[::-1])
            self.assertGreaterEqual(448*p.closed_paths(g), 10**(53*(2*g+9)//98-4))

    def test_reject(self):
        for fn, args in [(p.accept, ("D", "")), (p.accept, ("Q", "54")),
                         (p.accept, ("B", "３")), (p.counts, (-1,)),
                         (p.pack, (3, "196")), (p.pack, (4, "9")), (p.pack, (4, "00")),
                         (p.packed_exponent, (10, -1)), (p.closed_paths, (-1,))]:
            with self.assertRaises(ValueError):
                fn(*args)

    @unittest.skipUnless(p.ENGINE.is_file(), "build decimal_pell for the native audit")
    def test_native(self):
        data = json.loads(p.REPORT.read_text())["native_profiles"]
        for n in range(3):
            raw = subprocess.check_output([p.ENGINE, str(n)], text=True)
            self.assertEqual(p.check_native(n, raw), data[str(n)])
            for s in (raw+raw, raw.split("\n", 1)[1], raw.replace("row", "bad", 1),
                      raw.replace("row ", "row 100 ", 1)):
                with self.assertRaises(ValueError):
                    p.check_native(n, s)
        for arg in ["-1", "x", "7", "00"]:
            self.assertEqual(subprocess.run([p.ENGINE, arg], capture_output=True).returncode, 2)

    def test_kernel(self):
        z = json.loads(p.PROOF.read_text())
        self.assertEqual(z["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(z["wrong_proof_rejected_by_both"], p.KEYS[0])
        self.assertEqual(z["inputs"], {"formal/"+k+".lean":
                         sha256((p.ROOT/"formal"/(k+".lean")).read_bytes()).hexdigest()
                         for k in p.MODULES})
        self.assertEqual([s.split()[1] for s in z["statements"] if s.startswith("theorem ")],
                         p.KEYS)


if __name__ == "__main__":
    unittest.main()
