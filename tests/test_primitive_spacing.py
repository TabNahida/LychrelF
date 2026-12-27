import json
import unittest

from scripts import primitive_spacing as p, verify_catalogue_export as replay


def integer(b, word):
    return sum(v*b**j for j, v in enumerate(reversed(word)))


def digits(b, n):
    result = []
    while n:
        n, r = divmod(n, b)
        result.insert(0, r)
    return result


def order(p, v):
    e = 0
    while v % p == 0:
        e += 1
        v //= p
    return e


class PrimitiveSpacing(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(p.REPORT.read_text())

    def test_named_inputs(self):
        for example in self.data["examples"]:
            s, d = example["gaps"], example["depth"]
            b, words = p.samples(s, d, 1)
            self.assertEqual(example["bases"], b)
            self.assertEqual(b[1]-b[0], ((1 << sum(s))-1)**d)
            self.assertEqual(example["words"], list(map(list, words)))
            for base, w, x in zip(b, example["words"], example["inputs"], strict=True):
                self.assertEqual(integer(base, w), x)
                width = len(w)
                for gap in s:
                    for i in range(gap+1):
                        x += integer(base, digits(base, x)[::-1])
                        width += int(i == gap)
                        self.assertEqual(len(digits(base, x)), width)
                y = digits(base, x)
                self.assertEqual((w[:d], w[-d:]), (y[:d], y[-d:]))
        self.assertEqual(self.data["examples"][0]["bases"], [101, 182])

    def test_larger_residues(self):
        for gaps in [(2,), (3,), (1, 2), (1, 3, 1), (4, 1, 2)]:
            for d in [1, 4, 11]:
                info = p.construct(gaps, d)
                bases, words = p.samples(gaps, d)
                old = p.check_word(bases[0], words[0], gaps)
                for scale in (2, 7, 1500):
                    b = bases[0] + scale*info[-1]
                    self.assertEqual(old, p.check_word(b, p.instantiate(info, b), gaps))
                with self.assertRaises(ValueError):
                    p.instantiate(info, bases[0]+1)

    def test_missing_unit(self):
        # No divisor of 63 greater than one is coprime to g*A_0=21.
        # The stronger bound forces a factor 3^(d+1).
        a = (16, 2, 2)
        self.assertEqual(p.cadence.parameters(a), (63, 9, 1))
        for k in range(6):
            values = [0, 0, 0]
            rows = []
            for j in range(12):
                current = [(i*i+3*j*k-j) % 19 for i in range(3)]
                l = [1]*3 if not j else [(2*i+j+k) % 8 for i in range(3)]
                c = [current[(i+1) % 3]-a[i]*(values[i]+current[i])+19*l[i] for i in range(3)]
                rows.append((c, l))
                values = current
            for d, (res, modulus) in enumerate(p.cadence.prefixes(a, rows), 1):
                self.assertEqual(order(3, modulus), d+1)
                self.assertEqual((19-res) % modulus, 0)
        with self.assertRaises(ValueError):
            p.construct((4, 1, 1), 6)

    def test_bounds(self):
        for bad in [(), (1,), (1, 1, 1), (0, 2)]:
            with self.assertRaises(ValueError):
                p.construct(bad, 3)
        with self.assertRaises(ValueError):
            p.construct((2,), 0)
        with self.assertRaises(ValueError):
            p.check_word(101, (1, 32, 23, 36, 6, 19, 36, 24, 31), (2,))
        self.assertEqual(self.data["pairs"], 4735)
        self.assertEqual(sum(self.data["by_period"].values()), 947)
        self.assertEqual(self.data["primitive_without_coprime_part"], 3)

    def test_proof(self):
        proof = json.loads(p.LEAN.read_text())
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(proof["wrong_proof_rejected_by_both"], p.KEYS[0])
        self.assertEqual(len(proof["inputs"]), len(p.MODULES))
        for path, digest in proof["inputs"].items():
            self.assertEqual(replay.digest(p.ROOT/path), digest)


if __name__ == "__main__":
    unittest.main()
