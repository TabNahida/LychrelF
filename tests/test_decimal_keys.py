from hashlib import sha256
import json
import random
import unittest

from scripts import decimal_keys as s


class DecimalKeysTest(unittest.TestCase):
    def test_small(self):
        row = json.loads(s.REPORT.read_text())
        self.assertEqual(s.report(row["continuation"]), row)
        self.assertEqual([r["maximizing_targets"] for r in row["small"]], [1, 15, 9, 85])
        with self.assertRaises(ValueError):
            s.report(dict(row["continuation"], gains=0))

    def test_independent_labels(self):
        rng = random.Random(196)
        for w in range(2, 11):
            f = [1]+[rng.randint(1, 8) for i in range(w//2)]
            limit = s.threshold(w)[0]
            words = {s.seed(w, a, lambda w, i: f[i]) for a in range(limit)}
            self.assertEqual(len(words), limit)
            images = {s.strip.step(int(x)) for x in words}
            self.assertEqual(len(images), 2**(w//2-1))
            self.assertEqual(len({s.strip.step(y) for y in images}), 1)
            self.assertTrue(all(len(str(y)) == w+1 for y in images))
            with self.assertRaises(ValueError):
                s.seed(w, limit)

    def test_root_lower_bound(self):
        for w in range(2, 6):
            size, bound = s.threshold(w)
            images = {s.strip.step(p) for p in range(10**max(0, w-2), 10**w)}
            words = [s.seed(w, i) for i in range(size)]
            self.assertLessEqual(sum(x == x[::-1] or int(x) in images for x in words), bound)

    def test_guarantee(self):
        for w in range(14, 117):
            stop = s.prefix(w)["through"]
            for a in (0, 1, 4, s.threshold(w)[0]-1):
                x = int(s.seed(w, a))
                for _ in range(stop):
                    x = s.strip.step(x)
                    self.assertNotEqual(str(x), str(x)[::-1])
        self.assertEqual(s.horizon(s.WIDTH), 135540)

    def test_formal(self):
        data = json.loads(s.LEAN.read_text())
        self.assertEqual(data["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(data["wrong_proof_rejected_by_both"], s.KEYS[0])
        self.assertEqual(set(data["inputs"]), {"formal/"+m+".lean" for m in s.MODULES})
        for key in s.KEYS:
            self.assertTrue(any(line.startswith("theorem "+key+" ") for line in data["statements"]),
                            key)
        for path, digest in data["inputs"].items():
            self.assertEqual(sha256((s.ROOT/path).read_bytes()).hexdigest(), digest, path)
