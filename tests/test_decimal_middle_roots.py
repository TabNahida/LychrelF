from copy import deepcopy
from hashlib import sha256
from itertools import product
import json
import unittest

from scripts import decimal_middle_roots as s


class DecimalMiddleRootsTest(unittest.TestCase):
    @unittest.skipUnless(s.ENGINE.exists(), "build decimal_middle_roots")
    def test_native(self):
        self.assertEqual(s.controls(), 381)
        for q in (bytes((18,)), bytes((18, 17, 2)), bytes((18, 9, 0, 18, 17))*20):
            self.assertEqual(s.compare(q, s.native(q)), s.literal(q))

    def test_literal(self):
        # All positive inputs through six digits, including the extra-leading-1 case.
        reached = {}
        for x in range(1, 10**6):
            y = x+int(str(x)[::-1])
            w = str(y)
            if w[0] == w[-1] == "9" and 2 <= len(w) <= 6:
                reached[y] = reached.get(y, 0)+1
        for n in range(2, 7):
            all_y = [y for y in range(9*10**(n-1)+9, 10**n, 10)]
            for d in range(1, n//2+1):
                matches = {}
                for y in all_y:
                    w = str(y)
                    q = bytes(int(w[k])+int(w[-1-k]) for k in range(d))
                    matches.setdefault(q, []).append(y)
                for q, ys in matches.items():
                    a = sum(y in reached for y in ys)
                    b = sum(reached.get(y, 0) for y in ys)
                    self.assertEqual(s.counts(s.literal(q), n-2*d), (len(ys), a, len(ys)-a, b))

    def test_single_rim(self):
        z = s.literal(bytes([18]))
        for k in range(36):
            self.assertEqual(s.counts(z, 2*k)[1], (19**k+1)//2)
            self.assertEqual(s.counts(z, 2*k+1)[1], 5*19**k)
            self.assertEqual(s.counts(z, 2*k)[3], 9*(100**k+10**k)//2)
            self.assertEqual(s.counts(z, 2*k+1)[3], 45*100**k)
        for r in range(5):
            n = sum(s.by_word(z, "".join(v))[1] for v in product("0123456789", repeat=r))
            self.assertEqual(n, s.counts(z, r)[1])

    def test_reject(self):
        for q in (b"", bytes((17, 18)), bytes((18, 19))):
            with self.assertRaises(ValueError):
                s.literal(q)
        q = bytes([18])
        z = s.literal(q)
        with self.assertRaises(ValueError):
            s.counts(z, -1)
        with self.assertRaises(ValueError):
            s.by_word(z, "2x")
        row = "1 1 0 0 0 1 0 0 0 1 9 0 0".split()
        self.assertEqual(s.compare(q, row), z)
        for i, value in [(0, "01"), (3, "1"), (7, "B"), (10, "0"), (11, "-0")]:
            wrong = row.copy()
            wrong[i] = value
            with self.assertRaises(ValueError):
                s.compare(q, wrong)

    def test_report(self):
        data = json.loads(s.REPORT.read_text())
        self.assertEqual(s.pack(data["examples"]), data)
        self.assertEqual([e["saving"] for e in data["examples"]], [5877682, 11756459, 13150487])
        self.assertEqual(data["examples"][2]["reduced"][0], [1, 4, 2, 4])
        self.assertEqual(data["examples"][0]["sums_sha256"],
                         sha256(s.chain.load_sum_word(wide=True)).hexdigest())
        for k, v in (("saving", 0), ("reduced", [[2, 4, 6, 8], [1, 0, 0, 0]]), ("depth", 123)):
            wrong = deepcopy(data["examples"])
            wrong[0][k] = v
            with self.assertRaises(ValueError):
                s.pack(wrong)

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
