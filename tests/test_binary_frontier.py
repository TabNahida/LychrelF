"""All binary inputs through sixteen bits, conditional on four explicit seeds."""
from collections import Counter
import json
import subprocess
import unittest

from scripts import binary_frontier as f, binary_stretches as finite

NATIVE = f.ROOT/"build/native/binary_frontier"


class BinaryFrontierTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.words = f.decode(f.CODES.read_text())

    def lookup(self, n):
        q = int.from_bytes(self.words[2*n-2:2*n], "little")
        return q % 8, q//16+1, q % 16 >= 8

    def test_classification(self):
        self.assertEqual(self.words, f.build())
        data = f.report(self.words)
        self.assertEqual(data, json.loads(f.REPORT.read_text()))
        self.assertEqual(data["counts"][-1]["positive"], [26042, 86, 46, 49, 56])
        self.assertEqual(data["counts"][-1]["strict"], [25885, 85, 46, 48, 56])
        self.assertEqual(data["palindromic_referrals"], [7511, 52659])
        self.assertEqual(self.lookup(1), (0, 2, False))
        self.assertEqual(self.lookup(22), (1, 2, True))
        self.assertEqual(self.lookup(19962), (0, 89, True))
        self.assertEqual(self.lookup(33896), (1, 566, True))

    def test_referrals(self):
        groups = Counter()
        for n in range(1, 65536):
            code, t, flag = self.lookup(n)
            if code < 2:
                continue
            self.assertEqual(flag, f.add(n) != 2*n)
            self.assertLessEqual(t, 9)
            x = n
            for _ in range(t):
                x = f.add(x)
                self.assertNotEqual(2*x, f.add(x))
            self.assertEqual(x, f.shift(f.PIVOTS[code-2], 9))
            groups[code] += 1
        self.assertEqual(groups, {2: 86, 3: 46, 4: 49, 5: 56})

    def test_inputs_and_export(self):
        with self.assertRaises(ValueError):
            f.decode(f.CODES.read_text().strip())
        sources = dict(f.sources(self.words))
        self.assertIn("n≤65535", sources["FrontierAll"])
        self.assertIn("census4261", sources["FrontierAll"])
        self.assertEqual(len(sources), 21)
        proof = json.loads(f.LEAN.read_text())
        self.assertEqual(proof["wrong_proof_rejected_by_both"], f.KEYS[0])
        self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
        for name in f.KEYS:
            self.assertIn("theorem "+name+" ", "\n".join(proof["statements"]))

    @unittest.skipUnless(NATIVE.is_file(), "xmake -b binary_frontier")
    def test_direct_sweep(self):
        src = subprocess.check_output([NATIVE], text=True)
        self.assertEqual(src, f.CODES.read_text())


    @unittest.skipUnless(NATIVE.is_file(), "xmake -b binary_frontier")
    def test_checkpoints(self):
        data = json.loads(finite.REPORT.read_text())
        self.assertEqual(data["steps"], 4194304)
        self.assertEqual(data["common_bits"], 2387000)
        for n, item in zip(f.PIVOTS, data["rows"], strict=True):
            text = subprocess.check_output([NATIVE, str(n), "8192"], text=True)
            rows = list(finite.read(text))
            self.assertEqual(rows, list(finite.independent(n, 8192)))
            key = item["checkpoints"][len(rows)-1]
            self.assertEqual(key["hex_sha256"], finite.digest(rows[-1][-1]))
            self.assertEqual(key["longest_completed_wait"], rows[-1][6])
            self.assertGreaterEqual(item["next_optional"], data["steps"])
        self.assertEqual(len({v["last_32_bits"] for v in data["rows"]}), 4)
