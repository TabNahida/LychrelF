"""Six alternating returns built with a complete on-stack cycle test."""
from hashlib import sha256
import json
import lzma
import subprocess
import unittest

from scripts import broad_centers as broad

SOLVER = broad.ROOT/"build/native/center_branches"


class BroadCenterTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.seeds = broad.read()
        cls.report = json.loads(broad.REPORT.read_text())

    def test_digits_and_cycles(self):
        self.assertEqual(sha256(lzma.decompress(broad.DIGITS.read_bytes())).hexdigest(),
                         self.report["digit_lines_sha256"])
        self.assertEqual(self.report["digits"], 700498)
        self.assertEqual(sum(self.report["visits"]), 28_264_447_547)
        for j, x, q in zip(broad.JOBS, self.seeds, self.report["entries"], strict=True):
            self.assertEqual((q["base"], q["length"], q["seed_sha256"]),
                             (j[0], len(x), broad.pairs.fingerprint(x)))
            rows = broad.pairs.phases(j, x)
            self.assertEqual([y[0] != y[-1] for y, _ in rows], [True]*8)

    def test_mixed_counts(self):
        self.assertEqual([r["marker"] for r in self.report["mixed"]], [36, 278, 107, 19, 173, 24])
        for job, item in zip(broad.JOBS, self.report["mixed"], strict=True):
            b, _, _, _, w, r = job
            self.assertEqual(item["base"], b)
            self.assertEqual(item["disjoint"], broad.mix.count([r, r], 500000-w))

    def test_proof_index(self):
        proof = json.loads(broad.LEAN.read_text())
        self.assertEqual(proof, broad.branches.record(proof["modules"], broad.REPORT))
        for b, *_ in broad.JOBS:
            module = proof["modules"][f"Broad{b}"]
            self.assertEqual(module["wrong_proof_rejected_by_both"], f"Catalogue.base{b}")
            self.assertEqual(module["kernel_replay"], ["leanchecker", "nanoda_bin"])

    @unittest.skipUnless(SOLVER.is_file(), "xmake -b center_branches")
    def test_reflected_path_and_limit(self):
        job = (114, "01"*4, "10"*4, 0, 73, 65)
        p = subprocess.run([SOLVER], input="B 114 10 38916\n", text=True,
                           capture_output=True, check=True)
        x = broad.pairs.decode(iter(p.stdout.splitlines()), job)
        broad.pairs.certify(job, x)
        p = subprocess.run([SOLVER], input="B 114 10 38915\n", text=True, capture_output=True)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("incomplete center", p.stderr)
        self.assertFalse(p.stdout)
