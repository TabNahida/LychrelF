"""Independent checks on the six- and eight-step supplement."""
import json
from pathlib import Path
import unittest

from scripts import short_cycles as cycles
from scripts.return_seeds import fingerprint

ROOT = Path(__file__).resolve().parents[1]


def integer(base, digits):
    n = 0
    for d in digits:
        n = n*base+d
    return n


def advance(base, digits):
    a = integer(base, digits)
    c = integer(base, reversed(digits))
    if a == c:
        raise ValueError("palindrome")
    x = a+c
    back = []
    while x:
        x, d = divmod(x, base)
        back.append(d)
    return tuple(reversed(back))


class ShortCycleTests(unittest.TestCase):
    def test_artifacts_and_lean_inputs(self):
        seeds = cycles.read()
        report = cycles.verify(seeds)
        self.assertEqual((report["bases"], report["odd_bases"], report["digits"]), (8, 2, 3988))
        self.assertEqual(len(report["disjoint_orbits"]), 4)
        self.assertEqual(sorted(set(r["base"] for r in report["entries"])),
                         [114, 126, 242, 668, 834, 1172, 10113, 33473])
        for row, seed in zip(report["entries"], seeds, strict=True):
            self.assertEqual(fingerprint(seed), row["seed_sha256"])
            self.assertLess(max(row["mismatch"]), row["width"])
        proof = json.loads(cycles.LEAN.read_text())
        for path, digest in proof["inputs"].items():
            self.assertEqual(cycles.replay.digest(ROOT / path), digest)
        self.assertEqual(proof["digit_index_sha256"], cycles.replay.digest(cycles.REPORT))
        module = proof["modules"][cycles.NAME]
        self.assertEqual(module["source_sha256"], cycles.replay.digest(cycles.SOURCE))
        self.assertEqual(module["bases"], [row["base"] for row in report["entries"]])
        self.assertEqual(module["kernel_replay"], ["leanchecker", "nanoda_bin"])
        self.assertEqual(module["wrong_proof_rejected_by_both"], "Catalogue.base126")

    def test_direct_addition_and_padding(self):
        for job, u in zip(cycles.JOBS, cycles.read(), strict=True):
            b, bits, c, _, w, _ = job
            a = (b-1)*int(c[-1])

            def start(k):
                return u[:w]+(a,)*k+u[w:-w]+(b-1-a,)*k+u[-w:]

            for k in (0, 1, 2, 19, 137):
                x = start(k)
                for i, bit in enumerate(bits, 1):
                    y = advance(b, x)
                    self.assertEqual(len(y), len(x)+int(bit))
                    if len(bits) == 8 and i == 4:
                        self.assertNotEqual(y, start(k+1))
                    x = y
                self.assertEqual(x, start(k+bits.count("1")//2))

    def test_bad_middle_and_orientation(self):
        job = cycles.JOBS[0]
        u = cycles.read()[0]
        v = list(u)
        i = len(v)//2
        v[i] = (v[i]+1) % job[0]
        with self.assertRaises(ValueError):
            cycles.pairs.certify(job, tuple(v))
        with self.assertRaises(ValueError):
            cycles.pairs.certify((*job[:2], "01"*4, *job[3:]), u)
