"""Parallel native scan and malformed-output controls."""
from dataclasses import replace
from pathlib import Path
import unittest

from scripts import native_scan as scan
from scripts.native import executable

BASE = scan.Job(10, 196, 197, 200, 200)


class NativeInputTests(unittest.TestCase):
    def test_invalid_jobs(self):
        for kwargs in ({"base": 1}, {"start": True}, {"start": -1}, {"stop": 196},
                       {"periods": 0}, {"cycles": 3}, {"inspect": 201}, {"width": 2}):
            with self.assertRaises(ValueError):
                replace(BASE, **kwargs).line()
        with self.assertRaises(ValueError):
            scan.schedule([], workers=0)

    def test_invalid_output(self):
        head = "J 10 196 197"
        for lines in ([head], [head, "E"], [head, "P 201 45", "E"],
                      [head, "U 197 55 null", "E"], [head, "P 0 3", "P 0 3", "E"],
                      [head, "H 1 1", "E"], ["J 10 196 198", "P 0 1", "E"]):
            with self.assertRaises(ValueError):
                scan.decode(BASE, iter(lines), 1)

    def test_invalid_proposals(self):
        for run in (([10], 1, 1), ([4], 0, 1), ([4], 1, -1), ([4], 1, 0)):
            with self.assertRaises(ValueError):
                scan.proposal(BASE, [0, [[1, 0, [run]]]])
        self.assertIsNone(scan.proposal(BASE, None))


class NativeRuntimeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        built = Path(__file__).resolve().parents[1]/"build/native"
        context = executable("native_scan", gmp=True, openmp=True,
                             bin_dir=built if (built/"native_scan").is_file() else None)
        cls.folder = context.__enter__().parent
        cls.addClassCleanup(context.__exit__, None, None, None)

    def test_zero_and_late_palindromes(self):
        jobs = [scan.Job(10, n, n+1, limit, 0) for n, limit in ((0, 0), (89, 23), (89, 24))]
        rows = [r for _, r in scan.schedule(jobs, bin_dir=self.folder)]
        self.assertEqual([(r["status"], r["steps_completed"]) for r in rows],
                         [(scan.PAL, 0), (scan.OPEN, 23), (scan.PAL, 24)])

    def test_batch_boundary_and_thread_order(self):
        a, b = [scan.run_scan(0, 4160, 10, 32, k, bin_dir=self.folder) for k in (1, 3)]
        self.assertEqual(a.pop("workers"), 1)
        self.assertEqual(b.pop("workers"), 3)
        self.assertEqual(a, b)
        self.assertEqual(sum(a["counts"].values()), 4160)

    def test_bounded_search_not_infinite_claim(self):
        candidate = scan.discovery(BASE, self.folder)
        self.assertEqual(candidate["status"], scan.OPEN)
        self.assertNotIn("certificate", candidate)
        job = scan.Job(2, 22, 23, 120, 120)
        for blocks in (False, True):
            data = scan.discovery(replace(job, width=3 if blocks else 1, blocks=blocks), self.folder)
            self.assertEqual(data["status"], scan.BLOCK if blocks else scan.AFFINE)

    def test_large_seed_and_digit_boundary(self):
        b = (1 << 64)-1
        seed = b**15+b-1
        got = scan.discovery(scan.Job(b, seed, seed+1, 1, 0), self.folder)
        self.assertEqual(got["steps_completed"], 1)
        self.assertEqual(got["seed_decimal"], seed)
        with self.assertRaises(ValueError):
            scan.discovery(scan.Job(1 << 64, 1, 2, 1, 0), self.folder)
