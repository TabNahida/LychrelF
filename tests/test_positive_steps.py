"""Positive times, suffix certificates, and bounded controls for both conventions."""
from contextlib import redirect_stdout
from dataclasses import replace
from io import StringIO
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from scripts import native_scan as scan
from scripts import verify_positive_steps as verified
from scripts.native import executable


class PositiveInputs(unittest.TestCase):
    def test_independent_quaternary_reversal(self):
        for n in [*range(1024), 2**49, 4**91-2, 2**400+123456]:
            self.assertEqual(verified.reverse4(n), scan.successor(n, 4)-n)

    def test_reject_wrong_or_missing_convention(self):
        job = scan.Job(4, 255, 256, 80, 75, from_step=1)
        for wrong in (-1, 2, True, 0.5):
            with self.assertRaises(ValueError):
                replace(job, from_step=wrong).line()
        self.assertEqual(job.line().split()[-1], "1")
        self.assertEqual(len(replace(job, from_step=0).line().split()), 9)
        for head, row in [("J 4 255 256", "U 255 23 null"), ("J 4 255 256 1", "P 0 4")]:
            with self.assertRaises(ValueError):
                scan.decode(job, iter((head, row, "E")), 1)
        with self.assertRaises(ValueError):
            scan.decode(replace(job, stop=257), iter(("J 4 255 257 1", "H 0 2", "E")), 1)

    def test_incomplete_cycle_at_origin(self):
        job = scan.Job(4, 255, 256, 5, 5)
        fit = [0, [[1, 0, [([1], 1, 1)]]]]
        self.assertEqual(scan.proposal(job, fit)["checked_full_cycles"], 6)
        with self.assertRaises(ValueError):
            scan.proposal(replace(job, from_step=1), fit)

    def test_independent_timing(self):
        self.assertEqual(verified.inspect(10, 27972, 13, 0), (0, 5, True, 27972))
        self.assertEqual(verified.inspect(10, 27972, 13), (13, 10, True, 4964444694))
        self.assertEqual(verified.inspect(4, 255, 6)[3], verified.inspect(4, 318, 8)[3])
        self.assertFalse(verified.inspect(4, 255, 6)[2])
        self.assertEqual(verified.inspect(2, 20, 5)[:3:2], (5, True))
        self.assertEqual(verified.inspect(4, 199, 16)[:3:2], (16, True))


class PositiveNative(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        built = scan.ROOT/"build/native"
        ctx = executable("native_scan", gmp=True, openmp=True,
                         bin_dir=built if (built/"native_scan").is_file() else None)
        cls.binary = ctx.__enter__()
        cls.folder = cls.binary.parent
        cls.addClassCleanup(ctx.__exit__, None, None, None)

    def test_invalid_native_mode(self):
        for extra in ("2", "-1", "1 1"):
            command = "4 255 256 24 0 1 6 3 1 "+extra+"\n"
            r = subprocess.run([self.binary, "1"], input=command, text=True, capture_output=True)
            self.assertNotEqual(r.returncode, 0)
            self.assertFalse(r.stdout)

    def test_absolute_time_and_zero_steps(self):
        jobs = [scan.Job(10, n, n+1, limit, limit, from_step=first) for n, limit, first in
                [(0, 0, 1), (0, 1, 1), (27972, 0, 0), (27972, 12, 1), (27972, 13, 1)]]
        got = [row for _, row in scan.schedule(jobs, bin_dir=self.folder)]
        self.assertEqual([(r["status"], r["steps_completed"]) for r in got],
                         [(scan.OPEN, 0), (scan.PAL, 1), (scan.PAL, 0), (scan.OPEN, 12), (scan.PAL, 13)])
        self.assertNotIn("certificate", got[0])

    def test_positive_proof_is_strict_on_successor(self):
        for block in (False, True):
            job = scan.Job(4, 255, 256, 90, 90, width=3 if block else 1, blocks=block, from_step=1)
            pos = scan.discovery(job, self.folder)
            nxt = scan.discovery(replace(job, start=510, stop=511, steps=89, inspect=89, from_step=0),
                                 self.folder)
            self.assertEqual(pos["status"], scan.BLOCK if block else scan.AFFINE)
            self.assertEqual(pos["certificate"], nxt["certificate"])
            self.assertEqual(pos["pattern"], nxt["pattern"])
            self.assertEqual(pos["certificate"]["seed_decimal"], 510)
            self.assertEqual(pos["pattern_origin_step"]+pos["certificate"]["entry_step"], 6)
            self.assertEqual(scan.discovery(replace(job, from_step=0), self.folder)["status"], scan.PAL)

    def test_followup_retains_convention(self):
        data = scan.study([4], 255, 256, 1, 1, 0, 12, self.folder, from_step=1)
        with TemporaryDirectory() as temp:
            path = Path(temp)/"study.json"
            path.write_text(json.dumps(data))
            result = scan.followup(path, steps=95, bin_dir=self.folder)
        self.assertEqual(result["results"][0]["status"], scan.BLOCK)
        self.assertEqual(result["results"][0]["pattern_seed_decimal"], 510)

    def test_cli_output(self):
        output = StringIO()
        with redirect_stdout(output):
            scan.main(["scan", "--from-step", "1", "--base", "4", "--start", "1", "--stop",
                       "255", "--steps", "16", "--workers", "2", "--bin-dir", str(self.folder)])
        data = json.loads(output.getvalue())
        self.assertEqual(data["counts"], {scan.PAL: 254})
        self.assertEqual(data["palindrome_step_histogram"]["16"], 5)
        self.assertNotIn("0", data["palindrome_step_histogram"])
