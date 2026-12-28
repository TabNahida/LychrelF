"""Opt in with LYCHRELF_CUDA=1. All expected values come from integer arithmetic."""
import os
from pathlib import Path
import random
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_orbit as orbit


@unittest.skipUnless(os.environ.get("LYCHRELF_CUDA") == "1", "build cuda_pairs and set LYCHRELF_CUDA=1")
class CudaPairs(unittest.TestCase):
    def test_boundaries(self):
        rng = random.Random(250)
        seeds = []
        for n in (1, 2, 3, 15, 16, 17, 24, 25, 26, 27, 28, 29, 31, 32, 33, 51, 52, 53, 63, 64, 65, 79, 80, 104, 255, 511, 777, 1024):
            # Propagate runs in both directions across several warps,
            # with and without growth and with both center parities.
            seeds.extend(["1"*n+"8"*n, "9"+"2"*n+"7"*n+"9", "2"*n+"59"+"7"*n,
                          "5"*n+"23"+"4"*n, "6"+"".join(str(rng.randrange(10)) for _ in range(n-1))])
        seeds.extend(["196","1","8","9","11","10000","1001001","4994","197","80992"])
        for i, seed in enumerate(seeds):
            steps = (1,2,7,127,128,129,255,256,303)[i%9]
            with self.subTest(i=i, steps=steps):
                self.assertEqual(orbit.db.run("cuda_pairs",seed,steps), orbit.direct(seed,steps))
        for args in (("10",0), ("00",1), (196,100_000_001), ("1a",127)):
            with self.assertRaises(ValueError):
                orbit.db.run("cuda_pairs",*args)

    def test_early_orbit(self):
        t = 10000
        transcript = orbit.direct("196", t)
        for name in ("cuda_orbit","cuda_pairs","decimal_orbit"):
            self.assertEqual(orbit.db.run(name,196,t),transcript)

    def test_restart(self):
        with TemporaryDirectory() as d:
            path = Path(d)/"decimal.txt"
            first = orbit.direct("196", 127).splitlines()[-1].split()[1]
            path.write_text(first+"\n")
            second = orbit.direct(first, 129)
            for exe, flag in (("cuda_pairs", "--warp"), ("cuda_orbit", "--scalar")):
                for options in ([], [flag]):
                    self.assertEqual(orbit.db.run(exe, "-", 129, *options, source=path), second)
                with self.assertRaises(ValueError):
                    orbit.db.run(exe, 196, 10, "--unknown")
            control = orbit.db.run("decimal_orbit", "-", 129, "--matches", 3, source=path)
            for options in ([], ["--scalar"]):
                actual = orbit.db.run("cuda_orbit", "-", 129, "--matches", 3, *options, source=path)
                self.assertEqual(actual, control)
