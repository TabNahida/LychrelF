"""Return witnesses, exact end matches, counts and corrupted inputs."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from lychrelf.paired import schedules
from scripts import return_frames as frames, seven_exterior as outside, seven_gaps, seven_record
from scripts.end_witness import parse, render
from scripts.endpoint_counts import count_schedules

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT/"build/native"


def add(b, s):
    """School addition from the units up, without any big integer conversion."""
    carry = 0
    rev = []
    for x, y in zip(s, reversed(s)):
        carry, d = divmod(int(x)+int(y)+carry, b)
        rev.append(str(d))
    if carry:
        rev.append("1")
    return "".join(reversed(rev))


class TestEndMatches(unittest.TestCase):
    def test_ordinary(self):
        seed = seven_record.DIGITS.read_text().strip()
        n = seed
        for g in seven_record.BITS:
            self.assertNotEqual(n, n[::-1])
            y = add(7, n)
            self.assertEqual(len(y)-len(n), int(g))
            n = y
        self.assertEqual(n, seven_record.record(seed)[0])
        self.assertEqual(len(n), 6380)
        self.assertEqual(seed[:3160], n[:3160])
        self.assertEqual(seed[-3160:], n[-3160:])
        self.assertEqual(seed[3160]+seed[-3161]+n[3160]+n[-3161], "6240")
        for damaged in ("0"+seed[1:], seed[:-1], seed[:-1]+"7", seed[::-1]):
            with self.assertRaises(ValueError):
                seven_record.record(damaged)
        for b in (7, 10):
            s = "0"*100+"5032"*230
            self.assertEqual(render(parse(s, b), len(s), b), s)
            with self.assertRaises(ValueError):
                render(b**48, 48, b)

    def test_repeated(self):
        cases = frames.certificate()
        self.assertEqual(sorted(x["period"] for x in cases), [2, 3, 8, 11, 12])
        self.assertEqual(cases, json.loads(frames.DATA.read_text()))
        for case in cases:
            b, p, k, rounds = case["base"], case["period"], 4, 3
            reserved = rounds*p
            h, u, v, l = case["rows"][0]
            for z in ("", "0", "0005026040", str(b-1)*17):
                if case["free"]:
                    x = h+u*(k+reserved)+z+v*(k+reserved)+l
                else:
                    a = h+u*k+"".join(str(b-1-int(d)) for d in l)
                    c = "".join(str(b-1-int(d)) for d in a)
                    pad = str(b-1)*reserved
                    x = a+pad+z+pad+c
                for i in range(rounds*p+1):
                    self.assertNotEqual(x, x[::-1])
                    if i % p == 0:
                        self.assertTrue(x.startswith(h+u*k))
                        self.assertTrue(x.endswith(v*k+l))
                    x = add(b, x)
            if not case["free"]:
                g = case["growth"]
                for m in (0, 1, g-1, g, 3*g, 4*g+1):
                    x = frames.family(case, 0, k, str(b-1)*m)
                    for j in range(m//g):
                        for _ in range(p):
                            x = add(b, x)
                        self.assertEqual(x, frames.family(case, 0, k+(j+1)*g, str(b-1)*(m-(j+1)*g)))
        with self.assertRaises(ValueError):
            frames.inward(7, "1", 1)
        wrong = frames.THREE.copy()
        wrong[1] = (*wrong[1][:3], "62140103")
        with self.assertRaises(ValueError):
            frames.equations(7, wrong, "100", False)

    def test_proof_material(self):
        w = seven_record.WITNESS
        self.assertEqual(w.source(w.digits.read_text().strip()), w.lean.read_text())
        program, keys = frames.source(frames.certificate())
        self.assertEqual(program, frames.SOURCE.read_text())
        for report, names in ((w.report, w.names), (frames.PROOF, keys)):
            proof = json.loads(report.read_text())
            self.assertEqual(proof["theorems"], names)
            self.assertEqual(proof["kernel_replay"], ["leanchecker", "nanoda_bin"])
            for path, expected in proof["inputs"].items():
                self.assertEqual(sha256((ROOT/path).read_bytes()).hexdigest(), expected)


class TestSeven(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(outside.REPORT.read_text())
        cls.labels = outside.verify(cls.data)

    def test_counts(self):
        for b in (7, 10):
            counts = count_schedules(14, b, first=2)
            for (p, g), n in counts.items():
                self.assertEqual(n, len(schedules(b, p, g)), (b, p, g))
        self.assertEqual(sum(count_schedules(33, 10, first=2).values()), 285297)
        self.assertEqual(sum(count_schedules(42).values()), 8749672)
        self.assertEqual(len(self.labels), 31)

    def test_report_failures(self):
        for part, field in (("scan", "schedules"), ("scan", "heads"), ("audit", "work"),
                            ("retries", "period"), ("layers", "work")):
            damaged = deepcopy(self.data)
            damaged[part][0][field] += 1
            with self.assertRaises(ValueError, msg=field):
                outside.verify(damaged)
        for field in ("audit", "terminals", "retries"):
            damaged = deepcopy(self.data)
            damaged[field].pop()
            with self.assertRaises(ValueError):
                outside.verify(damaged)
        with self.assertRaises(ValueError):
            outside.parse_lines("F -1 9\n", "A", outside.INVERSE)
        with self.assertRaises(ValueError):
            outside.unpack("01", 1 << 6)
        with self.assertRaises(ValueError):
            outside.read_scan("? 001\n? 001\nR 3 1 1 0 0 0 0 0 2\n", (3, 1))

    def test_gaps(self):
        pairs = seven_gaps.cases(self.labels)
        self.assertEqual(len(pairs), 17)
        data = json.loads(seven_gaps.REPORT.read_text())
        seven_gaps.verify(data, pairs)
        for s, c in pairs:
            g = s.count("1")
            for j in range(1, g//2):
                pattern = seven_gaps.pattern(s, seven_gaps.low_positions(g, j))
                self.assertEqual(pattern.count("L"), j)
                self.assertEqual(pattern.count("H"), g-j)
        with self.assertRaises(ValueError):
            seven_gaps.low_positions(9, 4)
        with self.assertRaises(ValueError):
            seven_gaps.cases(self.labels[:-1])
        data["seams"][0]["mask"] = 2
        with self.assertRaises(ValueError):
            seven_gaps.verify(data, pairs)

    @unittest.skipUnless(all((BIN/f).exists() for f in ("seven_exterior", "audit_seven_ends")),
                         "build the base-seven engines to exercise the native scan")
    def test_small(self):
        with tempfile.TemporaryDirectory() as d:
            run = outside.runner(BIN, Path(d), 2)
            data = outside.search(21, run, 2)
            self.assertEqual(outside.verify(data), [x for x in self.labels if len(x[0]) <= 21])
            # A cached line with no matching checksum is never accepted.
            for path in Path(d).iterdir():
                path.write_text("fake\nno computation\n")
            self.assertEqual(outside.search(21, run, 2), data)
        for request in ("42 22 190\n", "43 15 1\n"):
            p = subprocess.run([BIN/"seven_exterior"], text=True, input=request, capture_output=True)
            self.assertNotEqual(p.returncode, 0)


if __name__ == "__main__":
    unittest.main()
