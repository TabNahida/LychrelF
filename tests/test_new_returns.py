"""Independent small arithmetic and mutation checks for the one-run supplements."""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
import unittest

from scripts import return_codes as codes
from scripts import return_minima as search
from scripts import return_nine as nine
from scripts import return_periods as periods
from scripts import return_ranges as ranges
from scripts import return_seeds as seeds

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT/"build/native"


class ReturnTests(unittest.TestCase):
    def test_prime_powers_and_progressions(self):
        for p in range(3, 13):
            for g in (1, 2):
                w = "0"*(p-g)+"1"*g
                for stride, skip in [(1, 0), (2, 9), (7, 0), (49, 5329), (15, 5)]:
                    lo, hi = 3*stride+1, 2200
                    counts = [len(search.eligible(b, w)) for b in range(lo, hi+1, stride)
                              if not skip or (b-1) % skip]
                    self.assertEqual(search.coverage((w, lo, hi, stride, skip, 999)),
                                     (sum(x != 0 for x in counts), sum(counts)))
        self.assertEqual(tuple(map(sum, zip(*(search.coverage(s) for s in nine.plan())))),
                         (20_591_986, 137_614_050))

    def test_schedules_cover_repeated_rotations(self):
        for p in range(2, 11):
            orbits = set()
            for w in search.schedules(p):
                orbit = {w[i:]+w[:i] for i in range(p)}
                self.assertTrue(w.endswith("1"))
                self.assertEqual(w, min(orbit))
                self.assertTrue(orbits.isdisjoint(orbit))
                orbits.update(orbit)
            self.assertEqual(orbits, {"".join(w) for w in product("01", repeat=p)
                                      if 0 < 3*w.count("1") <= 2*p})

    def test_return_and_mutations(self):
        row = json.loads(seeds.REPORT.read_bytes())["entries"][1]
        b, w, d = row["base"], row["schedule"], row["inserted_digit"]
        word = seeds.read_chunks(row["digits"])
        self.assertEqual(seeds.certify(b, w, d, word)[0], row)
        for k in (0, 1, 4, 51):
            y = seeds.insert(word, len(word)//2, d, k)
            for _ in w:
                self.assertNotEqual(y, y[::-1])
                y = seeds.step(b, y)
            self.assertEqual(y, seeds.insert(word, len(word)//2, d, k+w.count("1")))
        for bad in [(b, w, d+1, word), (b+1, w, d, word), (b, w[::-1], d, word),
                    (b, w, d, word[:-1]), (b, w, d, word[:-1]+(word[-1]+1,)),
                    (b, w, d, (0,)+word[1:])]:
            with self.assertRaises(ValueError):
                seeds.certify(*bad)

    def test_code_count_including_early_phases(self):
        for a, b, g in [(2, 2, 2), (1, 4, 2), (2, 7, 4), (5, 3, 1)]:
            for width in range(3, 18):
                # Try every short message and all possible growth residues.
                extra = width-7
                expected = sum(a*w.count(0)+b*w.count(1)+r <= extra
                               for length in range(extra//min(a, b)+1)
                               for w in product(range(2), repeat=length)
                               for r in range(g))
                self.assertEqual(codes.count(width, 7, a, b, g), expected)
        self.assertEqual(codes.count(1000, 428, 16, 16, 2), 137_438_953_470)

    def test_minor_with_prefixes(self):
        for row in json.loads(codes.REPORT.read_bytes()):
            b, w, d = row["base"], row["schedule"], row["inserted_digit"]
            paths = codes.decode(row)
            words = [codes.assemble(paths, message, d) for message in ("", "0", "01", "1")]
            for n in (max(map(len, words)), max(map(len, words))+1):
                padded = [seeds.insert(x, len(x)//2, d, n-len(x)) for x in words]
                for i, x in enumerate(padded):
                    for j, y in enumerate(padded):
                        mixed = x[:n//2]+y[n//2:]
                        self.assertEqual(codes.return_test(b, len(w), w.count("1"), mixed), i == j)

    def test_proof_input_hashes_and_counts(self):
        archived = json.loads((ROOT/"results/ordinary_catalog.json").read_bytes())["entries"]
        bases = {row["base"] for row in archived}
        for prefix, name in [("return", "ReturnSeeds"), ("single", "SingleSeeds"), ("nine", "NineSeeds")]:
            report = json.loads((ROOT/"results"/(prefix+"_lean.json")).read_bytes())
            digits = json.loads((ROOT/"results"/(prefix+"_seeds.json")).read_bytes())
            selected = {}
            for row in digits["entries"]:
                selected.setdefault(row["base"], seeds.fingerprint(seeds.read_chunks(row["digits"])))
            self.assertEqual(report["seeds"], {str(b): h for b, h in selected.items()})
            self.assertEqual(list(selected), report["bases"])
            self.assertEqual(report["kernel_replay"], ["leanchecker", "nanoda_bin"])
            self.assertIn(report["wrong_proof_rejected_by_both"],
                          {f"Catalogue.base{b}" for b in selected})
            self.assertEqual(sha256((ROOT/"formal"/(name+".lean")).read_bytes()).hexdigest(),
                             report["source_sha256"])
            self.assertTrue(bases.isdisjoint(selected))
            bases.update(selected)
        self.assertEqual((len(bases), sum(b % 2 for b in bases)), (271, 105))
        for record in ("return_proofs", "return_lean", "single_lean", "nine_lean"):
            for path, h in json.loads((ROOT/"results"/(record+".json")).read_bytes())["inputs"].items():
                self.assertEqual(sha256((ROOT/path).read_bytes()).hexdigest(), h)

    def test_refuse_missing_or_unresolved_cases(self):
        data = json.loads(ranges.REPORT.read_bytes())["methods"]
        data["packed"]["quotient"].pop()
        with self.assertRaises(ValueError):
            ranges.verify(data)
        record = json.loads(nine.REPORT.read_bytes())["methods"]["packed"]
        nine.review(record)
        record["reruns"][0]["records"].pop()
        with self.assertRaises(ValueError):
            nine.review(record)

    def test_wider_periods(self):
        rows = {row["period"]: row for row in json.loads(periods.REPORT.read_bytes())}
        self.assertEqual({p: r["bases"] for p, r in rows.items()},
                         {8: [], 9: [3921, 9213], 10: [13], 11: [], 13: []})
        for p, total in [(11, 92), (13, 315)]:
            group = {spec[0] for spec in periods.plan(p)}
            self.assertEqual(len(group), total)
            for bits in product("01", repeat=p):
                if (2 if p == 11 else 1) <= bits.count("1") <= p//2:
                    w = "".join(bits)
                    self.assertIn(min(w[j:]+w[:j] for j in range(p)), group)
        methods = rows[13]["methods"]
        record = periods.review(13, methods)
        self.assertEqual(record["cases"], 14*315)
        self.assertEqual(record["targets"], 14*315*8190)
        methods["interval"].pop()
        with self.assertRaises(ValueError):
            periods.review(13, methods)

    @unittest.skipUnless((BIN/"return_orbits").exists(), "xmake return_orbits first")
    def test_lift_several_directions_and_budget(self):
        binary = BIN/"return_orbits"
        for mode, side in product(search.MODES, ("in", "out")):
            output = subprocess.check_output([binary, "4501", "00000001", "50000", side, mode],
                                             text=True).splitlines()
            b, d, width, *seed = map(int, output[0].split()[1:])
            self.assertEqual((b, d, width), (4501, 3000, 9))
            seeds.certify(b, "00000001", d, tuple(seed))
            self.assertTrue(output[-1].startswith("R "))
        for w, cap in [("00000001", "1"), ("00001001", "50000")]:
            proc = subprocess.run([binary, "4501", w, cap, "in", "packed"], capture_output=True)
            self.assertNotEqual(proc.returncode, 0)
            self.assertNotIn(b"E ", proc.stdout)


if __name__ == "__main__":
    unittest.main()
