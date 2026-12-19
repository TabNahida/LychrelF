"""Regression checks for arbitrary codes, exact entrances and release provenance."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from lychrelf import base6, ternary
from scripts import package_coded, package_local
from scripts import verify_coded_orbits as audit
from scripts.verify_ternary import SHORT

ROOT = Path(__file__).resolve().parents[1]


class CodedOrbitTests(unittest.TestCase):
    def test_entrance_from_integer_division(self):
        x = 381698223879930462812214215217
        self.assertEqual(x, int(SHORT, 3))
        for _ in range(55):
            n, y = x, 0
            while n:
                n, digit = divmod(n, 3)
                y = 3*y+digit
            self.assertNotEqual(x, y)
            x += y
        self.assertEqual(x, int(ternary.phase("", 5), 3))

    def test_literal_steps_and_padding(self):
        for base, period, gain, word in (
                (3, 20, 6, ternary.phase),
                (6, 12, 3, base6.phase),
                (6, 12, 3, lambda code, k, i: base6.phase(code, k, i, "B"))):
            for code in ("", "000", "21", "10220102"):
                for t in range(2*period):
                    v = word(code, 2, t)
                    self.assertNotEqual(v, v[::-1])
                    self.assertEqual(int(v, base)+int(v[::-1], base), int(word(code, 2, t+1), base))
                    self.assertEqual(word(code, 2, t+period), word(code, 2+gain, t))

    def test_leading_zero_reduction_and_separation(self):
        for engine, shift in ((ternary, 6), (base6, 3)):
            self.assertEqual(engine.orbit_key("0012"), engine.orbit_key("12", 2+shift))
            self.assertNotEqual(engine.orbit_key("0012"), engine.orbit_key("12", 1))
            self.assertNotEqual(engine.orbit_key("201"), engine.orbit_key("210"))
            for code, k in (("3", 1), ("", True), ("", -1)):
                with self.assertRaises(ValueError):
                    engine.phase(code, k)
        self.assertNotEqual(base6.orbit_key("1", 0, "A"), base6.orbit_key("1", 0, "B"))

    def test_all_lean_rows_and_mutation(self):
        for name in ("Ternary", "A", "B"):
            b, rows = audit.model(name)
            audit.compare_table(name, b, rows)
            audit.check_rows(b, rows)
            bad = deepcopy(rows)
            ends, mid, tiles, info = bad[0]
            bad[0] = (ends, str((int(mid[0])+1) % b)+mid[1:], tiles, info)
            with self.assertRaises(ValueError):
                audit.compare_table(name, b, bad)
            with self.assertRaises(ValueError):
                audit.check_rows(b, bad)

    def test_kernel_reports_and_sources(self):
        for stem, size in (("coded", 17), ("growth", 5)):
            doc = json.loads((ROOT/f"results/{stem}_export.json").read_text())
            self.assertEqual(doc["axioms"], ["propext", "Classical.choice", "Quot.sound"])
            self.assertEqual(len(set(doc["targets"])), size)
            self.assertEqual(set(doc["wrong_proof_rejected_by"]), {"leanchecker", "nanoda_bin"})
            bindings = doc["sources"] if stem == "growth" else {"CodedLychrel.lean": doc["lean_sha256"]}
            for key, digest in bindings.items():
                self.assertEqual(sha256((ROOT/"formal"/key).read_bytes()).hexdigest(), digest)

    def test_repeatable_proof_zip_and_bad_member(self):
        files = {"first": b"01", "second": b"20"}
        with TemporaryDirectory() as d:
            a, b = Path(d)/"a.zip", Path(d)/"b.zip"
            package_coded.write_zip(a, files)
            package_coded.write_zip(b, dict(reversed(list(files.items()))))
            self.assertEqual(a.read_bytes(), b.read_bytes())
            package_coded.verify_zip(a, files, False)
            with self.assertRaises(ValueError):
                package_coded.verify_zip(a, dict(files, first=b"02"), False)
        for path in ("../notes", "abc/../def", "/etc", "dir\nsecond", "", "a//b", "a\\b"):
            with self.assertRaises(ValueError):
                package_local.member(path)

    def test_metadata_is_separate(self):
        draft = package_coded.metadata("Example, Test")
        self.assertIn("Example, Test", json.dumps(draft))
        self.assertNotIn("Example, Test", package_coded.readme().decode())
        with self.assertRaises(ValueError):
            package_coded.metadata("not separated")
