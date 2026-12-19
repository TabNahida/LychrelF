"""Check the bindings between formal statements, raw inputs and the finite index."""
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts import catalogue_digits as digits, catalogue_terms as terms
from scripts import package_local, replay_ordinary
from scripts import verify_catalogue_export as proofs, verify_formal_suite as suite


class ExportCoverage(unittest.TestCase):
    def test_joint_report(self):
        data = json.loads(suite.REPORT.read_bytes())
        self.assertEqual(set(suite.TARGETS), set(sum(data["modules"].values(), [])))
        self.assertEqual(len(set(suite.TARGETS)), data["targets"])
        self.assertEqual(len(suite.TARGETS), 179)
        self.assertEqual(len(suite.MODULES), 24)
        for key in ("VanLandingham.next_iff", "VanLandingham.quaternary_minimum",
                    "Repdigits.classification", "SixSteps.two_steps", "FiveDelay.unbounded",
                    "EntranceBound.lower_family", "SixDigits.independent", "FiveCode.law",
                    "FiveDepth.depth_iff", "FiveRoots.interval", "FiveRoots.complete"):
            self.assertIn(key, suite.TARGETS)
        self.assertEqual(set(data["damaged_proofs_rejected_by_both"]),
                         {keys[-1] for keys in suite.MODULES.values()})
        self.assertEqual(data["axioms"], proofs.AXIOMS)
        self.assertEqual(data["checker_sha256"], suite.digest(Path(suite.__file__)))
        for name, digest in data["sources"].items():
            path = suite.ROOT/"formal"/name
            self.assertEqual(suite.digest(path), digest)
            self.assertNotRegex(path.read_text(), r"\b(?:sorry|admit|axiom|native_decide)\b")

    def test_catalogue_coverage(self):
        data = json.loads(proofs.REPORT.read_bytes())
        index = proofs.cases()
        self.assertEqual(data["inputs"], proofs.inputs())
        self.assertEqual(sum(x["length"] for x in index.values()), data["seed_digits"])
        self.assertEqual(set(data["checker_targets"]), set(suite.MODULES["RunCertificate"]))
        groups = {k: row["bases"] for k, row in data["batches"].items()}
        self.assertEqual(groups, terms.batches(index.values()))
        self.assertEqual(sorted(index), sorted(sum(groups.values(), [])))
        self.assertEqual(len(groups), 12)

    def test_long_numeral_conversions(self):
        self.assertEqual(proofs.integer("1"+"0"*12000+"1"), 10**12001+1)
        for bad in ("-1", "0x1", "01", "1 ", "\u0663", ""):
            with self.assertRaises(ValueError):
                proofs.integer(bad)
        for base in (2, 3, 257, 59576, 147149696):
            ds = (1, 0, base-1, 1, 0)*103
            x = terms.number(base, ds)
            expected = sha256(",".join(map(str, ds)).encode()).hexdigest()
            self.assertEqual(proofs.fingerprint(base, x, len(ds)), expected)
            self.assertNotEqual(proofs.fingerprint(base, x+1, len(ds)), expected)
            for delta in (-1, 1):
                with self.assertRaises(ValueError):
                    proofs.fingerprint(base, x, len(ds)+delta)
            self.assertIn(format(x, "x"), terms.literal(x))

    def test_digit_reader_rejects_corruption(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"index.json"
            row = dict(base=2, length=5, seed_sha256=sha256(b"1,0,1,1,0").hexdigest())
            path.write_text(json.dumps(dict(entries=[row])))
            good = b"2\t1,0,1,1,0\n"
            with patch.object(digits, "INDEX", path):
                self.assertEqual(digits.verify(good), {2: (1, 0, 1, 1, 0)})
                for bad in (b"", good*2, good[:-1], b"3"+good[1:], good[:-2]+b"1\n"):
                    with self.assertRaises(ValueError):
                        digits.verify(bad)

    def test_archive_name_depends_on_contents(self):
        self.assertEqual(package_local.content_tag({"a": "1", "b": "2"}),
                         package_local.content_tag({"b": "2", "a": "1"}))
        self.assertNotEqual(package_local.content_tag({"a": "1"}),
                            package_local.content_tag({"a": "2"}))

    def test_replay_arguments(self):
        cmds = list(replay_ordinary.commands(("power", "lean", "catalogue_lean"), Path("bin"), 3))
        self.assertIn("scripts/verify_power_ancestors.py", [cmd[2] for cmd in cmds])
        self.assertIn("scripts/verify_five_chains.py", [cmd[2] for cmd in cmds])
        self.assertIn("scripts/verify_formal_suite.py", [cmd[2] for cmd in cmds])
        self.assertEqual(cmds[-1][2:], ["scripts/verify_catalogue_export.py", "--workers", "3"])
