"""The finite catalogue and reproducible archives should reject broken inputs."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile

from scripts import ordinary_catalog as catalog, package_local as package, package_coded


class CatalogueTests(unittest.TestCase):
    def test_distinct_and_within_scope(self):
        data = json.loads(catalog.REPORT.read_bytes())
        bases = [r["base"] for r in data["entries"]]
        self.assertEqual(bases, sorted(set(bases)))
        self.assertEqual((len(bases), sum(b % 2 for b in bases)), (209, 72))
        self.assertEqual(data["selected_by_proof"], {"one_run": 200, "paired": 6, "prior_affine": 3})
        self.assertEqual(sum(row["checked_witnesses"] for row in data["entries"]), 231)
        self.assertNotIn(10, bases)
        self.assertEqual(list(catalog.select(10)), [])

    def test_entrance_and_proof_types(self):
        data = json.loads(catalog.REPORT.read_bytes())
        for b in (2, 3, 4, 6, 9, 11, 13, 17, 26, 4501):
            (row, seed), = catalog.select(b)
            self.assertIn(row, data["entries"])
            if b == 3:
                self.assertEqual((row["length"], row["entry"], row["entry_parameter"]), (63, 55, 5))
                self.assertEqual(int("".join(map(str, seed)), 3), 381698223879930462812214215217)

    def test_invalid_legacy_example(self):
        known = json.loads((catalog.ROOT/"results/known_examples.json").read_bytes())
        row = known["known_examples"][0]
        with self.assertRaisesRegex(ValueError, "digits"):
            catalog.published({**row, "digits": "0"+row["digits"]})
        with self.assertRaisesRegex(ValueError, "return"):
            catalog.published({**row, "expected_period": 11})


class PackagingTests(unittest.TestCase):
    def test_bad_names(self):
        for name in ("", "/tmp/path", "a/../b", "a\nb", "./private", "dir//file", "a\\b"):
            with self.assertRaises(ValueError):
                package.member(name)

    def test_reproducible_and_missing_input_does_not_replace(self):
        with TemporaryDirectory() as tmp, redirect_stdout(StringIO()):
            folder = Path(tmp)
            files = {"z": b"file z", "a/source.txt": b"file a\n"}
            hashes = {k: package.hashed(v) for k, v in files.items()}
            path = package.build(folder, "tiny", hashes, files.get)
            raw = path.read_bytes()
            with ZipFile(path) as stream:
                self.assertEqual(stream.namelist(), ["tiny/a/source.txt", "tiny/z", "tiny/SHA256SUMS"])
            self.assertEqual(package.build(folder, "tiny", dict(reversed(hashes.items())),
                                           files.get).read_bytes(), raw)
            with self.assertRaisesRegex(ValueError, "stale input"):
                package.build(folder, "tiny", hashes, lambda _: b"changed")
            with self.assertRaisesRegex(ValueError, "reserved name"):
                package.build(folder, "tiny", {"SHA256SUMS": ""}, files.get)
            self.assertEqual(path.read_bytes(), raw)
            self.assertEqual(path.with_suffix(".zip.sha256").read_text(),
                             package.hashed(raw)+"  tiny.zip\n")

    def test_coded_wrong_bytes_or_extra_file(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"x.zip"
            files = {"a": b"1"}
            package_coded.write_zip(path, files)
            package_coded.verify_zip(path, files, False)
            with self.assertRaisesRegex(ValueError, "differs"):
                package_coded.verify_zip(path, {"a": b"2"}, False)
            package_coded.write_zip(path, {**files, "extra": b"?"})
            with self.assertRaisesRegex(ValueError, "members"):
                package_coded.verify_zip(path, files, False)
