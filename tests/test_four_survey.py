import json
import lzma
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts import four_survey as survey, packed_proofs
from scripts.return_seeds import fingerprint


BIN = survey.ROOT / "build/native"


class FourStep(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(survey.REPORT.read_text())
        cls.rows = cls.data["entries"]

    def test_coverage(self):
        survey.verify(self.data)
        self.assertEqual(sum(r["base"] <= survey.LAST for r in self.rows), 124)
        self.assertEqual([r["base"] for r in self.rows if r["growth"] == 2 and r["base"] % 2],
                         [109803, 144001, 182251, 225003, 229501, 232427, 243201])
        first, *rest = self.data["batches"]
        with self.assertRaises(ValueError):
            survey.verify(dict(self.data, batches=[dict(first, last=first["last"]-1), *rest]))
        with self.assertRaises(ValueError):
            survey.verify(dict(self.data, entries=self.rows[:-1]))

    def test_proofs_and_links(self):
        proofs = json.loads(survey.LEAN.read_text())
        digest = packed_proofs.replay.digest
        self.assertEqual(digest(survey.REPORT), proofs["digit_index_sha256"])
        for f, h in proofs["inputs"].items():
            self.assertEqual(digest(survey.ROOT/f), h)
        mods = proofs["modules"]
        self.assertEqual(len(mods), 55)
        self.assertEqual(mods["Four001"]["wrong_proof_rejected_by_both"], "Catalogue.base100082")
        self.assertEqual([b for item in mods.values() for b in item["bases"]],
                         [r["base"] for r in self.rows])
        for item in mods.values():
            self.assertEqual(item["kernel_replay"], ["leanchecker", "nanoda_bin"])
            self.assertGreater(item["declarations_checked"], 0)
        lines = survey.REPORT.read_text().splitlines()
        reports = survey.LEAN.read_text().splitlines()
        index = (survey.ROOT / "docs/bases.md").read_text()
        links = re.findall(r"(?m)^\| \[(\d+)\]\(\.\./results/four_survey\.json#L(\d+)\).*?"
                           r"\[(Four\d+)\]\(\.\./results/four_survey_lean\.json#L(\d+)\)", index)
        self.assertEqual([int(x[0]) for x in links], [r["base"] for r in self.rows if r["growth"] == 2])
        for b, n, module, m in links:
            self.assertEqual(lines[int(n)-1].strip(), f'"base": {b},')
            self.assertEqual(reports[int(m)-1].strip(), f'"{module}": {{')
            self.assertIn(int(b), mods[module]["bases"])

    def test_literal_parser(self):
        expr = ["Nat.add", "5", (0, 1), "Nat.shiftLeft", "13", (3, 4),
                "4", (5, 6), (2, 7)]
        self.assertEqual(packed_proofs.number(expr, 8), 5+(13 << 4))
        for i, bad in ((0, "Nat.sub"), (3, "Nat.shiftRight"), (1, "16"), (6, "0")):
            other = expr.copy()
            other[i] = bad
            with self.assertRaises(ValueError):
                packed_proofs.number(other, 8)

    def test_codec_and_corruption(self):
        for seq in [(4, 0, 2, 0), (1, 0, 5, 4, 6)]:
            self.assertEqual(survey.restore(7, survey.compress(7, seq)), seq)
        for line in ("7,0", "1,-1", "", "1,,0"):
            with self.assertRaises(ValueError):
                survey.restore(7, line)
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"test.xz"
            with lzma.open(path, "wt") as f:
                f.write("0,1\n")
            for indices in (self.rows[:2], self.rows[1:2], []):
                with self.assertRaises(ValueError):
                    list(survey.read(indices, path=path))

    def test_three_types(self):
        wanted = {146490, 173826, 219826}
        with lzma.open(survey.DIGITS, "rt") as f:
            for r, line in zip(self.rows, f, strict=True):
                if r["base"] not in wanted:
                    continue
                b = r["base"]
                wanted.remove(b)
                seed = survey.restore(b, line)
                self.assertEqual(fingerprint(seed), r["seed_sha256"])
                job = survey.job_for(r)
                self.assertEqual(r, dict(line=r["line"], **survey.certify(job, seed)))
                self.assertIn(f"theorem base{b} :", packed_proofs.statement(r, seed))
                with self.assertRaises(ValueError):
                    survey.certify(job, (b,)+seed[1:])
                with self.assertRaises(ValueError):
                    packed_proofs.statement(r, seed[::-1])
        self.assertFalse(wanted)

    @unittest.skipUnless(all((BIN/f).is_file() for f in ("four_equal", "audit_four_equal")),
                         "build four_equal and audit_four_equal with xmake")
    def test_dual_search(self):
        def run(name, query):
            return subprocess.check_output([BIN/name], input=query, text=True)
        result, hits = survey.one_run(run, 173826, 173826, 2)
        self.assertEqual(result["hits"], 1)
        (job, seed), = hits
        r = next(r for r in self.rows if r["base"] == 173826)
        self.assertEqual(survey.job_for(r), job)
        self.assertEqual(fingerprint(seed), r["seed_sha256"])
        for name in ("four_equal", "audit_four_equal"):
            self.assertNotEqual(subprocess.run([BIN/name], input="173826 1\n", text=True,
                                               capture_output=True).returncode, 0)


if __name__ == "__main__":
    unittest.main()
