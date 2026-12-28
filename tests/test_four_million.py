import json
import re
import subprocess
import unittest
from collections import Counter

from scripts import four_survey as survey, packed_proofs, rim_radix
from scripts.return_seeds import fingerprint

REGION = survey.MILLION
BIN = survey.ROOT / "build/native"


class FourMillion(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(REGION.report.read_text())
        cls.rows = cls.data["entries"]
        cls.additions = [r for r in cls.rows if r["growth"] == 2 and r["base"] != 732086]

    def test_coverage(self):
        survey.verify(self.data, REGION)
        blocks = self.data["batches"]
        self.assertEqual(len(blocks), 250)
        self.assertEqual(sum(t["primary"]["cases"] for t in blocks), 4000000)
        self.assertEqual(len(self.additions), 172)
        self.assertEqual([r["base"] for r in self.additions if r["base"] % 2],
                         [603201, 705351, 705883, 744201, 802801, 803201, 811201, 849201,
                          876139, 960739])
        self.assertEqual([(r["base"], r["digit"]) for r in self.additions
                          if "digit" in r and r["digit"]*5 != r["base"]-1],
                         [(802801, 374640), (808426, 107790)])
        self.assertEqual(max((r["length"], r["base"]) for r in self.rows), (1806540, 908606))
        self.assertEqual(Counter(r["carries"] for r in self.rows if "carries" in r),
                         {"0101": 69, "1010": 42, "1100": 3})
        self.assertEqual({r["parity"] for r in self.rows}, {0})
        self.assertEqual(sum(t["double"]["tests"] for t in blocks), 48888)
        self.assertEqual(sum(t["single"]["tests"] for t in blocks), 208888)
        old = json.loads((survey.ROOT/"results/single_seeds.json").read_text())["entries"]
        shared = {r["base"]: r["seed_sha256"] for r in old
                  if REGION.first <= r["base"] <= REGION.last and r["period"] == 4}
        self.assertEqual(shared, {r["base"]: r["seed_sha256"] for r in self.rows if r["growth"] == 1})
        for bad in [dict(self.data, batches=blocks[:-1]), dict(self.data, entries=self.rows[1:]),
                    dict(self.data, last=REGION.last+1)]:
            with self.assertRaises(ValueError):
                survey.verify(bad, REGION)
        with self.assertRaises(ValueError):
            survey.verify(self.data)

    def test_proof_bindings(self):
        report = json.loads(REGION.proofs.read_text())
        digest = packed_proofs.replay.digest
        self.assertEqual(digest(REGION.report), report["digit_index_sha256"])
        for name, h in report["inputs"].items():
            self.assertEqual(digest(survey.ROOT/name), h)
        mods = report["modules"]
        self.assertEqual(len(mods), 146)
        self.assertEqual(mods["Million001"]["wrong_proof_rejected_by_both"], "Catalogue.base500826")
        self.assertEqual([b for item in mods.values() for b in item["bases"]],
                         [r["base"] for r in self.rows])
        for item in mods.values():
            self.assertEqual(item["kernel_replay"], ["leanchecker", "nanoda_bin"])
            self.assertGreater(item["declarations_checked"], 0)
        lines = REGION.report.read_text().splitlines()
        proofs = REGION.proofs.read_text().splitlines()
        for name in ("bases.md", "bases.zh-CN.md"):
            index = (survey.ROOT/"docs"/name).read_text()
            links = re.findall(r"(?m)^\| \[(\d+)\]\(\.\./results/four_million\.json#L(\d+)\)"
                               r" \| ★ \| ([\d,]+) \| 4 / 2 \| (\d+) \| \[(Million\d+)\]"
                               r"\(\.\./results/four_million_lean\.json#L(\d+)\)", index)
            for (b, n, size, line, mod, m), r in zip(links, self.additions, strict=True):
                self.assertEqual((int(b), int(size.replace(",", "")), int(line)),
                                 (r["base"], r["length"], r["line"]))
                self.assertEqual(lines[int(n)-1].strip(), f'"base": {b},')
                self.assertEqual(proofs[int(m)-1].strip(), f'"{mod}": {{')
                self.assertIn(int(b), mods[mod]["bases"])

    def test_totals(self):
        data = json.loads((survey.ROOT/"results/rim_million.json").read_text())
        samples = data["examples"]
        self.assertEqual([t["base"] for t in samples], [r["base"] for r in self.rows if r["growth"] == 2])
        self.assertEqual(Counter(t["depth"] for t in samples), {37: 16, 38: 73, 39: 78, 40: 6})
        for t in samples:
            b = t["base"]
            self.assertEqual(rim_radix.candidates(2, t["score"], t["coefficient"]), (b, b))
            self.assertLessEqual(t["depth"], t["bound"])
        example = next(e for e in samples if e["base"] == 960739)
        self.assertEqual(rim_radix.identify(2, rim_radix.symbols(example["counts"])), (960739, 39))

    def test_first_three_words(self):
        # Exercise both the equal-digit and complementary constructions.
        it = survey.read(self.rows, path=REGION.residues)
        try:
            for expected in self.rows[:3]:
                r, seed = next(it)
                self.assertEqual(expected, dict(line=r["line"], **survey.certify(survey.job_for(r), seed)))
                self.assertIn(f'theorem base{r["base"]} :', packed_proofs.statement(r, seed))
        finally:
            it.close()

    @unittest.skipUnless(all((BIN/f).is_file() for f in ("four_equal", "audit_four_equal")),
                         "build four_equal and audit_four_equal with xmake")
    def test_new_range(self):
        def run(name, query):
            return subprocess.check_output([BIN/name], input=query, text=True)
        row = next(r for r in self.rows if r["base"] == 500826)
        result, hits = survey.one_run(run, 500826, 500826, 2)
        self.assertEqual(result["hits"], 1)
        (job, seed), = hits
        self.assertEqual(job, survey.job_for(row))
        self.assertEqual(fingerprint(seed), row["seed_sha256"])


if __name__ == "__main__":
    unittest.main()
