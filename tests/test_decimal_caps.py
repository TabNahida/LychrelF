import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts import decimal_caps as c


class Gaps(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(c.REPORT.read_text())

    def test_rebuild_all_classes(self):
        ex = c.track.Exterior()
        self.assertEqual(self.data["neutral"], c.dl.db.digest(c.neutral.REPORT))
        table = c.PROFILES.read_text()
        lines = []
        for v, (r, bound, _) in zip(self.data["minima"], c.PLAN, strict=True):
            hits = []
            for s in table.splitlines():
                n, m, tag, code, *_ = map(int, s.split())
                if n == r:
                    hits.append((m, tag, code, r))
            actual, body = c.summarize(ex, r, bound, hits, v["census"])
            self.assertEqual(actual, v)
            lines.append(body)
        self.assertEqual(table, "".join(lines))

    def test_counts(self):
        cases = self.data["minima"]
        answer = [(v["rounds"], v["cap"], v["sums"]["profiles"], v["digits"]["profiles"],
                   sum(j["trials"] for j in v["census"])) for v in cases]
        self.assertEqual(answer, [(4,16,106,82,974428889),
                                  (5,21,5040,4603,120186107305),
                                  (6,24,891,568,300597078929)])
        self.assertEqual([(w["width"],w["stride"],w["integers"]) for w in cases[-1]["digits"]["widths"]],
                         [(162,0,2359638620), (163,0,10080000),
                          (168,6,200235408080), (169,6,3322600704)])
        for v in cases:
            for a in v["census"]:
                row = a["surviving_from_two"]
                self.assertEqual(row, sorted(row, reverse=True))
                self.assertLessEqual(row[0], a["trials"])
                self.assertEqual(row[v["rounds"]-2], 0 if a["exterior"]=="neutral" else
                                 sum(1 for line in c.PROFILES.read_text().splitlines()
                                     if tuple(map(int, line.split()[:2])) == (v["rounds"], a["gap"])))

    def test_full_numbers_and_lengths(self):
        for v in self.data["minima"]:
            r, m = v["rounds"], v["cap"]
            for mode in ("sums", "digits"):
                digits = mode == "digits"
                for w in v[mode]["widths"]:
                    self.assertEqual(c.verify_example(w["least"], r, m, digits), w["depths"])
                    if not w["stride"] or not digits:
                        continue
                    seq = [c.extend(w["least"], i) for i in range(7)]
                    counts = [c.free(x) for x in seq]
                    for i, x in enumerate(seq):
                        depths = c.verify_example(x, r, m, True)
                        self.assertEqual(depths, [d+3*i for d in w["depths"]])
                        if i >= 3:
                            self.assertEqual(counts[i]*counts[0], counts[i-3]*counts[3])

    def test_first_pair(self):
        self.assertEqual(c.matching("63", "54124"), (1,0))
        self.assertEqual(c.matching("101", "100001"), (1,1))
        self.assertEqual(c.matching("1203", "13503"), (1,1))
        self.assertEqual(c.free("100"), 1)
        self.assertEqual(c.free("99999"), 1)
        self.assertEqual(c.free("120"), 1)
        self.assertEqual(c.free("1315"), 30)

    @unittest.skipUnless(all((c.dl.db.ENGINE/x).exists()
                             for x in ("decimal_tracking", "audit_decimal_caps")),
                         "build both prefix executables")
    def test_two_filters_and_corruption(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            graph = c.write_inputs(c.track.Exterior(), folder)
            for _, edges, _ in graph.values():
                for f in (0,1):
                    path = folder/"prefix"
                    opt = (3, f, 3)
                    c.dl.db.run("decimal_tracking", "prefixes", *opt, source=edges, output=path)
                    self.assertGreater(int(c.dl.db.run("audit_decimal_caps", *opt, path, source=edges)),0)
                    path.write_text(path.read_text()+"0 1 10\n")
                    with self.assertRaises(ValueError):
                        c.dl.db.run("audit_decimal_caps", *opt, path, source=edges)

    def test_proof_sources(self):
        programs, keys = c.programs(self.data)
        self.assertEqual(len(keys), 3*(1+3+2)+1+4+2)
        self.assertEqual((c.ROOT/"formal/DecimalCaps.lean").read_text(), programs["DecimalCaps"])
        report = json.loads((c.ROOT/"results/decimal_caps_lean.json").read_text())
        self.assertEqual(report["wrong_proof_rejected_by_both"], keys[0])
        self.assertEqual(report["kernel_replay"], ["leanchecker", "nanoda_bin"])
        for file, sha in report["inputs"].items():
            self.assertEqual(c.fixed.batch.proof_replay.replay.digest(c.ROOT/file), sha)


if __name__ == "__main__":
    unittest.main()
